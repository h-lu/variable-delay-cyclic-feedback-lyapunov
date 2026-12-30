#!/usr/bin/env python3
"""Certify finite instances of the two-mode construction with Arb ball arithmetic.

Plain invocation reads the distributed decimal centres and prints a TSV table.
--generate prints new centre candidates as JSON, leaving the evidence unchanged.
Proof of the general theorem does not depend on this program.
"""
from __future__ import annotations

import argparse
import json
import pathlib

from flint import acb, acb_mat, arb, arb_mat, ctx

ctx.prec = 288
ctx.threads = 1
HERE = pathlib.Path(__file__).resolve().parent
K = 60
SIZES = (2, 3, 4, 5, 8, 12, 16)
SIGNS = (-1, 1)
CASES = ("periodic", "torus", "fast")
PI = arb.pi()
ALPHA, OMEGA = 2 * PI / 3, 4 * PI / 3
N0 = 40


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def spectral_data(case, uniform=False):
    q = 1 + arb(1) / K
    if case == "torus":
        q += arb(2).sqrt() / K**3
    damping = arb("0.001") if case == "fast" else arb(0)
    # For the fast family certify the entire closed mu interval by one box.
    mu = arb("0.0001")
    if case == "fast":
        mu = arb("5e-13", "5e-13") if uniform else arb(0)
    return (acb(-damping, 1), acb(-damping, q)), mu, damping


def offsets(x, m):
    A, B, u, v = x
    d, D = K * ALPHA + u, K * OMEGA + v
    return A, B, d, D, (D - d) / (m - 1)


def residual_and_gradient(z, x, m, delta, mu):
    """Scaled determinant and analytic derivatives in A,B,u,v.

    The leading tridiagonal continuants obey P[j+1] = z P[j] - g[j] P[j-1].
    The closing corner contributes -delta B exp(-zD) to the determinant.
    """
    A, B, d, D, ell = offsets(x, m)
    p0, p1 = acb(1), z
    dp0, dp1 = [acb(0)] * 4, [acb(0)] * 4
    t = (-z * d).exp()
    gfirst = A * t
    gtail = mu * (-z * ell).exp()
    for j in range(1, m):
        if j == 1:
            g = gfirst
            dg = (t, 0, -z * g, 0)
        else:
            g = gtail
            h = z * g / (m - 1)
            dg = (0, 0, h, -h)
        dp2 = [z * r - g * s - u * p0 for r, s, u in zip(dp1, dp0, dg)]
        p0, p1 = p1, z * p1 - g * p0
        dp0, dp1 = dp1, dp2
    close = delta * (-z * D).exp()
    corner = B * close
    dp1[1] -= close
    dp1[3] += z * corner
    factor = z ** (2 - m)
    return (p1 - corner) * factor, [v * factor for v in dp1]


def direct_matrix(z, m, delta, A, B, delays, mu):
    """Independent construction of the actual complex m-by-m matrix."""
    mat = acb_mat(m, m)
    for i in range(m):
        mat[i, i] = z
        if i:
            mat[i, i - 1] = -(A if i == 1 else mu)
        j = (i + 1) % m
        sign_gain = delta * B if i == m - 1 else 1
        # The two inputs to the last row share a column when m=2.
        mat[i, j] -= sign_gain * (-z * delays[i]).exp()
    return mat


def direct_gradient(z, x, m, delta, mu):
    """Check the derivatives independently by multilinearity in the rows."""
    A, B, d, _, ell = offsets(x, m)
    d_vec = [d] + [ell] * (m - 1)
    mat = direct_matrix(z, m, delta, A, B, d_vec, mu)
    # Return the minor derivative of det at entry (i, j), without inversion.
    def cofactor(i, j):
        copy = acb_mat(mat)
        for col in range(m):
            copy[i, col] = int(col == j)
        return copy.det()

    der = [-cofactor(1, 0), acb(0), acb(0), acb(0)]
    for i in range(m):
        j = (i + 1) % m
        coeff = cofactor(i, j) * (-z * d_vec[i]).exp()
        if i == m - 1:
            der[1] = -delta * coeff
            coeff *= delta * B
        if i:
            der[2] -= z * coeff / (m - 1)
            der[3] += z * coeff / (m - 1)
        else:
            der[2] += z * coeff
    factor = z ** (2 - m)
    return mat.det() * factor, [v * factor for v in der]


def system(x, m, delta, case, uniform=False):
    zs, mu, _ = spectral_data(case, uniform)
    f, J = [], []
    for z in zs:
        val, grad = residual_and_gradient(z, x, m, delta, mu)
        f.extend([[val.real], [val.imag]])
        J.extend([[v.real for v in grad], [v.imag for v in grad]])
    return arb_mat(f), arb_mat(J)


def generate(m, delta, case):
    # Only a candidate generator. Its rounding does not enter the certificate.
    _, _, damping = spectral_data(case)
    v = OMEGA + ((2 - m) % 4) * PI / 2 + (PI if delta < 0 else 0)
    while v > PI:
        v -= 2 * PI
    x = [(-damping * (K + 1) * ALPHA).exp(),
         (-damping * (K * OMEGA + v)).exp(), ALPHA, v]
    for _ in range(12):
        f, J = system(x, m, delta, case)
        corr = J.solve(f)
        x = [(r - corr[j, 0]).mid() for j, r in enumerate(x)]
    return [r.str(62, radius=False) for r in x]


def row_sum_bound(M):
    """Upper endpoint of the infinity norm of an interval matrix."""
    return max(sum((abs(M[i, j]) for j in range(M.ncols())), arb(0)).upper()
               for i in range(M.nrows()))


def verify_fast_scaling(m, delta, x, zs, damping):
    """Check three physical determinants and the parameter bound for all n>=N0."""
    A, B, d, _, ell = offsets(x, m)
    T = 2 * K * PI
    require((-2 * damping * T * N0).exp() < arb("1e-12"), "fast mu range")
    extension = [2] + [0] * (m - 2) + [m - 2]
    powers = [0] + [j - 2 for j in range(1, m)] + [0]
    for i in range(m):
        require(1 + powers[i] - powers[i + 1] == extension[i], "forward powers")
    for j in range(1, m):
        require(1 + powers[j] - powers[j - 1] == (0 if j == 1 else 2),
                "reverse powers")
    for n in (N0, 2 * N0, 3 * N0):
        scale = (damping * T * n).exp()
        lags = [(base + expo * T * n) / scale
                for base, expo in zip([d] + [ell] * (m - 1), extension)]
        require(all(0 < h < arb("0.1") for h in lags), "fast delay bound")
        for z in zs:
            mat = direct_matrix(scale * z, m, delta, A, B, lags, arb(1))
            require(mat.det().contains(0), "scaled determinant enclosure")


def certify(m, delta, case, xs):
    centre = [arb(s) for s in xs]
    radius = arb("1e-7" if case == "fast" else "1e-35")
    box = [v + arb(0, radius) for v in centre]
    A, B, d, D, ell = offsets(box, m)
    require(arb("0.1") < A < 3 and arb("0.1") < B < 3 and 0 < d < D and ell > 0,
            "admissible positive parameters")
    # Choose a dyadic preconditioner by midpoints, then certify it as-is.
    _, J0 = system(centre, m, delta, case)
    C = J0.inv().mid()
    require(not C.det().contains(0), "preconditioner is singular or uncertain")
    fcentre, _ = system(centre, m, delta, case, uniform=True)
    _, Jbox = system(box, m, delta, case, uniform=True)
    identity = arb_mat([[int(i == j) for j in range(4)] for i in range(4)])
    qbound = row_sum_bound(identity - C * Jbox)
    step = row_sum_bound(C * fcentre)
    require(qbound < arb("0.01"), "contraction too weak")
    require(step + qbound * radius < radius / 2, "box image too wide")
    # Neither point residuals nor interval overlap alone prove existence.
    # Cross-check the formula including its m=2 overlap and all derivatives.
    zs, mu, damping = spectral_data(case)
    for z in zs:
        val, grad = residual_and_gradient(z, centre, m, delta, mu)
        val2, grad2 = direct_gradient(z, centre, m, delta, mu)
        require(val.overlaps(val2), "direct determinant mismatch")
        require(all(v.overlaps(w) for v, w in zip(grad, grad2)), "Jacobian mismatch")
        require(all(abs(v - w) < arb("1e-55") for v, w in zip(grad, grad2)),
                "Jacobian cross-check too wide")
        if case != "fast":
            mat = direct_matrix(z, m, delta, A, B, [d] + [ell] * (m - 1), mu)
            require(mat.det().contains(0), "direct determinant enclosure")
    if case == "fast":
        verify_fast_scaling(m, delta, box, zs, damping)
    # Display conservative decimal bounds without relying on binary floats.
    def up_power(v):
        exp = -100
        while not (v < arb(f"1e{exp}")):
            exp += 1
            require(exp < 2, "unexpected magnitude")
        return f"<1e{exp}"
    return [("1e-7" if case == "fast" else "1e-35"), up_power(qbound),
            up_power(step / radius), A.str(10), B.str(10), d.str(10), D.str(10)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    opts = parser.parse_args()
    jobs = {(m, delta, case): f"m{m}_d{delta}_{case}"
            for m in SIZES for delta in SIGNS for case in CASES}
    if opts.generate:
        print(json.dumps({name: generate(*params) for params, name in jobs.items()}, indent=2))
        return
    centres = json.loads((HERE / "centres.json").read_text(encoding="utf-8"))
    require(set(centres) == set(jobs.values()), "centre set mismatch")
    print("id\tradius\tcontraction\tstep/radius\tA\tB\td\tD")
    for params, name in jobs.items():
        row = certify(*params, centres[name])
        print("\t".join([name] + row))


if __name__ == "__main__":
    main()
