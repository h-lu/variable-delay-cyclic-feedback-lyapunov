#!/usr/bin/env python3
"""Interval certificates for imaginary roots at fixed delays and for matchings.

Without arguments read fixed_centres.json and report contraction bounds as TSV.
--generate prints Newton candidates.  Only their subsequent verification counts.
Uses the scaled full characteristic matrix. Its derivative is the sum of the
determinants obtained by replacing one row at a time by that row's derivative.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
import json
from pathlib import Path

from flint import acb, acb_mat, arb, arb_mat, ctx

ctx.prec = 320
ctx.threads = 1
HERE = Path(__file__).resolve().parent
pi = arb.pi()
sqrt2 = arb(2).sqrt()
mu = arb("1e-7")
eps = arb("1e-4")
I = acb(0, 1)
RADIUS = "1e-32"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


@dataclass(frozen=True)
class Job:
    m: int
    delta: int
    torus: bool
    j: int = 0  # fixed pair index, or 0 for a matching
    family: str = "matching"
    all_reverses: bool = True

    @property
    def name(self):
        kind = "irr" if self.torus else "rat"
        active = "all" if self.all_reverses else "one"
        return f"{self.family}_m{self.m}_d{self.delta}_j{self.j}_{active}_{kind}"


def jobs():
    for sign in (-1, 1):
        for torus in (False, True):
            for family in ("short", "double", "long", "irrational"):
                for m, j, rest in ((2, 1, True), (3, 2, False), (5, 3, True)):
                    yield Job(m, sign, torus, j, family, rest)
            for m, j, rest in ((3, 1, True), (3, 2, False), (4, 2, True), (6, 5, True)):
                yield Job(m, sign, torus, j, "all-on-pair", rest)
            for m in (4, 7, 8):
                yield Job(m, sign, torus)


def fixed_data(job):
    if job.family == "all-on-pair":
        omega = 2*pi*1000
        t = arb(4).root(3)
        H = ((4-t)/(t-1)).sqrt()
        h = job.delta*H
        A = ((1+H**2)**3).sqrt()
        u = [pi/2-3*acb(-h, j).arg() for j in (1, 2)]
        ratio = (2*omega+u[1])/(omega+u[0])
        q = arb(int((ratio*10**10).floor().unique_fmpz()))/10**10
        if job.torus:
            q += sqrt2/10**10
        delays = [arb(int(j+1 == job.j)) for j in range(job.m)]
        require(q > 1 and sum(delays) == 1 and delays[-1] == 0, job.name)
        return omega, q, delays, [A, A*H, h, omega+u[0]]
    D, n, delta_coeff = {
        "short": (arb(3)/2, 600, (arb(7)/6, arb(3)/4)),
        "double": (arb(2), 600, (arb(0), arb(2)/3)),
        "long": (arb(5)/2, 600, (arb(7)/8, arb(1)/2)),
        "irrational": (1+sqrt2, 985, (arb(7)/8, arb(1)/2)),
    }[job.family]
    weights = [t if t != job.j else 0 for t in range(1, job.m+1)]
    delays = [(D-1)*t/sum(weights) if t else arb(1) for t in weights]
    if job.family == "double" and job.delta < 0:
        omega, q = arb(1), arb(3)/2
        seed = [5*pi**2/2, 13*pi**2/2, arb(0), 2*pi]
    else:
        c = delta_coeff[int(job.delta > 0)]
        angle = pi*c
        omega, q = 2*pi*n, (2*n+c)/(2*n-c)
        A = -(D*angle).sin()/((D-1)*angle).sin()
        B = job.delta*angle.sin()/((D-1)*angle).sin()
        seed = [A, B, arb(0), omega-angle]
    if job.torus:
        q += sqrt2/10**10
    require(q > 1 and seed[0] > 0 and seed[1] > 0, job.name+" seed")
    require(all(v > 0 for v in delays) and (sum(delays)-D).contains(0),
            job.name+" fixed lags")
    return omega, q, delays, seed


def matching_data(job):
    k = job.m//2
    t = arb(2).root(k+1)
    freq, seed = [], []
    delays = [arb(i)/(2*job.m+1) for i in range(1, job.m+1)]
    for i in range(1, k+1):
        delays[2*i-2] = arb(1)/i
        freq.append(pi*(i + (t**i/1000 if job.torus else arb(1)/40)))
        h = freq[-1]*((freq[-1]/i - pi)/2).tan()
        seed += [h, h*h+freq[-1]**2]
    return freq, delays, seed


def data(job):
    return fixed_data(job) if job.j else matching_data(job)


def build(job, problem, x):
    """Return scaled diagonal, incoming gains, derivative data and roots."""
    m = job.m
    # Derivative entries are (row, column, value) for z fixed. Indices of b,c
    # denote the receiving row. rho is the row factor multiplying z.
    if job.j:
        omega, q, delays, _ = problem
        A, B, alpha, w = x
        j = job.j
        rho = [eps/omega]*m
        rho[j-1] = rho[j] = 1/omega
        a = [arb(-1)]*m
        a[j-1], a[j] = alpha, arb(0)
        varied = [j-1]
        if job.family == "all-on-pair":
            varied.extend([j, next(i for i in range(m) if i not in (j-1, j))])
            for idx in varied:
                rho[idx], a[idx] = 1/omega, alpha
        b = [arb(1)]*m
        b[j] = B
        c = [mu if job.all_reverses else arb(0)]*m
        c[0], c[j] = arb(0), A
        dz = [(I*w, I), (I*w*q, I*q)]
        def derivatives(z):
            corner = job.delta if j == m-1 else 1
            return [[(j, j-1, -1)],
                    [(j, (j+1) % m, -corner*(-z*delays[j]).exp())],
                    [(idx, idx, -1) for idx in varied]]
    else:
        freq, delays, _ = problem
        rho = [arb(1)]*m
        a, b, c = [arb(-1)]*m, [mu]*m, [mu]*m
        c[0] = arb(0)
        for j in range(1, m, 2):
            a[j-1] = a[j] = -x[j-1]
            b[j-1] = arb(1)
            c[j] = x[j]
        dz = [(I*f, None) for f in freq]
        def derivatives(z):
            result = []
            for j in range(1, m, 2):
                result += [[(j-1, j-1, 1), (j, j, 1)], [(j, j-1, -1)]]
            return result
    return rho, a, b, c, delays, dz, derivatives


def determinant_rows(job, params, z, zp, cross_check):
    rho, a, b, c, delays, _, derivatives = params
    m = job.m
    mat = acb_mat(m, m)
    d = derivatives(z)
    dw = []
    for i in range(m):
        mat[i, i] = rho[i]*z - a[i]
        if i:
            mat[i, i-1] = -c[i]
        sign = job.delta if i == m-1 else 1
        dst = (i+1) % m
        fwd = sign*b[i]*(-z*delays[i]).exp()
        # Addition is essential when the two inputs share a column.
        mat[i, dst] -= fwd
        if zp is not None:
            dw += [(i, i, rho[i]*zp), (i, dst, delays[i]*fwd*zp)]
    if dw:
        d.append(dw)
    value = mat.det()
    if cross_check:
        # Independent tridiagonal continuant plus the closing permutation.
        r0, r1 = acb(1), rho[0]*z-a[0]
        prod = b[0]
        for j in range(1, m):
            g = c[j]*b[j-1]*(-z*delays[j-1]).exp()
            r0, r1 = r1, (rho[j]*z-a[j])*r1-g*r0
            prod *= b[j]
        diff = value - (r1-job.delta*prod*(-z*sum(delays)).exp())
        require(diff.contains(0) and abs(diff) < arb("1e-55"),
                job.name+" continuant mismatch")
    gradient = []
    for entries in d:
        replaced = {}
        for i, j, v in entries:
            if i not in replaced:
                tmp = acb_mat(mat)
                for col in range(m):
                    tmp[i, col] = 0
                replaced[i] = tmp
            replaced[i][i, j] += v
        gradient.append(sum((tmp.det() for tmp in replaced.values()), acb(0)))
    return value, gradient


def system(job, problem, x, cross_check=False):
    params = build(job, problem, x)
    f, jac = [], []
    for z, zp in params[5]:
        v, grad = determinant_rows(job, params, z, zp, cross_check)
        f += [[v.real], [v.imag]]
        jac += [[s.real for s in grad], [s.imag for s in grad]]
    return arb_mat(f), arb_mat(jac)


def generate(job):
    problem = data(job)
    x = problem[-1]
    for _ in range(10):
        f, jac = system(job, problem, x)
        step = jac.solve(f)
        x = [(v-step[i, 0]).mid() for i, v in enumerate(x)]
    return [v.str(70, radius=False) for v in x]


def upper_norm(mat):
    return max(sum((abs(mat[i, j]) for j in range(mat.ncols())), arb(0)).upper()
               for i in range(mat.nrows()))


def exponent(v):
    n = -100
    while not (v < arb(f"1e{n}")):
        n += 1
        require(n < 1, "unexpected magnitude")
    return f"<1e{n}"


def verify(job, xs):
    problem = data(job)
    centre = [arb(v) for v in xs]
    radius = arb(RADIUS)
    box = [v+arb(0, radius) for v in centre]
    n = len(xs)
    if job.j:
        require(box[0] > 0 and box[1] > 0 and box[3] > 0, job.name+" A,B,w")
    else:
        require(all(v > 0 for v in box), job.name+" h,A")
    f, jac = system(job, problem, centre, True)
    C = jac.inv().mid()
    require(not C.det().contains(0), job.name+" preconditioner")
    fbox, Jbox = system(job, problem, box)
    require(all(fbox[i, 0].contains(0) for i in range(n)), job.name+" residual")
    eye = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])
    contraction, step = upper_norm(eye-C*Jbox), upper_norm(C*f)
    require(contraction < arb("0.01") and step+contraction*radius < radius/2,
            job.name+" contraction test")
    rho, _, b, c, _, dz, _ = build(job, problem, box)
    require(all(v > 0 for v in b + rho), job.name+" forward coefficients")
    require(all(c[j] > 0 if (job.all_reverses or j == job.j) else c[j].is_zero()
                for j in range(1, job.m)), job.name+" allowed reverses")
    require(all(z.imag > 0 for z, _ in dz) and
            all(z.imag < v.imag for (z, _), (v, _) in zip(dz, dz[1:])),
            job.name+" frequencies")
    roots = " ".join(z.imag.str(10) for z, _ in dz)
    return (job.name, RADIUS, exponent(contraction), exponent(step/radius), roots)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    opts = parser.parse_args()
    if opts.generate:
        print(json.dumps({j.name: generate(j) for j in jobs()}, indent=2))
        return
    centres = json.loads((HERE/"fixed_centres.json").read_text(encoding="utf-8"))
    require({j.name for j in jobs()} == set(centres), "jobs vs centre keys")
    print("id\tradius\tcontraction\tstep/radius\tfrequency enclosures")
    for job in jobs():
        print("\t".join(verify(job, centres[job.name])))


if __name__ == "__main__":
    main()
