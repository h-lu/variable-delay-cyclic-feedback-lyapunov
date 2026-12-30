#!/usr/bin/env python3
"""Rational frequency ties in the strict negative direction of Theorem E.

Each row is an interval certificate for an actual ODE/DDE characteristic
matrix, with fixed positive lags summing to one, b_i=1, all reverse gains
strictly positive and all diagonal coefficients negative. No asymptotic
error term, root sorting or spectral truncation is used in the certificate.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path

from flint import acb, acb_mat, arb, arb_mat, ctx

ctx.prec = 896
ctx.threads = 1
PI = arb.pi()
I = acb(0, 1)
OTHER = arb("1e-42")
RADIUS = "1e-90"
HERE = Path(__file__).resolve().parent


def check(cond, what):
    if not cond:
        raise ArithmeticError(what)


@dataclass(frozen=True)
class Job:
    m: int
    delta: int
    j: int
    num: int
    den: int
    n0: int

    @property
    def name(self):
        return f"m{self.m}_d{self.delta}_j{self.j}_lag{self.num}over{self.den}"

    @property
    def special(self):
        return (2*self.num == self.den and self.m % 2 == 0 and
                self.delta == (-1)**(self.m//2+1))


JOBS = (Job(2, -1, 1, 2, 3, 10**15), Job(2, 1, 1, 2, 3, 10**15),
        Job(3, -1, 1, 1, 2, 10**11), Job(3, 1, 2, 1, 2, 10**11),
        Job(4, 1, 2, 1, 2, 10**7), Job(4, -1, 3, 3, 4, 10**7),
        Job(5, -1, 4, 4, 5, 10**6), Job(5, 1, 2, 3, 5, 10**6),
        Job(6, -1, 4, 1, 2, 10**6), Job(6, 1, 3, 1, 2, 10**6),
        Job(8, -1, 7, 1, 2, 10**6), Job(10, 1, 1, 1, 2, 10**6))


def setup(job):
    m = job.m
    d = arb(job.num)/job.den
    lag = [(1-d)/(m-1)]*m
    lag[job.j-1] = d
    H = arb(1) if m == 2 else d
    weights = [(1-H)/max(m-2, 1)]*m
    weights[job.j-1] = weights[job.j] = H/2
    check(all(h > 0 for h in lag+weights) and (sum(lag)-1).contains(0) and
          (sum(weights)-1).contains(0) and m*d > 1, "input bounds")
    if job.special:
        k = m//2 - 2
        check(k > 0, "the four-dimensional exception must be excluded")
        y = (4*job.n0+2)*PI
        u = ((1-arb(3)**(2-m))/8).sqrt()
        scale = y**(-k)
        guess = [u+1/u, -m*y.log()+2*u.log(), y, 3*y]
    else:
        for n in range(job.n0, job.n0+job.den):
            y = PI*(2*n+int(job.delta < 0)-arb(m)/2)
            a = (d*y).cos() - (d*(y+2*PI)).cos()
            if a > arb("0.4"):
                break
        else:
            raise ArithmeticError(job.name+" phase")
        scale = y**(1-m*d)
        guess = [2*PI*m/a, -m*y.log(), y, y+2*PI]
    return lag, weights, scale, guess


def row_derivative(matrix, terms):
    n = matrix.nrows()
    answer = acb(0)
    for row, entries in enumerate(terms):
        if not entries:
            continue
        replacement = acb_mat(matrix)
        for col in range(n):
            replacement[row, col] = 0
        for col, val in entries:
            replacement[row, col] += val
        answer += replacement.det()
    return answer


def root(job, data, kappa, t, z, other=OTHER):
    """Return exp(z)*det(Delta) and its kappa,t,z derivatives by row replacement."""
    lag, weights, scale, _ = data
    m = job.m
    matrix = acb_mat(m, m)
    dk = [[] for _ in range(m)]
    dt = [[] for _ in range(m)]
    dz = [[] for _ in range(m)]
    for i in range(m):
        h = lag[i]
        e = (z*h).exp()
        p = z-weights[i]*t
        matrix[i, i] = p*e
        dt[i].append((i, -weights[i]*e))
        dz[i].append((i, (1+p*h)*e))
        if i > 0:
            c = scale*kappa if i == job.j else other
            matrix[i, i-1] = -c*e
            dz[i].append((i-1, -h*c*e))
            if i == job.j:
                dk[i].append((i-1, -scale*e))
        matrix[i, (i+1) % m] -= job.delta if i == m-1 else 1
    return (matrix.det(), row_derivative(matrix, dk),
            row_derivative(matrix, dt), row_derivative(matrix, dz))


def system(job, data, x, q=None):
    if q is None:
        k, sigma, w0, w1 = x
        t = arb("-0.001")
    else:
        k, t, sigma, w0 = x
        w1 = q*w0
    f, jac = [], []
    for idx, w in enumerate((w0, w1)):
        v, dk, dt, dz = root(job, data, k, t, acb(sigma, w))
        if q is None:
            dw = I*dz
            grad = [dk, dz, dw*(1-idx), dw*idx]
        else:
            grad = [dk, dt, dz, I*dz*(q if idx else 1)]
        f.extend([[v.real], [v.imag]])
        jac += [[r.real for r in grad], [r.imag for r in grad]]
    return arb_mat(f), arb_mat(jac)


def newton(job, data, guess, q=None):
    x = [v.mid() for v in guess]
    for _ in range(9):
        f, J = system(job, data, x, q)
        step = J.solve(f)
        x = [(v-step[i, 0]).mid() for i, v in enumerate(x)]
    return x


def generate(job):
    data = setup(job)
    k, sigma, w0, w1 = newton(job, data, data[-1])
    den = 10**98
    num = int((w1/w0*den).floor().unique_fmpz())
    frac = Fraction(num, den)
    q = arb(frac.numerator)/frac.denominator
    centre = newton(job, data, [k, arb("-0.001"), sigma, w0], q)
    return {"ratio": str(frac), "centre": [v.str(196, radius=False) for v in centre]}


def upper_norm(mat):
    return max(sum((abs(mat[i, j]) for j in range(mat.ncols())), arb(0)).upper()
               for i in range(mat.nrows()))


def exp_upper(v):
    n = -180
    while not (v < arb(f"1e{n}")):
        n += 1
        check(n <= 0, "positive exponent")
    return f"<1e{n}"


def verify(job, row):
    data = setup(job)
    ratio = Fraction(row["ratio"])
    q = arb(ratio.numerator)/ratio.denominator
    check(q > 1, "frequency order")
    centre = [arb(v) for v in row["centre"]]
    radius = arb(RADIUS)
    box = [x+arb(0, radius) for x in centre]
    f, J = system(job, data, centre, q)
    fb, Jb = system(job, data, box, q)
    C = J.inv().mid()
    check(not C.det().contains(0), job.name+" preconditioner")
    ident = arb_mat([[int(i == j) for j in range(4)] for i in range(4)])
    step = upper_norm(C*f)
    contraction = upper_norm(ident-C*Jb)
    check(contraction < arb("0.01") and step+radius*contraction < radius/2,
          job.name+" contraction")
    check(all(fb[i, 0].contains(0) for i in range(4)), job.name+" residual check")
    k, t, sigma, w0 = box
    w1 = q*w0
    K = k*data[2]
    check(0 < K < arb("0.001") and -1 < t < 0 and 0 < OTHER < arb("0.001"),
          job.name+" small gains")
    check(sigma < -10 and 0 < w0 < w1, job.name+" distinct decaying modes")
    derivatives = []
    for w in (w0, w1):
        z = acb(sigma, w)
        _, dk, dt, dz = root(job, data, k, t, z)
        check(not dz.contains(0), job.name+" simple root")
        derivatives.append((-dk/dz, -dt/dz))
        # At t=0 with other reverse links disabled, compare the derivative
        # ratios against the two closed expressions, valid also off a zero.
        _, dkk, dtt, dzz = root(job, data, k, arb(0), z, arb(0))
        d = data[0][job.j-1]
        H = arb(1) if job.m == 2 else d
        V = K*(-z*d).exp()/z**2
        D = 1-(1-d)*V+(job.m-(job.m-2)*V)/z
        r1 = dkk/dzz + V/(k*D)
        r2 = dtt/dzz + (1-(1-H)*V)/(z*D)
        check(all(v.contains(0) and abs(v) < arb("1e-50") for v in (r1, r2)),
              job.name+" derivative identity")
    (v0, u0), (v1, u1) = derivatives
    diff = (v1-v0).real
    check(diff > 0, job.name+" real derivative")
    slope = -(u1-u0).real/diff
    change = (u1+slope*v1-q*(u0+slope*v0)).imag/w0
    check(change > 0, job.name+" ratio derivative")
    return (job.name, "half" if job.special else "successive", RADIUS,
            exp_upper(contraction), exp_upper(step/radius), K.str(10),
            sigma.str(10), w0.str(24), w1.str(24), (w1-w0).str(12), change.str(7))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    opts = parser.parse_args()
    if opts.generate:
        print(json.dumps({j.name: generate(j) for j in JOBS}, indent=2))
        return
    rows = json.loads((HERE/"boundary_centres.json").read_text(encoding="utf-8"))
    check(set(rows) == {j.name for j in JOBS}, "job list")
    print("id\tbranch\tradius\tcontraction\tstep/radius\tK\treal part\tomega0\tomega1\tdifference\tratio derivative")
    for job in JOBS:
        print("\t".join(verify(job, rows[job.name])))


if __name__ == "__main__":
    main()
