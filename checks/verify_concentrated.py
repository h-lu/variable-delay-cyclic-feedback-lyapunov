#!/usr/bin/env python3
"""Interval certificates for Theorem E with the delay on a single paired link."""
import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path

from flint import acb, arb, arb_mat, ctx
from verify_boundary import OTHER, I, check, exp_upper, root, upper_norm

ctx.prec = 1024
PI = arb.pi()
RADIUS = "1e-86"
TAU = arb("-0.001")
HERE = Path(__file__).resolve().parent


@dataclass(frozen=True)
class Job:
    m: int
    delta: int
    j: int

    @property
    def name(self):
        return f"m{self.m}_d{self.delta}_j{self.j}"

    @property
    def branch(self):
        if self.m == 4 and self.delta == 1:
            return "two high frequencies"
        if self.delta == (-1)**(self.m-1):
            return "real"
        return "complex"


JOBS = (Job(3, 1, 1), Job(3, 1, 2), Job(4, 1, 1), Job(4, -1, 3),
        Job(5, 1, 4), Job(5, -1, 2), Job(6, 1, 4), Job(6, -1, 5),
        Job(7, 1, 3), Job(7, -1, 6), Job(8, 1, 7), Job(8, -1, 1))


def setup(job):
    lag = [arb(int(idx == job.j-1)) for idx in range(job.m)]
    h = [arb(int(idx not in (job.j-1, job.j))) for idx in range(job.m)]
    n = 10**13
    if job.branch == "two high frequencies":
        h = [(1-u)/2 for u in h]
        y = 2*PI*n
        k = arb(17)/20
        guess = [k, -4*y.log()+(1-k).log(), y, 2*y+PI]
        scale = y**(-2)
    else:
        ell = job.m-2
        if job.branch == "real":
            a, b = arb(1), arb(0)
        else:
            a, b = (PI/ell).cos(), (PI/ell).sin()
        check(a > 0, "left half-plane")
        y = (2*n+1)*PI
        R = 2*y.log()/a
        for _ in range(28):
            R = (2*y.log()+ell*R.log()+TAU)/a
        scale = R**(-ell)
        guess = [arb(1), TAU-a*R, b*R, y]
        if job.branch == "real":
            del guess[2]
    check(lag[job.j-1] == 1 and sum(lag) == 1 and lag[-1] == 0, job.name)
    return lag, h, scale, guess


def unpack(job, x, q):
    if job.branch == "real":
        k, sigma, w1 = x
        return k, TAU, sigma, arb(0), w1
    if q is None:
        k, sigma, w0, w1 = x
        return k, TAU, sigma, w0, w1
    k, t, sigma, w0 = x
    return k, t, sigma, w0, q*w0


def system(job, data, x, q=None):
    k, t, sigma, w0, w1 = unpack(job, x, q)
    mat, jac = [], []
    for idx, w in enumerate([w0, w1]):
        f, dk, dt, dz = root(job, data, k, t, acb(sigma, w))
        if job.branch == "real":
            grad = [dk, dz, I*dz*idx]
        elif q is None:
            grad = [dk, dz, I*dz*(1-idx), I*dz*idx]
        else:
            grad = [dk, dt, dz, I*dz*(q if idx else 1)]
        mat.append([f.real])
        jac.append([v.real for v in grad])
        if job.branch != "real" or idx:
            mat.append([f.imag])
            jac.append([v.imag for v in grad])
        else:
            check(f.imag.contains(0), "real root")
    return arb_mat(mat), arb_mat(jac)


def newton(job, data, guess, q=None):
    x = [v.mid() for v in guess]
    for _ in range(12):
        f, J = system(job, data, x, q)
        step = J.solve(f)
        x = [(v-step[i, 0]).mid() for i, v in enumerate(x)]
    return x


def generate(job):
    data = setup(job)
    centre = newton(job, data, data[-1])
    if job.branch == "real":
        ratio = None
    else:
        k, sigma, w0, w1 = centre
        den = 10**110
        frac = Fraction(int((w1/w0*den).floor().unique_fmpz()), den)
        ratio = str(frac)
        q = arb(frac.numerator)/frac.denominator
        centre = newton(job, data, [k, TAU, sigma, w0], q)
    return {"ratio": ratio, "centre": [v.str(200, radius=False) for v in centre]}


def verify(job, row):
    data = setup(job)
    if job.branch == "real":
        check(row["ratio"] is None, "real case")
        q = None
    else:
        ratio = Fraction(row["ratio"])
        q = arb(ratio.numerator)/ratio.denominator
        check(q > 1, "frequency order")
    centre = [arb(v) for v in row["centre"]]
    radius = arb(RADIUS)
    box = [v+arb(0, radius) for v in centre]
    f, J = system(job, data, centre, q)
    fb, Jb = system(job, data, box, q)
    C = J.inv().mid()
    n = len(box)
    check(n == (3 if q is None else 4) and not C.det().contains(0), "inverse")
    ident = arb_mat([[int(i == j) for j in range(n)] for i in range(n)])
    step = upper_norm(C*f)
    bound = upper_norm(ident-C*Jb)
    check(bound < arb("0.01") and step+bound*radius < radius/2, job.name+" contraction")
    check(all(fb[i, 0].contains(0) for i in range(n)), "residual")
    k, t, sigma, w0, w1 = unpack(job, box, q)
    K = k*data[2]
    check(0 < K < arb("0.02") and -1 < t < 0 and 0 < OTHER < arb("0.02"),
          job.name+" coefficient bounds")
    check(sigma < -10 and 0 <= w0 < w1 and (q is None or w0 > 0), "mode order")
    derivatives = []
    for w in [w0, w1]:
        f, dk, dt, dz = root(job, data, k, t, acb(sigma, w))
        check(not dz.contains(0), "simple root")
        derivatives.append((-dk/dz, -dt/dz))
    (v0, u0), (v1, u1) = derivatives
    diff = (v1-v0).real
    check(not diff.contains(0), "crossing derivative")
    if q is None:
        ratio_slope = "n/a"
    else:
        slope = -(u1-u0).real/diff
        change = (u0+slope*v0-(u1+slope*v1)/q).imag/w1
        check(not change.contains(0), "frequency derivative")
        ratio_slope = change.str(8)
    return (job.name, job.branch, RADIUS, exp_upper(bound), exp_upper(step/radius),
            K.str(12), sigma.str(10), w0.str(15), w1.str(21), ratio_slope)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true")
    opts = parser.parse_args()
    if opts.generate:
        print(json.dumps({j.name: generate(j) for j in JOBS}, indent=2))
        return
    rows = json.loads((HERE/"concentrated_centres.json").read_text(encoding="utf-8"))
    check(set(rows) == {j.name for j in JOBS}, "list of examples")
    print("id\tbranch\tradius\tcontraction\tstep/radius\tK\treal part\tomega0\tomega1\treciprocal ratio derivative")
    for job in JOBS:
        print("\t".join(verify(job, rows[job.name])))


if __name__ == "__main__":
    main()
