#!/usr/bin/env python3
"""Arb bounds and the first 78 prescribed lines of Example 7.10.

The formula for theta at a centre eliminates the exact common bump mass.
The intervals for that mass are only used for physical time and spacing.
"""
from fractions import Fraction
from itertools import count, islice
from math import gcd
from flint import arb, acb, ctx

ctx.prec = 224
ctx.threads = 1
pi = arb.pi()
d = pi/4
e = arb(1)/10**10
b = 10000
sq = arb(2).sqrt()


def require(condition, name):
    if not condition:
        raise ArithmeticError(name)


def scalar(q):
    return arb(q.numerator)/q.denominator


def bump_mass(n=16384):
    # rho is even and strictly decreasing on the right half of its support.
    # The right and left Riemann sums differ by d/(4n).
    s = arb(0)
    for j in range(1, n):
        s += (1 - arb(n*n)/(n*n-j*j)).exp()
    return (s*d/(4*n)).union((s+1)*d/(4*n))


def margins():
    require(8/arb(1).exp() < 3, "derivative of rescaled density")
    require(2+24/d < 33, "bound for Q prime")
    require((d/2).sin()-2*e > arb("0.38"), "second observation")
    require((b*arb("0.38")-2*33)/2 > 1800, "lower bound for c1")
    require(0 < e < d < 2*d, "history length")

    # Past determinant and its difference from the limiting determinant.
    i = acb(0, 1)
    a1 = -b*e.sin()/sq
    c1 = b*e.cos()-sq
    for z in (i,-i):
        f = (z+1)*(z-a1) - (-d*z).exp()*(c1-b*(-e*z).exp())
        require(f.contains(0) and abs(f) < arb("1e-55"), "imaginary root")
    # For Re z >= 0 use |exp(-ez)-1| <= e |z| and 1-cos e <= e^2/2.
    err = arb("2e-6")
    require(b*(e/sq+e+e**2/2)<err, "perturbation per unit of 1+|z|")
    require(4-sq > 3*err and 4-err > 0, "large radius")
    c = arb("0.01")
    lower = (-2*d).exp()*sq*(c*d).sin()
    require(c.atan()>c*d and lower > arb("0.001") > 3*err, "sector bound")
    require((1+c)*(1+(1+c)**2).sqrt() > sq+arb("0.005"), "large imaginary part")
    require(((1+c*c)*(1+(1+c)**2)).sqrt() > sq+arb("0.005"),
            "positive real part")
    require(arb("0.005")>3*err and sq*c<2*c, "remaining disk")
    require(2+sq*d*d<3 and abs(2*i+1-d*sq*(-d*i).exp())>2,
            "limiting derivative bounds")
    require(b*(e/sq+d*(e*(1+2*c)+e*e/2)+e) < arb("5e-6"),
            "perturbation derivative")
    require(3*2*c+arb("5e-6") < 2, "local exclusion")


def angles():
    for v in count(1):
        for u in range(v):
            if gcd(u,v) == 1:
                yield Fraction(u, v)


def main():
    margins()
    mass = bump_mass()
    require(0 < mass < d/4 and mass.rad() < arb("0.000007"), "quadrature")
    print("centre\tgroup\tu\twinding\tt\tgap\tdet_P_Q")
    # At t_j+d both rho and rho' vanish, so theta' there is one.
    # In the first observation Q(t_j-d)=P(t_j) exactly.
    angle = d-mass/2
    determinant = angle.sin()+angle.cos()
    require(d/2 < angle < d and determinant > 1, "centre determinant")
    previous, winding, j = Fraction(0), 0, 0
    seen = set()
    for n,u in enumerate(islice(angles(),12),1):
        require(u not in seen, "distinct lines")
        seen.add(u)
        for order in range(n):
            j += 1
            base = scalar(u-previous)*pi + (mass/2 if j==1 else mass)
            jumps = [h for h in range(1,5) if 2*pi < base+h*pi < 3*pi]
            require(len(jumps)==1, "least winding increment")
            winding += jumps[0]
            gap = base+jumps[0]*pi
            t = scalar(u+winding)*pi+(2*j-1)*mass/2
            require(t>2*d and 2*pi<gap<3*pi, "centre spacing")
            # Check orthogonality after cancellation of the common bump mass.
            phase = scalar(u+winding)*pi
            beta = scalar(u)*pi
            product = -phase.cos()*beta.sin()+phase.sin()*beta.cos()
            require(product.contains(0) and abs(product)<arb("1e-58"), "kernel")
            # A new reduced rational gives a different line.
            if order == 0 and j>1:
                require(abs((scalar(u-previous)*pi).sin())>0, "distinct neighbours")
            require((previous==u)==(j==1 or order>0), "multiplicity")
            print(j,n,u,winding,t.str(13),gap.str(13),determinant.str(12),sep="\t")
            previous = u
    require(j==78, "total")


if __name__ == "__main__":
    main()
