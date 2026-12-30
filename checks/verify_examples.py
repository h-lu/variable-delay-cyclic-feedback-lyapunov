#!/usr/bin/env python3
"""Independent checks for the extinction, spectral and threshold examples."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial
from flint import arb, acb, ctx

ctx.prec = 320
ctx.threads = 1


def require(test, what):
    if not test:
        raise ArithmeticError(what)


@lru_cache(maxsize=None)
def box_cdf(x, n=10):
    """Exact CDF for n uniforms with widths 2^-j by inclusion and exclusion."""
    if x <= 0:
        return Q(0)
    if x >= 1-Q(1,2**n):
        return Q(1)
    u = x*2**n
    mass = sum((-1)**i.bit_count() * (u-i)**n for i in range(int(u)+1))
    return mass / (factorial(n)*2**(n*(n-1)//2))


def enclosure(x):
    low, high = box_cdf(x-Q(1,1024)), box_cdf(x)
    require(0 <= low <= high <= 1, "partial convolution")
    return low, high


def extinction(v):
    lo, hi = enclosure(v)
    a, b = enclosure(2*v)
    c, d = enclosure(2*v-1)
    lower, upper = 2*(a-d), 2*(b-c)
    require(lo > 0 and 0 <= lower <= upper <= 2, "extinction derivative")
    if v < 1:
        require(lower > 0, "nonconstant segment")
    if v == Q(1,2):
        require(lo < Q(1,2) < hi and lower == upper == 2, "junction")
    # The coefficient after substitution is 2 F(v+1/2) - F'(v), divided by F(v).
    if v >= Q(1,2):
        require(0 <= (2-upper)/hi <= (2-lower)/lo < 5, "diagonal bound")
    return ["extinction", v, lo, hi, lower, upper]


def triple(s):
    require([d-10*(-1)**i+2*(-2)**i for i,d in enumerate([8,-6,2,0])] ==
            [0,0,0,-6], "order three")
    w = arb(1)/2**s
    c = (w*w + 2*(1-(2*w).cos()))/(1-w.cos())
    a = (c*w.sin()-2*(2*w).sin())/w
    disc = a*a-4*(c-2)
    require(disc > 0 and c > 0, "real perturbation")
    x, y = (a-disc.sqrt())/2, (a+disc.sqrt())/2
    require(abs(x-2) < 5*w*w and abs(y-4) < 5*w*w and
            abs(c-10) < 5*w*w, "proximity to original equation")
    for z in (acb(0),acb(0,w),acb(0,-w)):
        f = (z-x)*(z-y)-c*(-z).exp()+2*(-2*z).exp()
        require(f.contains(0) and abs(f) < arb("1e-50"), "substitution")
    return ["triple", s, *(t.str(14) for t in (x, y, c, disc))]


def threshold(n):
    # For alpha=1/4, b=3/2, kappa=4 the pulse slope is (n/(n+1))^(9/2).
    # All tests use integer powers or rational lower/upper comparisons.
    lam2 = Q(n,n+1)**9
    require(Q(99,100)**2 < lam2 < 1 and
            lam2 / n**9 == Q(1,(n+1)**9), "slope identity")
    require(Q(1,2)-Q(1,16) > Q(1,3) and
            Q(100,199)+Q(1,16) < Q(2,3), "pulse support")
    require(Q(99,300)>Q(3,10) and Q(1,3)>Q(3,10), "amplitude floor")
    require(Q(1,4)**4 * Q(8,9)**3 > Q(1,5)**4, "Hölder difference")
    lo = (3*n+1)//2
    count = (2*n-1)//2-(lo-1)//2
    require(5*count>=n and 16*(lo-n)**2*n>lo**3, "dyadic mass and distance")
    require(Q(128,n**3)<Q(1,2) and 6000**2 < n**3, "size of p and p prime")
    u = 2**max(28,n.bit_length()-1)
    require(u >= 12800**2 and Q(1,2**178) * Q(2**28,u)**7 <
            Q(1,8*(2*u)**6), "shooting upper bound")
    return ["threshold", n, lam2, count, Q(128,n**3), Q(6000**2,n**3)]


def main():
    print("example\tparameter\ta\tb\tc\td")
    for v in (Q(1,8),Q(1,4),Q(1,2),Q(3,4),Q(7,8),Q(1),Q(3,2)):
        print(*extinction(v), sep="\t")
    for s in (3,6,10,16,24,32):
        print(*triple(s), sep="\t")
    for n in (1024,1025,1537,2048,4096,2**16,2**28,2**40,2**96):
        print(*threshold(n), sep="\t")


if __name__ == "__main__":
    main()
