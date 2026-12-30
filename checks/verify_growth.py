#!/usr/bin/env python3
"""Finite interval checks for the constructed smooth sharpness example.

Here s = -1/(8u), I_* = 80 and L_n = (1+n/100)^3. We use the exact
scaled polynomial recurrence rather than numerical differentiation. See
README.md for choices of cutoff functions and the bounds valid for all k.
"""
from fractions import Fraction as Rat
from functools import lru_cache
from flint import arb, acb, ctx

ctx.prec = 384
ctx.threads = 1
PI = arb.pi()
LAYERS = (0, 1, 2, 3, 5, 8, 12, 16)


def require(cond, message):
    if not cond:
        raise ArithmeticError(message)


def cutoff(k):
    return 80+20*k


@lru_cache(maxsize=None)
def polynomial(k):
    if k == 0:
        return (acb(1),)
    a = polynomial(k-1)
    p = [acb(0) for _ in range(len(a)+4)]
    for j, v in enumerate(a):
        p[j] += v
        p[j+3] -= acb(0, PI/4)*v
        p[j+4] += (j-5*(k-1))*v/4
    return tuple(p)


def value(k, j, u):
    # Normalized F^(k), sign (-1)^(k+j) and a positive factor omitted.
    w = 1/u
    y = acb(0)
    for p in reversed(polynomial(k)):
        y = y*w+p
    angle = (u-j)*PI
    return y.real*angle.sin()+y.imag*angle.cos()


@lru_cache(maxsize=None)
def root(k, j):
    # The analytic phase bound proves uniqueness. Bisection gives enclosures.
    if k == 0:
        return arb(j)
    l, h = arb(j), arb(j)+arb(1)/16
    require(j > 10*(k+1), "cutoff")
    require(value(k, j, l) < 0 and value(k, j, h) > 0, "bracket")
    for _ in range(90):
        mid = (l+h)/2
        sign = value(k, j, mid)
        if sign < 0:
            l = mid
        elif sign > 0:
            h = mid
        else:
            raise ArithmeticError("insufficient precision")
    z = (l+h)/2+arb(0, (h-l)/2)
    require(value(k, j, z).contains(0), "root enclosure")
    return z



def real(x):
    return arb(x.numerator)/x.denominator


def time(k, j):
    return -1/(8*root(k, j))


@lru_cache(maxsize=None)
def band(label):
    h = max(0, (label-80+19)//20)
    j = label-h
    center = j - Rat(2 if label == cutoff(h) else 1, 3)
    left, right = [-1/(8*(center+v)) for v in (-Rat(1,16), Rat(1,16))]
    require(-Rat(1,4) < left < right < 0, "reference interval")
    return left, right


def slot(k, i, reverse=False):
    start, end = band(i)
    q = 2*i-k
    require(q >= 2 and i <= cutoff(k), "label range")
    a, b = Rat(1, 5*q), Rat(1, 20*q*q)
    l, r = start+a*(end-start), start+(a+b)*(end-start)
    require(start < l < r < start+(end-start)/3, "descent in first third")
    if reverse:
        l, r = start+end-r, start+end-l
    return real(l), real(r)


def prescribed(k, i):
    return i == cutoff(k) or (k >= 1 and cutoff(k-1) < i < cutoff(k))


def crossing(k, i):
    if prescribed(k, i):
        return time(k, i-k), arb(1)/(i**8)
    l, r = slot(k, i, True)
    return (l+r)/2, r-l


def loga(k, i):
    return -(arb(2*i-k)**2)/4


def compare_weights(k):
    # Verify scaled ratios without any transcendental rounding, including
    # iterates passing through the block indexed by the bump itself.
    count = 0
    for m in (1, 2, 3, 7):
        j = k//m
        for n in range(20):
            for d in (1, 2, 3, 8, 17, 43):
                lo, hi = (100+abs(n-j))**3, (100+abs(n+d-j))**3
                require(min(lo,hi)*(100+d)**3 >= max(lo,hi)*100**3,
                        "submultiplicative weight interval")
                count += 1
    return count


def compare_roots(k):
    # All special crossings of k+1 that overlap row k, including their
    # incoming short interpolations and both joins at the repeated phase.
    first, last = cutoff(k), cutoff(k+1)
    for i in range(first+1, last+1):
        j, d = i-k-1, arb(1)/i**8
        y, z, next_y = time(k, j), time(k+1, j), time(k, j+1)
        require(real(band(i)[1])+d < y < z < next_y, "interlacing or band")
        require((z-y)*i**5 > arb(1)/100 and y+1000*d < z,
                "margin between modification and crossing")
        if i < last:
            require(z+d < real(band(i+1)[0]), "next band")
        else:
            require(real(band(i+1)[1])+d < y, "repeated phase")
        # The derivative height bound is exp(-i^4/32) when u >= i/2.
        # A normalized coefficient sum at u=i/2 tested on every such row.
        for h in (k, k+1, k+2):
            u = arb(i)/2
            w = 1/u
            coeff = sum(abs(a)*(w**p) for p, a in enumerate(polynomial(h)) if p)
            require(coeff < arb(1)/100 and 5*h*w*coeff < arb(1)/100,
                    "phase polynomial tail")
            require(2*(32*u**5)**h < (u**4/2).exp(), "derivative bound")
        # Bounds on the dip and the final interpolation from the steps.
        tail = (-arb(i)**4/32).exp()
        S = arb(-(9 if i == last else 4)*i*i).exp()
        input_floor = arb(-4*(i+1)**2 if i == last else -i*i).exp()
        require(128*(S+tail)/d < input_floor, "dip or terminal interpolation")
        require(128*tail < d*S, "smooth numerator at the crossing")
        if i < last:
            require(64*(arb(-i)+arb(k+1)/2).exp() < d,
                    "outer steps at a prescribed zero")
    return (time(k+1, first-k)-time(k, first-k))*first**5


def layer(k):
    total, ordinary, fixed = arb(0), 0, 0
    prev = arb(-1)/4
    for i in range((k+1)//2+1, cutoff(k)+1):
        require(band(i)[1] < band(i+1)[0], "band order")
        l, r = slot(k, i)
        z, w = crossing(k, i)
        require(prev < l < r < z-w/4, "row order")
        if k < 2*i-2:
            after = slot(k+1, i)
            next_z, next_w = crossing(k+1, i)
            require(r < after[0] < after[1] < next_z-next_w/4,
                    "input before descent")
            require(next_z+next_w/4 < z-w/4, "crossing order")
            input_label = i-1
        else:
            input_label = i  # rise at the centre
        exponent = loga(k, i-1)-loga(k+1, input_label)
        ratio = (exponent+arb(i)-arb(k)/2).exp()
        require(ratio < 4, "descent vs Gaussian majorant")
        total += 128*(arb(k)/2-i).exp()
        if i < cutoff(k):
            require(z+w/4 < slot(k+1,i+1)[0], "next input descent")
            require(loga(k, i) < loga(k+1, i), "central slope")
            if not prescribed(k, i):
                total += 128*(arb(k)/2-i).exp()
        if prescribed(k, i):
            fixed += 1
        else:
            ordinary += 1
        prev = z+w/4
    gap = compare_roots(k)
    require(total < 150, "one-sided majorant integral away from centre")
    return [k, cutoff(k), ordinary, fixed, gap.str(10), total.str(9), compare_weights(k)]


def main():
    print("k\tI_k\tfree crossings\tprescribed crossings\tfirst gap times I_k^5"
          "\tbump mass upper estimate\tweight comparisons")
    for k in LAYERS:
        print(*layer(k), sep="\t")


if __name__ == "__main__":
    main()
