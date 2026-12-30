#!/usr/bin/env python3
"""Verify explicit variable-clock instances of both prescribed-clock schedules.

Knots, clock values and bump breakpoints are exact rational numbers. Arb encloses
the analytic half-sine primitives. The whole line is covered by checking a full
period of the construction (plus guard intervals for earlier samples).
"""
from __future__ import annotations

from bisect import bisect_right
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm

from flint import arb, ctx

ctx.prec = 224
ctx.threads = 1
PI = arb.pi()
T, a, r = Q(72), Q(1), Q(3)
TARGET, SMALL = Q(4000), Q(1, 10**9)
B0 = Q(1, 100000)
PERIODS = (5, 7, 11, 13, 17, 19)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def ball(f):
    return arb(f.numerator) / f.denominator


def zero(v, clue):
    require(v.contains(0) and abs(v) < arb("1e-41"), clue)


class Clock:
    """Delay equals base + a triangular wave of height 1."""

    def __init__(self, j):
        self.period = Q(PERIODS[j-1])
        self.base = 1 + Q(j % 3, 5)
        self.shift = Q(j, 7)
        require(self.base >= a and self.base+1 <= r and 2/self.period <= Q(2,5),
                "clock bounds")

    def __call__(self, t):
        u = (t+self.shift) % self.period
        return t-self.base-2*min(u, self.period-u)/self.period

    def knots(self, start, end):
        h = self.period/2
        n = (start+self.shift)//h + 1
        while n*h-self.shift < end:
            yield n*h-self.shift
            n += 1

    def inverse(self, u):
        t = u+a
        for s in [*self.knots(t, u+r), u+r]:
            if self(s) >= u:
                x = t+(s-t)*(u-self(t))/(self(s)-self(t))
                require(self(x) == u, "rational inverse")
                return x
            t = s
        raise ArithmeticError("inverse range")


CLOCK = [None] + [Clock(i) for i in range(1, len(PERIODS)+1)]


def tent(x, left, right):
    return max(Q(0), 2*min(x-left, right-x)/(right-left))


class Segment:
    def __init__(self, eta, t, end, k, special, g):
        self.eta, self.t, self.end, self.k, self.g = eta, t, end, k, g
        self.u, self.u_end = eta(t), eta(end)
        self.L = self.u_end-self.u
        require(0 < self.L and self.end > self.t, "knot order")
        self.special = special
        if special:  # m=2, positive
            self.base = B0
            self.sign = (-1)**((k+1) % 2)
            self.initial = (1, 0, 1, -1)[k % 4]
            last = (0, 1, -1, 1)[k % 4]
            self.lo, self.hi = Q(9,256), Q(15,256)
            edges = [eta.inverse(self.u_end-z) for z in
                     (self.lo, (self.lo+self.hi)/2, self.hi)]
            require(self.L >= a/4 and self.end-self.t <= T, "four-knot gaps")
        else:
            self.base = Q(1)
            self.sign = (-1)**(k % 2)
            self.initial, last = (TARGET, Q(0)) if k % 2 else (Q(0), TARGET)
            self.lo, self.hi = 3*T/8, 5*T/8
            edges = [self.t+z for z in (self.lo, (self.lo+self.hi)/2, self.hi)]
            require(T-r <= self.L <= T+r and self.end-self.t == T, "two-knot gaps")
        require(all(t < x < end for x in edges), "bump support")
        self.mesh = sorted({t, *eta.knots(t, end), *edges, end})
        ordinary, weighted = self.integrals(end)
        require(ordinary > 0 and weighted > 0, "positive areas")
        if special:
            require(ball(self.base)*ordinary < arb(1)/4, "four-knot baseline")
        goal = self.sign*(last-self.initial-g*(end-t))
        self.ell = (ball(goal)-ball(self.base)*ordinary)/weighted
        require(self.ell > 0 and self.ell < 10**6, "finite positive bump gain")
        zero(self.p(end)-ball(last), "prescribed increment")
        zero(self.p(t)-ball(self.initial), "initial value")

    def weight(self, t):
        return tent(self.u_end-self.eta(t) if self.special else t-self.t,
                    self.lo, self.hi)

    @lru_cache(maxsize=2048)
    def integrals(self, stop):
        """Primitive of (a+b*t)*sin(c*t+d) on affine pieces, both weights."""
        require(self.t <= stop <= self.end, "integration domain")
        ordinary, weighted = arb(0), arb(0)
        scale = ball(self.L)/PI
        for left, right in zip(self.mesh, self.mesh[1:]):
            if stop <= left:
                break
            right = min(stop, right)
            u, v = self.eta(left), self.eta(right)
            lval, rval = self.weight(left), self.weight(right)
            require(self.eta((left+right)/2) == (u+v)/2 and
                    self.weight((left+right)/2) == (lval+rval)/2, "affine pieces")
            c = PI*ball((v-u)/(self.L*(right-left)))
            angle1 = PI*ball((u-self.u)/self.L)
            angle2 = PI*ball((v-self.u)/self.L)
            baseline = (angle1.cos()-angle2.cos())/c
            bump = ((ball(lval)*angle1.cos()-ball(rval)*angle2.cos())/c +
                    ball((rval-lval)/(right-left))*(angle2.sin()-angle1.sin())/c**2)
            ordinary += scale*baseline
            weighted += scale*bump
        return ordinary, weighted

    def p(self, t):
        ordinary, weighted = self.integrals(t)
        return (ball(self.initial+self.g*(t-self.t)) +
                self.sign*(ball(self.base)*ordinary+self.ell*weighted))

    def q_dq(self, s):
        require(self.u <= s <= self.u_end, "q domain")
        angle = PI*ball((s-self.u)/self.L)
        return (self.sign*ball(self.L)*angle.sin()/PI, self.sign*angle.cos())


def pospart(x):
    if x >= 0:
        return x
    if x <= 0:
        return arb(0)
    # If a value near zero has an indeterminate sign, max(x,0) lies in x.
    require(x.contains(0), "positive part")
    return x


def four_times(eta, k):
    n, phase = divmod(k, 4)
    t0 = n*T+a/4  # This always works for these slopes (at least 3/5).
    require(eta(t0)-eta(t0-a/4) >= a/8, "choice of t0")
    if phase == 0:
        return t0
    if phase == 3:
        return n*T+T/2
    return eta.inverse(t0+phase*a/4)


def verify(m, j, delta):
    special = m == 2 and delta == 1
    eta = CLOCK[j]
    if j == 1:
        g = Q(0)
    else:
        # For m=3, j=2, x^0 is both the predecessor of p and sender to q.
        g = SMALL*(-delta if m == 3 and j == 2 else 1)
    if special:
        n = 4*lcm(int(eta.period), int(CLOCK[2].period))
        knot = lambda k: four_times(eta, k)
        count = n//4
    else:
        n = lcm(int(eta.period), 2, int(CLOCK[2].period) if m == 2 else 1)
        knot = lambda k: k*T
        count = n//2
    period = knot(n)-knot(0)
    serial = range(-7, n+2)
    times = [knot(k) for k in serial]
    parts = [Segment(eta, knot(k), knot(k+1), k, special, g) for k in serial]
    for k in range(0, n+1):
        require(knot(k+n) == knot(k)+period, "schedule period")
        require(eta(knot(k)+period) == eta(knot(k))+period, "clock period")
    require(period % eta.period == 0 and
            (m != 2 or period % CLOCK[2].period == 0), "periodic samples")

    def p(s):
        t = bisect_right(times, s)-1
        require(0 <= t < len(parts), "p domain")
        return parts[t].p(s)

    maxgain = arb(0)
    checked = 0
    for index, segment in enumerate(parts):
        k = segment.k
        if k < 0 or k >= n:
            continue
        maxgain = max(maxgain, segment.ell.upper())
        u = segment.u
        q0, dq0 = segment.q_dq(u)
        q_end, dq_end = parts[index-1].q_dq(u)
        zero(q0, "sine starts at zero")
        zero(q_end, "sine ends at zero")
        zero(dq0-segment.sign, "knot derivative")
        zero(dq0-dq_end, "C1 matching")
        if (special and k % 4 == 1) or (not special and k % 2 == 0):
            zero(p(segment.t), "recurrent output zero")
            require(segment.eta(segment.t) == u, "delayed zero")
            checked += 1
        if special:
            test = p(CLOCK[2](u)) if k % 4 == 2 else p(u)
            require(segment.sign*test > arb(1)/2, "four sign constraints")
        for w in (Q(0), Q(1,5), Q(1,2), Q(3,4)):
            s = u+segment.L*w
            q, dq = segment.q_dq(s)
            pv, v = p(s), (p(CLOCK[2](s)) if m == 2 else arb(1))
            if not special:
                require(pv+q*q > arb(1)/100 and v+q*q > arb(1)/100,
                        "two denominator checks")
                A = (2+dq)/(pv+q*q)
                B = 2/(v+q*q)
                aa = (A-B)*q
                zero(dq-(A*pv-B*v+aa*q), "negative input row")
            else:
                theta = arb(1)/16
                f = dq-theta*(pv+v)
                A, B, aa = theta, theta, arb(0)
                for sign in (1, -1):
                    fp = pospart(sign*f)
                    if fp.is_zero():
                        continue
                    pp, vp = pospart(sign*pv), pospart(sign*v)
                    den = q*q+pp*pp+vp*vp
                    require(den > 0, "active denominator")
                    dd = fp/den
                    A += dd*pp
                    B += dd*vp
                    aa += sign*dd*q
                zero(dq-(A*pv+B*v+aa*q), "positive input row")
            require(A > 0 and B > 0, "positive magnitudes")
    require(checked == count, "cycle count")
    return (m, j, delta, str(g), "four" if special else "two",
            period, n, count, int(maxgain.ceil().unique_fmpz()))


def main():
    require(T > 20*r and 2*SMALL*T < Q(1,1000), "initial bounds")
    for j in range(1, 6):
        for k in range(j+1, 7):
            require(any(CLOCK[j](CLOCK[k](Q(t))) != CLOCK[k](CLOCK[j](Q(t)))
                        for t in range(10)), "noncommuting pair")
    print("m\tj\tdelta\tg\tknots per block\tperiod of (p,q)\tintervals\tzero events\tgain upper")
    for m in (2, 3, 5):
        for j in range(1, m):
            for sign in (-1, 1):
                print(*verify(m, j, sign), sep="\t")


if __name__ == "__main__":
    main()
