#!/usr/bin/env python3
"""Check the prescribed-clock blocks from the proof of Theorem A.

Exact rational affine clocks, piecewise polynomial integration over Q, and
outward-rounded half-sine integrals. The flags test both classes in Theorem A.
Every block repeats after a common integral period of all clocks.
"""
from fractions import Fraction as Q
from math import lcm
from functools import lru_cache
from flint import arb, ctx
from verify_clocks import Clock, tent, pospart, require, ball, zero

ctx.prec = 256
ctx.threads = 1
PI, R = arb.pi(), Q(3)
BASE = Q(1, 1000000)
SMALL = Q(1, 10**12)


class Map(Clock):
    def __init__(self, j, vanishing):
        super().__init__(j)
        if vanishing:
            self.base, self.shift = Q(0), Q(0)

    def inverse(self, u):
        t = u
        for s in [*self.knots(t, u+R), u+R]:
            if self(s) >= u:
                x = t+(s-t)*(u-self(t))/(self(s)-self(t))
                require(self(x) == u and t <= x <= s, "rational clock inversion")
                return x
            t = s
        raise ArithmeticError("clock inverse")


def cut(s, left, right, length):
    return max(Q(0), min(Q(1), (s-left)/length, (right-s)/length))


def check_primitive():
    # Closed seven-node Newton-Cotes on [0,1], exact through degree 7.
    for n in range(8):
        value = sum(w*Q(i, 6)**n for i, w in enumerate(WEIGHTS))/840
        require(value == Q(1, n+1), "polynomial quadrature")


WEIGHTS = (41, 216, 27, 272, 27, 216, 41)


def integral_poly(f, a, b):
    return (b-a)*sum(w*f(a+(b-a)*Q(i, 6)) for i, w in enumerate(WEIGHTS))/840


def positive_pulse(q):
    if abs(q) >= 8*R:
        return Q(0), Q(0)
    x = (q/(8*R))**2
    return q*(1-x)**2, (1-x)*(1-5*x)


def verify_pulse(m, j, delta, maps):
    d = maps[j]
    T = Q(2)
    a = T-d(T)
    require(a > 0, "stored interval")
    u = d(T)+a/4
    t = d.inverse(u)
    L, U = t-12*R, t+12*R
    require(t-u >= 3*a/4 and T < t <= T+R, "event placement")
    g = SMALL*(-delta if (m, j) == (3, 2) else 1) if j > 1 else Q(0)
    tents = [(t-3*R, t-2*R), (t+2*R, t+3*R)]
    chi = lambda s: cut(s, L, U, 2*R)
    q = lambda s: positive_pulse(s-u)[0]
    w = [lambda s: chi(s)*(BASE*q(d(s))+g)]
    mesh = {L, L+2*R, t, U-2*R, U, *d.knots(L, U)}
    for y in (u-8*R, u, u+8*R):
        mesh.add(d.inverse(y))
    for k, (l, h) in enumerate(tents):
        mesh.update((l, (l+h)/2, h))
        require(R <= (u-d(h) if k == 0 else d(l)-u) and
                (u-d(l) if k == 0 else d(h)-u) <= 4*R, "tent sign margins")
        w.append(lambda s, l=l, h=h: tent(s, l, h)*q(d(s)))
    mesh = sorted(mesh)
    require(mesh[0] == L and mesh[-1] == U, "quadrature interval")
    require((U-L)*(8*R*BASE+abs(g)) < Q(1, 8), "baseline")

    @lru_cache(maxsize=None)
    def integ(a, b, i):
        val = Q(0)
        for lo, hi in zip(mesh, mesh[1:]):
            x, y = max(lo, a), min(hi, b)
            if x < y:
                val += integral_poly(w[i], x, y)
        return val

    coeff = [1]
    for k, (x, y) in enumerate([(L, t), (t, U)]):
        goal = 2*k-1
        area = integ(x, y, k+1)
        require(goal*area > 0, "tent area")
        coeff.append((goal-integ(x, y, 0))/area)
    require(min(coeff) > 0, "positive gains")

    def p(s):
        if s <= L or s >= U:
            return Q(1)
        return 1+sum(h*integ(L, s, i) for i, h in enumerate(coeff))

    require(1+sum(h*integ(L, U, i) for i, h in enumerate(coeff)) == 1,
            "pulse end")
    require(p(t) == q(d(t)) == 0 and q(t) > 0, "row zero")
    require(u-R <= d(u+a/4) <= d(u+a/2) <= u-a/4, "lower bound interval")
    peak = min(p(u), p(maps[2](u)) if m == 2 else Q(1))
    require(peak > 0, "at input zero")
    # Explicit continuum margins for these particular examples. On the
    # neighbourhood of u use the integral; outside it use the q^2 bound.
    low1 = (a/4)*BASE*(a/4)*Q(63, 64)**2
    low2 = (a/8)**2*(1-Q(25, 64))**4
    # 48r |g| is a general bound. Here one can also compare to g=0
    # directly by the exact cancellation of the two adjusted areas.
    require(min(low1, low2, Q(7,8)) > 48*R*abs(g), "uniform denominator margin")
    for s in sorted(set(mesh) | {u, t, u-a/8, u+a/8, u+R, u-R, t+4*R}):
        y, dy = positive_pulse(s-u)
        x, v = p(s), p(maps[2](s)) if m == 2 else Q(1)
        A, B = (2+dy)/(x+y*y), 2/(v+y*y)
        require(A > 0 and B > 0 and dy == A*x-B*v+(A-B)*y*y, "q row")
        b = BASE+sum(lam*tent(s, *I) for lam, I in zip(coeff[1:], tents))
        rhs = b*q(d(s))+g
        diag = (chi(s)-1)*rhs/x if chi(s) != 1 else 0
        require(b > 0 and diag*x+rhs == chi(s)*rhs, "p row")
    peak_bound = int(ball(peak).log().lower().floor().unique_fmpz())
    return "pulse", a, len(mesh)-1, peak_bound, max(coeff[1:])


def trigonometric_piece(l, h, al, ah, wl, wh):
    """Integral of affine w times sin of affine angle pi*alpha."""
    p, q = PI*ball(al), PI*ball(ah)
    c = PI*ball((ah-al)/(h-l))
    return ((ball(wl)*p.cos()-ball(wh)*q.cos())/c +
            ball((wh-wl)/(h-l))*(q.sin()-p.sin())/c**2)


def verify_positive(maps, vanishing):
    d, eta = maps[1:]
    if vanishing:
        u1 = Q(2)
        w = eta(u1)
        t0 = (w+u1)/2
        t1 = d.inverse(u1)
        h = min(t0-w, u1-t0, t1-u1, w-eta(d(t0)))/8
    else:
        h = Q(1, 4)
        z = Q(2)
        u0 = (d(z)+d(z+h))/2
        t0 = d.inverse(u0)
        w = t0-2*h
        u1 = eta.inverse(w)
        t1 = d.inverse(u1)
    u0, L, U = d(t0), w-3*R, t1+3*R
    b = min(h, u0-d(w+h), d(u1+h)-u0, u1-d(u1+2*h),
            (w-h-eta(u0))/2)/2
    require(0 < b <= h and w+2*h <= t0 and t0+2*h <= u1 and u1+3*h <= t1,
            "positive block timing")
    require(d(w+h) <= u0-b and u0+b <= d(u1+h) <= d(u1+2*h) <= u1-b and
            eta(u0+b) <= w-h and eta(u0-b) >= L, "schedule inequalities")
    chi = lambda s: cut(s, L, U, R)
    tents = [(w-h, w), (w, w+h), (u1+h, u1+2*h)]
    mesh = {L, L+R, w, t0, t1, U-R, U, *d.knots(L, U)}
    for l, v in tents:
        mesh.update((l, (l+v)/2, v))
        require(chi(l) == chi(v) == 1, "cutoff")
    for y in (u0-R, u0, u1, u1+R):
        pre = d.inverse(y)
        if L < pre < U:
            mesh.add(pre)
    mesh = sorted(mesh)
    require((U-L)*2*R*BASE < Q(1, 8), "sine baseline")

    def qdq(s):
        if u0 <= s <= u1:
            arg = PI*ball((s-u0)/(u1-u0))
            return -ball(u1-u0)*arg.sin()/PI, -arg.cos()
        dist = min(abs(s-u0), abs(s-u1), R)
        arg = PI*ball(dist/(2*R))
        return ball(2*R)*arg.sin()/PI, (-1 if s < u0 else 1)*arg.cos()

    @lru_cache(maxsize=None)
    def integ(a, v, i):
        total = arb(0)
        weight = chi if i == 0 else lambda s: tent(s, *tents[i-1])
        for x, y in zip(mesh, mesh[1:]):
            l, r = max(x, a), min(y, v)
            if l >= r:
                continue
            wl, wr, dl, dr = weight(l), weight(r), d(l), d(r)
            if wl == wr == 0:
                continue
            require(weight((l+r)/2) == (wl+wr)/2 and d((l+r)/2) == (dl+dr)/2,
                    "piecewise affine")
            if dr <= u0-R or dl >= u1+R:
                total += ball((wl+wr)*(r-l)*R)/PI
            elif dr <= u0:
                total += ball(2*R)/PI*trigonometric_piece(
                    l, r, (u0-dl)/(2*R), (u0-dr)/(2*R), wl, wr)
            elif dl >= u1:
                total += ball(2*R)/PI*trigonometric_piece(
                    l, r, (dl-u1)/(2*R), (dr-u1)/(2*R), wl, wr)
            else:
                require(u0 <= dl < dr <= u1, "negative sine interval")
                total -= ball(u1-u0)/PI*trigonometric_piece(
                    l, r, (dl-u0)/(u1-u0), (dr-u0)/(u1-u0), wl, wr)
        return total

    coeff = [ball(BASE)]
    for i, (s, e, target) in enumerate([(L, w, 1), (w, t0, 1), (t0, U, -2)], 1):
        area = integ(s, e, i)
        require(target*area > 0, "half-sine integral sign")
        coeff.append((target-coeff[0]*integ(s, e, 0))/area)
    require(all(hh > 0 for hh in coeff), "adjusted gains")

    def p(s):
        if s < L or s > U:
            return arb(-1)
        return -1+sum(hh*integ(L, s, i) for i, hh in enumerate(coeff))

    for s, target in ((L, -1), (w, 0), (t0, 1), (U, -1)):
        zero(p(s)-target, "p prescribed values")
    zero(qdq(u1)[0], "q event")
    zero(p(eta(u1)), "delayed p event")
    require(p(u1) > arb(7)/8 and p(eta(u0)) < -arb(7)/8, "crossing input signs")
    theta = arb(1)/16
    for s in sorted(set(mesh) | {u0, u1, u0-b, u0+b, u1-h/2, u1+h/2}):
        x, v = p(s), p(eta(s))
        y, dy = qdq(s)
        f = dy-theta*(x+v)
        A, B, aa = theta, theta, arb(0)
        for sign in (1, -1):
            fp = pospart(sign*f)
            if fp.is_zero():
                continue
            pp, vp = pospart(sign*x), pospart(sign*v)
            den = y*y+pp*pp+vp*vp
            require(den > 0, "active denominator")
            D = fp/den
            A += D*pp
            B += D*vp
            aa += sign*D*y
        require(A > 0 and B > 0, "positive magnitudes")
        zero(dy-(A*x+B*v+aa*y), "positive q row")
        beta = coeff[0]+sum(hh*ball(tent(s, *I)) for hh, I in zip(coeff[1:], tents))
        rhs = beta*qdq(d(s))[0]
        diag = (ball(chi(s))-1)*rhs/x if chi(s) != 1 else arb(0)
        zero(diag*x+rhs-ball(chi(s))*rhs, "positive p row")
    return "crossing", h, len(mesh)-1, -1, max(v.upper() for v in coeff[1:])


def main():
    check_primitive()
    print("m\tj\tdelta\tprofile\tperiod\tconstruction\ta or h\tpieces\tlog input lower\tgain upper")
    for m in (2, 3, 5):
        for vanishing in (False, True):
            maps = [None]+[Map(i, vanishing) for i in range(1, m+1)]
            period = lcm(360, *(int(d.period) for d in maps[1:]))
            require(period > 100*R, "spacing")
            for j in range(1, m+1):
                a = maps[j]
                require(a(Q(0)+period) == a(Q(0))+period, "period")
                require((a(Q(0)) == 0) == vanishing, "joint zeros")
                for k in range(j+1, m+1):
                    b = maps[k]
                    require(any(a(b(Q(i))) != b(a(Q(i))) for i in range(1, 42)), "commutation")
            for j in range(1, m):
                for delta in (-1, 1):
                    if m == 2 and delta == 1:
                        record = verify_positive(maps, vanishing)
                    else:
                        record = verify_pulse(m, j, delta, maps)
                    kind, h, count, low, gain = record
                    top = ball(gain) if isinstance(gain, Q) else gain
                    print(m, j, delta, "joint zeros" if vanishing else "positive",
                          period, kind, h, count, low,
                          int(top.ceil().unique_fmpz()), sep="\t")


if __name__ == "__main__":
    main()
