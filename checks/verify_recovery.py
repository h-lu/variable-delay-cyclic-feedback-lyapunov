#!/usr/bin/env python3
"""Test the coefficient formulas and the oscillations in Example 12.2.

These checks do not assert a numerical value of the smallness threshold.
"""
from itertools import combinations
from flint import arb, ctx

ctx.prec=224
ctx.threads=1
pi=arb.pi()
primes=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53)


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def test(m,delta,mode):
    alpha=pi*(2 if delta==1 else 1)/m
    short=(mode=="short")
    state=(mode=="state")
    omega=[arb(p).sqrt() for p in primes[:m]]
    base=[arb(1)/4096 if short else 2*j*pi+alpha/2 for j in range(m)]
    amplitude=[arb(1)/8192 if short else arb(1)/(16384*(j+1)) if state
               else alpha/(16*omega[j]) for j in range(m)]
    history=2*m*pi
    floor=alpha.sin()/2 if short else (alpha/4).sin()
    require(floor>0, "positive reference margin")
    for j in range(m):
        require(0<base[j]-amplitude[j] and base[j]+amplitude[j]<history,
                "positive bounded lag")
        require(0<amplitude[j]<alpha/4 and amplitude[j]*omega[j]<arb(1)/2,
                "modulation")
        if short:
            require(2*(base[j]+amplitude[j]) < alpha.sin(), "short delay bound")
    times=[k*pi/8 for k in range(-8,9)]
    def eta(j,t):
        return t-base[j]-amplitude[j]*(omega[j]*t).sin()
    # In the state case an equation has no fixed delayed-time maps.
    pairs=0
    if not state:
        for j,k in combinations(range(m),2):
            require(any(abs(eta(j,eta(k,t))-eta(k,eta(j,t)))>arb("1e-25")
                        for t in times), "composition witness")
            pairs+=1
    checked=0
    for phase in (arb(0),pi/2):
        for t in times:
            for i in range(m):
                s=t+i*alpha+phase
                u=s.cos()
                c=arb(0) if i==0 else arb(i+2) if short else arb(i+1)/(16384*m)
                d=(base[i]+amplitude[i]*u.tanh()) if state else t-eta(i,t)
                g=alpha-d
                require(g.sin()>floor,"forward sine bound")
                b=(1+c*alpha.sin())/g.sin()
                a=-c*alpha.cos()-b*g.cos()
                require(b>arb("0.99") and b<(2+c)/floor,"forward coefficient")
                # Use the actual sender including the closing index and sign.
                pred=(t+(i-1)*alpha+phase).cos()
                succ=(t-d+((i+1)%m)*alpha+phase).cos()
                sign=delta if i==m-1 else 1
                residue=a*u+c*pred+sign*b*succ+s.sin()
                require(residue.contains(0) and abs(residue)<arb("1e-55"),
                        "solution substitution")
                require(u*u+succ*succ > floor**2/2, "observation margin")
                if state:
                    deriv=amplitude[i]*(1-u.tanh()**2)
                    db=b*g.cos()*deriv/g.sin()
                    da=-b*deriv/g.sin()
                    require(abs(a+u*da+sign*succ*db)<1+2/floor+8*amplitude[i]/floor**2,
                            "self derivative")
                    require(1+deriv*s.sin()>arb("0.99"), "clock speed on orbit")
                checked+=1
    return [mode,m,delta,len(times),pairs,checked,floor.str(12)]


if __name__=="__main__":
    print("mode\tm\tsign\ttimes\tclock pairs\trow equations\tsine floor")
    for family in ("independent","short","state"):
        for dim in (2,3,4,5,8,12,16):
            for sign in (-1,1):
                if (family,dim,sign)!=("short",2,1):
                    print(*test(dim,sign,family),sep="\t")
