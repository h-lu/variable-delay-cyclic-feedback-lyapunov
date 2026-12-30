#!/usr/bin/env python3
"""Sample the explicit solution of Example 2.1 including removable zeros."""
from flint import arb, ctx
from itertools import combinations

ctx.prec = 224
ctx.threads = 1
pi=arb.pi()


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def zero(x, where):
    require(x.contains(0) and abs(x)<arb("1e-55"), where)


def x(j,t):
    if j==0:
        return 1-t.cos()
    if j==1:
        return -t.sin()
    return (t+j).cos()-2


def dx(j,t):
    if j==0:
        return t.sin()
    if j==1:
        return -t.cos()
    return -(t+j).sin()


def test(m,sign):
    # The derivative of exp(-t^2) sin t has modulus at most 2.
    alphas=[arb(j)/1024 for j in range(1,m+1)]
    require(pi-alphas[-1]>2 and 2*alphas[-1]<arb("0.02"),"uniform bounds")
    g=(-pi*pi).exp()
    pairs=0
    for a,b in combinations(alphas,2):
        difference=(1+b*g)*(1-a)-(1+a*g)*(1-b)
        require(difference > arb(1)/1024, "composition derivatives")
        pairs+=1
    samples=zeros=0
    for k in range(-32,33):
        t=k*pi/8
        u=(-t*t).exp()
        eta=[t-pi-a*u*t.sin() for a in alphas]
        if k%8==0:
            # Limit at n*pi by differentiation.
            b0=1/(1-alphas[0]*u*(-1)**(k//8))
        else:
            b0=t.sin()/(t-alphas[0]*u*t.sin()).sin()
        require(arb("0.98") < b0 < arb("1.02"), "forward row 0")
        if m==2:
            # At odd n the quotient in row 1 has a double cancellation.
            b1=1/(2*(1+alphas[1]*u)**2) if k%16==8 else (
                (1+t.cos())/(2*(1-eta[1].cos())))
            c1=arb(1)/2
            require(arb("0.48")<b1<arb("0.52"),"forward pair")
        else:
            b1=-1/x(2,eta[1])
            c1=arb(1)
            require(arb("0.33")<b1<arb("1.01"),"forward chain")
        for i in range(m):
            forward=(b0 if i==0 else b1 if i==1 else arb(1))
            reverse=(arb(0) if i==0 else c1 if i==1 else arb(1))
            s=(sign if i==m-1 else 1)
            pred=x(i-1,t) if i else arb(0)
            succ=x((i+1)%m,eta[i])
            a=(arb(0) if i<2 else (dx(i,t)-pred-s*succ)/x(i,t))
            require(abs(a)<8,"bounded diagonal")
            zero(dx(i,t)-(a*x(i,t)+reverse*pred+s*forward*succ),"equation")
        if k%16==0:
            zero(x(0,t),"zero output")
            zero(x(1,eta[0]),"zero input")
            require(abs(x(0,t-pi))>1,"nonzero history for r=4")
            zeros+=1
        samples+=1
    return [m,sign,pairs,samples,m*samples,zeros]


if __name__=="__main__":
    print("m\tsign\tnoncommuting pairs\ttimes\trow equations\tadjacent zeros")
    for dim in range(2,9):
        for delta in ([-1] if dim==2 else [-1,1]):
            print(*test(dim,delta),sep="\t")
