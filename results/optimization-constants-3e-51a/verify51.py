"""Exact He-Tang certificate and strict comparison with Du's PR 856 witness."""
from fractions import Fraction as F
from math import comb, lcm

def check(ok):
    if not ok:
        raise ArithmeticError("certificate failure")

def polynomial(u,v):
    # Real and imaginary parts of sum q^T R_n, with q = u+iv.
    a,b=[F(0)]*10,[F(0)]*10
    prev,R=[],[1]
    h,j=F(1),F(0)
    for n in range(10):
        for i in range(n):
            h,j=u*h-v*j,u*j+v*h
        for i,r in enumerate(R):
            a[i]+=h*r
            b[i]+=j*r
        # R_1=4x-3, then R_{n+1}=(4x-2)R_n-R_{n-1}.
        nxt=[0]+[4*r for r in R]
        for i,r in enumerate(R):
            nxt[i]-=(2 if n else 3)*r
        for i,r in enumerate(prev):
            nxt[i]-=r
        prev,R=R,nxt
    c=[F(0)]*20
    for i in range(10):
        for k in range(10):
            c[1+i+k]+=4*(a[i]*a[k]+b[i]*b[k])
    return c

def positive(c):
    # Convert power coefficients to Bernstein, then clear denominators.
    n=len(c)-1
    h=[sum(c[i]*comb(k,i)/comb(n,i) for i in range(k+1)) for k in range(n+1)]
    D=lcm(*(x.denominator for x in h))
    stack=[([int(x*D) for x in h],0)]
    depth=leaves=0
    while stack:
        b,d=stack.pop()
        if min(b)>0:
            leaves+=1
            depth=max(depth,d)
            continue
        check(d<120 and b[0]>0 and b[-1]>0)
        # de Casteljau at 1/2, child coefficients multiplied by 2^n.
        left,right=[],[]
        for k in range(n,-1,-1):
            left.append(b[0]<<k)
            right.append(b[-1]<<k)
            b=[x+y for x,y in zip(b,b[1:])]
        stack.extend([(left,d+1),(right[::-1],d+1)])
    return leaves,depth

def main():
    u=F('-0.191205709389592268177816')
    v=F('-0.204897430980860118477991')
    r=F(281,1000)
    check(0<u*u+v*v<r*r<1)
    tail=2*r**55/(1-r**11)
    target=F('0.58507881967451359318')
    cap=F(1709171425067672191218090,10**24)
    check(cap+tail < 1/target)
    check(cap>0)
    c=[-x for x in polynomial(u,v)]
    c[0]+=cap*cap
    print("positive Bernstein cover (leaves, depth)",positive(c))
    t=F('-2.30095711576306439')
    K=F('3.5681854422336827')
    check(1/K<r)
    old=polynomial((1-t*t)/(1+t*t)/K,2*t/(1+t*t)/K)
    upper=F('0.58507881967451358914')
    check(sum(old)>(1/upper+tail)**2)
    check(upper>F('0.58507881967451358') and target-upper>F(4,10**18))
    print("Du witness beta <",upper,"<",target,"< C51")
if __name__=='__main__':
    main()
