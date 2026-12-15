#!/usr/bin/env python3
"""Alternate solvability proof for the excluded deficiency. No imports from the main sieve."""
from math import gcd

D = 262144
TOP = 27*D//16


def check(ok,data=None):
    if not ok:
        raise ArithmeticError(data)


def factor(t):
    f = {}
    p = 3
    while p*p<=t:
        if t%p==0:
            f[p]=0
            while t%p==0:
                t//=p
                f[p]+=1
        p+=2
    if t>1:
        f[t]=1
    return f


def divisors(f):
    a = [1]
    for p,b in f.items():
        a = [x*p**i for x in a for i in range(b+1)]
    return a


def candidates():
    for r in range(3,TOP+1,2):
        f = factor(r)
        if len(f)<3:
            continue
        q = max(f)
        for p,a in f.items():
            if a>2:
                continue
            h = r//p**a
            aut = (p-1)*(p*p-1 if a==2 else 1)
            if not any(d>=q and d%p==1 and gcd(h//d,aut)>1
                       for d in divisors({t:b for t,b in f.items() if t!=p})):
                break
        else:
            yield r,q


def main():
    orders = list(candidates())
    pairs = []
    for r,q in orders:
        c = max(q,15)
        for n in range(r,TOP+1,2*r):
            if n>D and n%3==0 and (n-D)*r*c<=n*(r+c-1):
                pairs.append((r,n//r))
    check(pairs==[(4725,57),(4725,59),(7371,37),(7425,37),(14175,19)],pairs)
    print("PASS",len(orders),"possible simple orders and five pairs",pairs)
    for r,p in pairs[1:]:
        check(factor(p)=={p:1} and r%p and gcd(r*p,r*p-D)==1)
        fixed = {u for u in divisors(factor(r)) if u<r and (r-u)%p==0}
        check(all(u<=99 for u in fixed))
        check(r+(p*p-1)*99<p*(r*p-D))
        print("PASS",r,p,"proper fixed sizes",sorted(fixed))
    h=14175
    k=h*19-D
    check(h*19==4725*57==269325)
    check({d for d in divisors(factor(h)) if d%19==1}=={1,h})
    check(3*19+h-1<3*k and 9*(15+4725-1)<15*k)
    print("PASS Sylow 19 alternatives at order 269325")


if __name__=="__main__":
    main()
