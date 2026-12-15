#!/usr/bin/env python3
"""The additional interval from 9^26 to 9^27 in BANDS.md."""
from fractions import Fraction as F
from functools import cache
from math import gcd, isqrt
from pathlib import Path
import sys

from bands import original, read_row
from chain import counts
from verify import exact, require

LOW, HIGH = 479000, 4450000
FMAX = 571
N = 9**10
M1, M2 = 11*(N-1)//8, N-1


@cache
def coefficients_sieve():
    # Index i denotes e = 6i+1. A nonzero entry is an admissible f.
    first, end = (LOW+4)//6, (HIGH-1)//6+1
    e0 = 6*first+1
    count = end-first
    table = [0]*count
    for u in range(1,isqrt(HIGH)+1):
        if u%3==0:
            continue
        for v in range(1-u%2,isqrt((HIGH-u*u)//3)+1,2):
            e = u*u+3*v*v
            if e>=LOW:
                table[(e-e0)//6] = 1
    top = isqrt(1+FMAX*HIGH)
    flags = bytearray([1])*(top+1)
    for r in range(2,isqrt(top)+1):
        if flags[r]:
            flags[r*r::r] = bytes((top-r*r)//r+1)
    primes = [r for r in range(5,top+1) if flags[r]]
    pending = [i for i,f in enumerate(table) if not f]
    for f in range(5,FMAX+1,2):
        if f%3==0:
            continue
        good = bytearray([1])*count
        b = 1+f*(e0+8-9*f)
        require(b>top)
        for r in primes:
            if f%r==0:
                i = -(e0+8)*pow(6,-1,r)%r
            else:
                i = -b*pow(6*f,-1,r)%r
            good[i::r] = bytes((count-1-i)//r+1)
        for i in pending:
            if good[i] and 1008*f <= e0+6*i+8:
                table[i] = f
        pending = [i for i in pending if not table[i]]
        if not pending:
            break
    require(all(table) and 1008<=e0+8 and e0+6*(count-1)<=HIGH)
    return e0,table


@cache
def interval():
    rows = []
    for line in Path(__file__).with_name("lower_words.txt").read_text().splitlines():
        p,word,a,b = read_row(line)
        require(len(word)==10 and 1<=p<=16 and 0<=b<=a)
        if rows:
            da,db = a-rows[-1][2], b-rows[-1][3]
            require(100*da<=237*N)
            require(100*(125*da+db)<=237*125*N)
        rows.append((p,word,a,b))
    require(len(rows)==14276)
    A,B = original(10,True)
    T = A-16*rows[-1][2]
    z = 8*(B-16*rows[-1][3])
    W = rows[-1][2]-rows[0][2]
    Q = max(r[3] for r in rows)-min(r[3] for r in rows)
    require(T>=N*9**10 and T%2==1 and 0<z<=8*T and W>0)
    lo,hi = 480000,HIGH
    require(lo*T+z <= 9**26 < 9**27 <= hi*T+z)
    require(F(lo)-17*F(lo*lo,T)>LOW+48)
    require(17*F(hi,T)+F(48+8*(FMAX-1),lo)<F(1,100))
    J = M1+M2
    require(F(237,100)*N+2*hi+8*FMAX <= J)
    for C in (lo,hi):
        correction = 3*T+(FMAX-1)*(T-z//8)//2+8*FMAX*Q
        require(F(413,200)*C+F(correction,C) <= F(99,100)*(J+W))
    return A,B,T,z,rows


def matched_factor(e):
    e0,table = coefficients_sieve()
    require(e0<=e<=HIGH and e%6==1)
    f = table[(e-e0)//6]
    s = e-8*(f-1)
    require(gcd(f,6)==1 and gcd(s,8*f)==1 and 1000*f<=s)
    if f==1:
        for v in range(isqrt(e//3)+1):
            u = isqrt(e-3*v*v)
            if u*u+3*v*v==e:
                return s,f,(u,v)
        raise ArithmeticError(e)
    q = 1+f*(e+8-9*f)
    require(q>1 and (q-1)%(3*f)==0 and all(q%p for p in range(2,isqrt(q)+1)))
    require(s == f+(q-1)//f)
    return s,f,(q,)


def witness(target):
    A,B,T,z,rows = interval()
    C = F(target-z,T)
    require(target%2==1 and 480000<=C<=HIGH)
    X = C-17*C*C/T
    residue = (target-z)*pow(T,-1,16)%16
    e = int(X)-(int(X)-residue)%16
    while e%6!=1:
        e -= 16
    require(0<=X-e<=48 and LOW<=e<=HIGH)
    s,f,params = matched_factor(e)
    require(F(99,100)*C<=s<=C and s+8*f<M2)
    for p,word,a,b in rows:
        D = exact(target-s*(A-16*a)-8*f*(B-16*b),16)
        if D>=s*(s+8*f):
            break
    require(s*(s+8*f) <= D <= s*(M1+M2-s))
    i = D*pow(8*f,-1,s)%s
    j = exact(D-i*(s+8*f),s)
    if j>M2:
        c = (j-M2+s+8*f-1)//(s+8*f)
        i += c*s
        j -= c*(s+8*f)
    require(0<=i<=M1 and 0<=j<=M2)
    a0,_ = counts(10)
    a1,b1 = counts(10,i,j)
    require(s*(a1+(A-a0)-16*a)+8*f*(b1-16*b)==target)
    factor = s if f==1 else f*params[0]
    require(factor*9**20*3**16%16==target%16)
    return 10,s,f,params,i,j,p,"".join(format(x,"x") for x in word)


def run():
    base,table = coefficients_sieve()
    print("PASS",len(table),"successive coefficients from",base,"through",
          base+6*(len(table)-1),"maximum f",max(table))
    A,B,T,z,rows = interval()
    print("PASS",len(rows),"signed rows cover 9^26 through 9^27")
    for r in range(1,16,2):
        for C in (480000,500000,800000,1800000,3400000,HIGH):
            t = C*T+z
            if C==480000:
                t += 16
            witness(t-(t-r)%16)
    print("PASS 48 witnesses in all odd residues")
    print("PASS class count",9**26,witness(9**26))
    if len(sys.argv)>1:
        from check_bands import literal_cutoff
        literal_cutoff(sys.argv[1],9**26,witness(9**26))


if __name__=="__main__":
    run()
