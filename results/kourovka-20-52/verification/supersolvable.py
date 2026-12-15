#!/usr/bin/env python3
"""Cyclic kernels with all scalar factors split, for SUPER.md."""
from fractions import Fraction as F
from functools import cache
from math import gcd,isqrt
from pathlib import Path
import sys

from construct import (Witness,base_counts,dimensions,floor_log9,residues,
                       round_down,shape_for)
from skew_counts import RANGES,check_pencil,drops,order_factor,starting
from verify import exact,require

LOW = 479000
HIGH = 4450000
SWITCH = 160000000000
FIXED = 10**14
START = 562


def primes(maximum):
    good = bytearray([1])*(maximum+1)
    for p in range(2,isqrt(maximum)+1):
        if good[p]:
            good[p*p::p] = bytes((maximum-p*p)//p+1)
    return [p for p in range(5,maximum+1) if good[p]]


def scalar_flags(top,pool):
    """For e=6i+1, does every prime divisor split modulo 3?"""
    n = (top-1)//6+1
    flags = bytearray([1])*n
    for p in pool:
        if p*p>top:
            break
        if p%3==2:
            pos = (-pow(6,-1,p))%p
            flags[pos::p] = bytes((n-1-pos)//p+1)
    return flags


def primes_for_f(f,first,n,pool):
    """Prime q and gcd(f,e+8)=1 for e=6i+1 in the requested progression."""
    b = 1+9*f*(1-f)+6*first*f
    require(b>pool[-1])
    good = bytearray([1])*n
    for p in pool:
        if f%p:
            pos = (-b*pow(6*f,-1,p))%p
        else:
            pos = (-(9+6*first)*pow(6,-1,p))%p
        good[pos::p] = bytes((n-1-pos)//p+1)
    return good


@cache
def low_coefficients():
    first,end = (LOW+4)//6,(HIGH-1)//6+1
    pool = primes(isqrt(1+571*HIGH))
    choices = [0]*(end-first)
    pending = list(range(end-first))
    for f in range(1,572,2):
        if f%3==0:
            continue
        flags = primes_for_f(f,first,end-first,pool)
        for j in pending:
            if flags[j] and 1008*f<=6*(first+j)+9:
                choices[j] = f
        pending = [j for j in pending if not choices[j]]
        if not pending:
            break
    require(not pending and len(choices)==661833)
    return 6*first+1,choices


@cache
def medium_coefficients():
    pool = primes(isqrt(1+17*36000000))
    flags = scalar_flags(280000000,pool)
    for j in range(8):
        require(bytes(25) not in flags[j::8])
    lo = 3300000//6
    n = 36000000//6
    aux = flags[lo:n]
    for f in (5,7,11,13,17):
        good = primes_for_f(f,lo,n-lo,pool)
        for i in range(len(aux)):
            if good[i] and not aux[i]:
                aux[i] = f
    for j in range(8):
        require(bytes(10) not in aux[j::8])
    return flags,aux


@cache
def inert_counts():
    count = bytearray(400001)
    for p in primes(400000):
        if p%3==2:
            for j in range(p,400001,p):
                count[j] += 1
    return count


def check_axis():
    count = inert_counts()
    coverage = []
    for r in range(1,16,2):
        us,vs = residues(r)
        end = 16000
        for u in range(15800,400001):
            if count[u]>1 or u%24 not in us:
                continue
            gap = 8 if count[u] else (4 if min(vs)%2==0 else 6)
            require(u+1<=end,(u,r,end))
            end = max(end,u+240**2//(24*gap**2))
        require(end>=400000)
        coverage.append(end)
    return coverage


def fixed_norm(X,residue):
    us,vs = residues(residue)
    v = next(t for t in (1,2,3,4) if t in vs)
    u = round_down(isqrt(int(X-3*v*v)),us,24)
    s = u*u+3*v*v
    require(s%16==residue and gcd(u,v)==1 and 0<=X-s and (X-s)**2<=400*X)
    return u,v


def split(x):
    """Exact test on modest inputs. Repeated factors are also checked."""
    require(x>0)
    p = 2
    while p*p<=x:
        if x%p==0:
            if p%3!=1:
                return False
            while x%p==0:
                x //= p
        p += 1
    return x==1 or x%3==1


def split_norm(X,residue,constant):
    us,vs = residues(residue)
    root = isqrt(int(X))
    # For 240 it suffices to search back 150. For 520 use the first U.
    for u in range(root-1,root-152,-1):
        if u%24 not in us:
            continue
        v = isqrt(int((X-u*u)/3))
        for _ in range(8):
            v = round_down(v,vs,8)
            s = u*u+3*v*v
            if (s%16==residue and split(gcd(u,v)) and
                    0<=X-s and (X-s)**4<=constant**4*X):
                return u,v
            v -= 1
    raise ArithmeticError((X,residue,constant))


def auxiliary(C,T,residue):
    X = C-17*C*C/T
    if C>270000000:
        uv = (fixed_norm(X,residue) if C>FIXED else
              split_norm(X,residue,240 if C<=SWITCH else 520))
        s = uv[0]**2+3*uv[1]**2
        require(gcd(s,6)==1)
        return s,1,uv
    e = int(X)-(int(X)-residue)%16
    while e%6!=1:
        e -= 16
    if C<=HIGH:
        start,choices = low_coefficients()
        require(start<=e<=HIGH and 0<=X-e<=48)
        f = choices[(e-start)//6]
    else:
        flags,aux = medium_coefficients()
        while True:
            f = aux[e//6-550000] if C<=35000000 else flags[e//6]
            if f:
                break
            e -= 48
        require(0<=X-e<=(480 if C<=35000000 else 1200))
    s = e-8*(f-1)
    q = 1+f*(e+8-9*f)
    if f==1:
        require(split(q))
    else:
        require(q>1 and all(q%p for p in range(2,isqrt(q)+1)))
    require((q-1)%(3*f)==0 and s==f+exact(q-1,f))
    return s,f,(q,)


def segment(L,lo,hi,words):
    N = 9**L
    J = 19*(N-1)//8
    require(F(480000)<=lo<hi<N-9)
    rows = [drops(w) for w in words]
    W = rows[-1][0]-rows[0][0]
    Q = max(b for a,b in rows)-min(b for a,b in rows)
    G = max([0]+[v[0]-u[0] for u,v in zip(rows,rows[1:])])
    R = max([0]+[v[1]-u[1] for u,v in zip(rows,rows[1:])])
    A,B = starting(L)
    T = A-16*rows[-1][0]
    z = 8*(B-16*rows[-1][1])
    require(T>=9**7*N and T%2==1 and 0<z<=8*T and W>=0)
    for left,right,f,gap,power in (
        (480000,HIGH,571,48,1),
        (HIGH,35000000,17,480,1),
        (35000000,270000000,1,1200,1),
        (270000000,SWITCH,1,240,4),
        (SWITCH,FIXED,1,520,4),
        (FIXED,hi,1,20,2),
    ):
        a,b = max(F(lo),F(left)),min(F(hi),F(right))
        if a>=b:
            continue
        for C in (a,b):
            h = (F(99,100)*(J+W)-F(413,200)*C-
                 (8*f*Q+F(f-1,2)*(T-z//8))/C)
            require(h>0)
            if power==1:
                require(gap*T<=16*C*h,(L,C,gap))
            else:
                require((gap*T)**power<=(16*h)**power*C**(power-1),(L,C,gap))
            require(G+8*f*R/(F(99,100)*C)+F(1001,500)*C+8*f<=J)
    return T*lo+z,T*hi+z,T,z,words


@cache
def regions():
    data = {key:[] for key,lo,hi in RANGES}
    for line in Path(__file__).with_name("skew_words.txt").read_text().splitlines():
        key,w = line.split()
        require(len(w)==int(key.split("-")[0]))
        data[key].append(w)
    covered = 9**20
    parts = []
    def visit(L,lo,hi,words):
        nonlocal covered
        entry = segment(L,F(lo),F(hi),words)
        require(entry[0]<=covered<entry[1],(L,covered))
        parts.append(entry)
        covered = entry[1]
    for key,lo,hi in RANGES:
        visit(int(key.split("-")[0]),lo,hi,data[key])
    for L in range(13,270):
        N = 9**L
        lo = 12800000000 if L==13 else F(9*N,2000)
        visit(L,lo,F(23*N,50),["0"*L])
        if covered>=9**START:
            break
    require(covered>=9**START,(covered,9**START))
    return parts


def short(target,index=None):
    if index is None:
        index = next(k for k,(a,b,*_) in enumerate(regions()) if a<=target<=b)
    left,right,T,z,words = regions()[index]
    require(left<=target<=right and target%2==1)
    L = len(words[0])
    N = 9**L
    C = F(target-z,T)
    residue = (target-z)*pow(T,-1,16)%16
    s,f,params = auxiliary(C,T,residue)
    require(F(99,100)*C<=s<=C and gcd(8*f,s)==1 and s+8*f<N-1)
    A,B = starting(L)
    for w in words:
        a,b = drops(w)
        D = exact(target-s*(A-16*a)-8*f*(B-16*b),16)
        if D>=s*(s+8*f):
            break
    require(s*(s+8*f)<=D<=s*(19*(N-1)//8-s))
    r = s+8*f
    i = D*pow(r,-1,s)%s
    j = exact(D-i*r,s)
    if j>=N:
        h = (j-N)//r+1
        i += h*s
        j -= h*r
    require(0<=i<=11*(N-1)//8 and 0<=j<N)
    require((s*(A+16*(i+j-a))+8*f*(B+16*(i-b)))==target)
    kernel = s if f==1 else f*params[0]
    require(order_factor(L)*kernel>target and order_factor(L)*kernel%16==target%16)
    return s,f,params,i,j,w


def shape(N):
    require(N>=START)
    if N>=40000:
        t = dimensions(N)
    else:
        d = 9
        while True:
            E = 2*(2**(d//2)+2**((d+1)//2))+5
            L = min(2**d-1,N-3*E-3)
            if L>=2**(d-1) and L+3*E+3<=N<2*L+E:
                t = shape_for(d,0,L)
                break
            d += 1
            require(d<=16)
    require(3*t.size-2*t.span+3<=N<t.size+t.span)
    return t


def large(target):
    sh = shape(floor_log9(target))
    A,B = base_counts(sh)
    C = F(target-8*B,A)
    require(C>=9**(2*(sh.size-sh.span)+2) and C<9**sh.span)
    X = C-32*C*C/A
    u,v = fixed_norm(X,(target-8*B)*pow(A,-1,16)%16)
    s = u*u+3*v*v
    D = exact(target-s*A-8*B,16)
    i = D*pow(8,-1,s)%s
    j = exact(D-(s+8)*i,s)
    require(0<=min(i,j) and max(i,j)<9**(sh.span+1))
    w = Witness(sh,u,v,i,j)
    require(w.class_count()==target and w.order()%16==target%16)
    return w


def run():
    check_pencil()
    print("PASS eight real-axis covers",check_axis(),flush=True)
    lo,choices = low_coefficients()
    print("PASS",len(choices),"coefficients with prime q, maximum f",max(choices),flush=True)
    a,b = medium_coefficients()
    print("PASS split-only gap 1200 and combined gap 480",len(a),len(b),flush=True)
    portions = regions()
    print("PASS",len(portions),"intervals up to 9^562, last length",len(portions[-1][-1][0]),flush=True)
    count = 0
    for index,(lo,hi,T,z,words) in enumerate(portions):
        for r in range(1,16,2):
            for x in (int(lo)+17,int((lo+hi)/2),int(hi)):
                short(x-(x-r)%16,index)
                count += 1
    print("PASS",count,"supersolvable finite witnesses",flush=True)
    threshold = max(min(b,T*35000000+z) for a,b,T,z,_ in portions if a<=T*35000000+z)
    require(threshold<9**25)
    print("PASS f=1 suffices above",threshold,"below 9^25")
    for i in (0,7,9,10,12,15,32,len(portions)-1):
        a,b,T,z,_ = portions[i]
        t = int((a+b)/2)|1
        s,f,params,h,k,w = short(t,i)
        A,B = starting(len(w),h,k)
        x,y = drops(w)
        require(s*(A-16*x)+8*f*(B-16*y)==t)
    for j in (562,563,1122,1123,2186,2187,39999,40000,40001):
        w = large(9**j+12)
        require(gcd(w.U,w.V)==1)
    print("PASS primitive numerator examples up to 9^40001+12")


if __name__=="__main__":
    run()
