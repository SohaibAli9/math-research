#!/usr/bin/env python3
"""Additional finite intervals for class counts in BANDS.md."""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd, isqrt
from pathlib import Path

from chain import counts, coefficients, initial_norm, matrix, RAYS, CROSS, missing
from check_matrices import rank
from verify import exact, require

# Coefficients of u,v,w in the second pencil, read across each row.
ALT = (
    "001100000 000000000 000011000 000000000 "
    "000000110 000000000 000000000 000000000",
    "100101002 000100211 102112201 100000010 "
    "200220101 000222001 001210012 200010201",
    "010101001 000100220 011110201 010000020 "
    "020210011 020212002 002220021 010020202",
)
LINES = tuple([[int(c) for c in row] for row in s.split()] for s in ALT)


def alt_pencil(y):
    return [[sum(a*m[i][j] for a,m in zip(y,LINES)) % 3
             for j in range(9)] for i in range(8)]


def check_pencil():
    for y in RAYS:
        p = alt_pencil(y)
        if y != CROSS:
            c = missing(y)
            require(all(row[c] == 0 for row in p))
            require(rank([row[:c]+row[c+1:] for row in p]) == 8)
        else:
            require(rank(p+[[0]*9]) == 3)
            for x in p:
                require(x[0]==x[1]==x[8]==0)
                require(x[2]==x[3] and x[4]==x[5] and x[6]==x[7])


def signs(color):
    return tuple(2 if color & (1 << j) else 1 for j in range(4))


def direction(color, p):
    s = signs(color)
    if p == 0:
        return (1,1) + s + (1,1,1)
    a,b = divmod(p-1,4)
    require(a <= b < 4)
    rest = [v for i,v in enumerate(s) if i not in (a,b)]
    rest += [1]*(3-len(rest))
    return (s[a],s[b]) + tuple(x for x in rest for _ in range(2)) + (1,)


def full_matrix(x, y, coef, p, colors):
    n = len(x)
    require(len(colors) == n-1)
    mat = matrix(x, y, coef)
    if p:
        mat[n:n+8] = [[0]*n+r for r in alt_pencil(y)]
    for i,c in enumerate(colors,1):
        for e,v in enumerate(direction(c,p)):
            mat[i][n+e] = v*x[i-1] % 3
            mat[-1][n+e] = (mat[-1][n+e]+(v-1)*coef[i][e]*x[i]) % 3
    return mat


@cache
def dimension(mask):
    rows = [[1,*signs(c)] for c in range(16) if (mask >> c) & 1]
    # The span has at most five dimensions. Keep only a basis.
    pivots = {}
    for row in rows:
        for i in range(5):
            if row[i] == 0:
                continue
            if i not in pivots:
                pivots[i] = [row[i]*b % 3 for b in row]
                break
            row = [(a-row[i]*b) % 3 for a,b in zip(row,pivots[i])]
    return len(pivots)


@cache
def descent_weights(L):
    n = L+1
    dist = Counter()
    for word in range(1 << n):
        # Bit i marks x_{i+1} nonzero. A 1 followed by 0 is a descent.
        mask = word & ~(word >> 1) & ((1 << L)-1)
        dist[mask] += 2**word.bit_count()*9**(n-word.bit_count())
    require(sum(dist.values())==11**n)
    return tuple((m,m&(m-1),(m & -m).bit_length()-1,t)
                 for m,t in sorted(dist.items()) if m)


@cache
def projected(p):
    require(1 <= p <= 16)
    a,b = divmod(p-1,4)
    require(a <= b)
    return tuple(1 << (((m >> a)&1) + 2*((m >> b)&1)) for m in range(16))


def drops(p, colors):
    L = len(colors)
    words = {0:0}
    rays = {0:0}
    proj = projected(p) if p else ()
    low = extra = 0
    for m,sub,i,t in descent_weights(L):
        w = words[m] = words[sub] | (1 << colors[i])
        low += (9**7-9**(8-dimension(w)))*t
        if p:
            a = rays[m] = rays[sub] | proj[colors[i]]
            extra += 2*(9**4-9**(5-min(3,a.bit_count())))*t
    return exact(low+extra,16), exact(low,16)


def original(L, alt):
    A,B = counts(L)
    if alt:
        n = L+1
        H = sum(9**(j-1)*2**(n-j+1) for j in range(1,n+1))
        R = 11**n-9**n-H
        A += 2*(9**3-1)*(9**(n+2)+9**2*H+9*R)
    return A,B


def check_literal(p, colors, i, j):
    L = len(colors)
    coef = coefficients(L,i,j)
    a,b = original(L,bool(p))
    u,v = drops(p,colors)
    A = B = 0
    for y in product(range(3), repeat=3):
        for x in product(range(3), repeat=L+1):
            t = 9**(L+10-rank(full_matrix(x,y,coef,p,colors)))
            A += t
            if y[0] == 0:
                B += t
    require((A,B)==(a+16*(i+j-u), b+16*(i-v)),(p,L,i,j))
    return 3**(L+4)


def read_row(line):
    code, word = line.split()
    p = int(code)
    colors = tuple(int(c,16) for c in word)
    return p, colors, *drops(p, colors)


COMPLEMENTS = (5,7,11,13,17)


def small_norm_gaps():
    # One byte per candidate s=6m+1. Step eight in m fixes s modulo 16.
    bound = 280000000
    data = bytearray(bound//6+1)
    for u in range(1,isqrt(bound)+1):
        if u%3 == 0:
            continue
        square = u*u
        for v in range(1-u%2,isqrt((bound-square)//3)+1,2):
            data[(square+3*v*v)//6] = 1
    for r in range(8):
        require(bytes(24) not in data[r::8])
    print("PASS 24 consecutive candidates in each residue contain a norm below 280000000")
    # e=6m+1. A prime q=1+f*(e+8-9f) supplies an alternative coefficient.
    # Eligibility requires gcd(e+8,f)=1. Only use this in the stated interval.
    stop = 36000000//6
    valid = data[:stop]
    bound = isqrt(1+max(COMPLEMENTS)*36000000)
    primes = bytearray([1])*(bound+1)
    for r in range(2,isqrt(bound)+1):
        if primes[r]:
            primes[r*r::r] = bytes((bound-r*r)//r+1)
    for f in COMPLEMENTS:
        require(primes[f])
        good = bytearray([1])*stop
        b = 1+9*f*(1-f)
        for r in range(5,bound+1):
            if not primes[r] or f==r:
                continue
            i = (-b*pow(6*f,-1,r))%r
            good[i::r] = bytes((stop-1-i)//r+1)
        i = (-9*pow(6,-1,f))%f
        good[i::f] = bytes((stop-1-i)//f+1)
        valid = bytearray((int.from_bytes(good)|int.from_bytes(valid)).to_bytes(stop))
    for r in range(8):
        require(bytes(10) not in valid[3300000//6+r::8])
    print("PASS combined coefficient gaps at most 480 in all eight progressions")


def auxiliary(C,T,residue):
    X = C-17*C*C/T
    e = int(X)-(int(X)-residue)%16
    while e>=X-480:
        if e%6==1:
            for v in range(isqrt(e//3)+1):
                u = isqrt(e-3*v*v)
                if u*u+3*v*v==e:
                    return e,1,(u,v)
            for f in COMPLEMENTS:
                q = 1+f*(e+8-9*f)
                if (gcd(e+8,f)==1 and q>1 and (q-1)%(3*f)==0 and
                        all(q%p for p in range(2,isqrt(q)+1))):
                    return f+exact(q-1,f),f,(q,)
        e -= 16
    raise ArithmeticError("no auxiliary coefficient")


def small_norm(C, T, residue):
    X = C-17*C*C/T
    require(10**7 < X < 280000000)
    for v in range(isqrt(int(X)//3)+1):
        u = isqrt(int(X)-3*v*v)
        # Try every integer point on the short annulus in this row.
        while u>0 and (s := u*u+3*v*v) >= X-1152:
            if u%3 and s%16==residue:
                require(0<=X-s<=1152 and abs(C-s)<=C/1000)
                return u,v
            u -= 1
    raise ArithmeticError("no point on the annulus")


@cache
def regions():
    data = {}
    for line in Path(__file__).with_name("bands.txt").read_text().splitlines():
        p,colors,a,b = read_row(line)
        L = len(colors)
        require(10 <= L <= 16 and (p != 0) == (L <= 11))
        require(0 <= b <= a)
        data.setdefault(L, []).append((p,colors,a,b))
    output = {}
    covered = 9**27
    for L in range(10,17):
        N = 9**L
        records = data[L]
        A, B = original(L,L<=11)
        aa = [row[2] for row in records]
        bb = [row[3] for row in records]
        gaps = [b-a for a,b in zip(aa,aa[1:])]
        require(min(gaps) > 0)
        G = max(gaps)
        W = aa[-1]-aa[0]
        Q = max(bb)-min(bb)
        R = max(0,max(v-u for u,v in zip(bb,bb[1:])))
        T = A-16*aa[-1]
        z = 8*(B-16*bb[-1])
        require(T >= N*9**10 and T % 2 == 1 and 0 < z <= 8*T)
        J = 19*(N-1)//8
        lo,hi = (F(4400000) if L == 10 else F(9*N,2000)), F(23*N,50)
        normal = F(N,100) if L == 10 else lo
        switch = F(2*N,25) if L == 10 else lo
        require(lo <= normal <= switch < hi < N/2 and switch >= 10**8)
        for C in (switch,hi):
            H = F(999,1000)*(J+W)-F(413,200)*C-8*Q/C
            require(H>0 and (F(25,4)*T)**4 <= H**4*C**3)
        if L == 10:
            require(switch < 280000000 and normal-17*normal*normal/T > 10**7)
            for C in (normal,switch):
                require(F(413,200)*C+(72*T+8*Q)/C <= F(999,1000)*(J+W))
            require(normal < 36000000 and lo-17*lo*lo/T > 3300000+480)
            for C in (lo,normal):
                require(F(413,200)*C+(38*T-z+136*Q)/C <= F(999,1000)*(J+W))
                require(G+136*R/(F(999,1000)*C)+F(1001,500)*C+136 <= J)
        for C in (normal,hi):
            require(G+8*Q/(F(999,1000)*C)+F(1001,500)*C+8 <= J)
        left,right = lo*T+z,hi*T+z
        require(left<=covered<right)
        covered = right
        output[L] = (left,right,T,z,A,B,records)
    require(covered >= 9**41)
    return output


def witness(target, L=None):
    if L is None:
        L = next(k for k,(a,b,*_) in regions().items() if a<=target<=b)
    left,right,T,z,A,B,records = regions()[L]
    require(left<=target<=right and target%2==1)
    C = F(target-z,T)
    residue = (target-z)*pow(T,-1,16) % 16
    if L==10 and C<F(9**L,100):
        s,f,params = auxiliary(C,T,residue)
    else:
        params = (small_norm(C,T,residue) if L==10 and C<F(2*9**L,25)
                  else initial_norm(C,T,residue,False))
        u,v = params
        s,f = u*u+3*v*v,1
    require(abs(C-s)<=C/1000 and gcd(s,8*f)==1)
    N = 9**L
    max_i,max_j = 11*(N-1)//8,N-1
    for p,colors,a,b in records:
        D = exact(target-s*(A-16*a)-8*f*(B-16*b),16)
        if D>=s*(s+8*f):
            break
    require(s*(s+8*f) <= D <= s*(max_i+max_j-s))
    i = D*pow(8*f,-1,s)%s
    j = exact(D-i*(s+8*f),s)
    if j > max_j:
        r = (j-max_j+s+8*f-1)//(s+8*f)
        i += r*s
        j -= r*(s+8*f)
    require(0<=i<=max_i and 0<=j<=max_j)
    A1,B1 = counts(L,i,j)
    a,b = drops(p,colors)
    require(s*(A1+(A-counts(L)[0])-16*a)+8*f*(B1-16*b)==target)
    order_factor = s if f==1 else f*params[0]
    require(order_factor*9**(L+10)*3**(L+6)%16 == target%16)
    return (L,s,f,params,i,j,p,"".join(format(x,"x") for x in colors))


def run():
    check_pencil()
    small_norm_gaps()
    total = sum(check_literal(*x) for x in (
        (0,(0,3,7),82,44), (1,(0,5,10,15),24,2),
        (4,(1,0,3,7),110,29), (11,(15,0,13,7,9),610,422)))
    print("PASS",total,"literal evaluations with both pencils and signed rows")
    examples = 0
    count = 0
    for L,(left,right,T,z,A,B,rows) in regions().items():
        count += len(rows)
        for residue in range(1,16,2):
            for value in (int(left)+17,int((left+right)/2),int(right)):
                witness(value-(value-residue)%16,L)
                examples += 1
    print("PASS",count,"rows in seven overlapping intervals from 9^27 through 9^41")
    print("PASS",examples,"witnesses near endpoints and midpoints")
    print("PASS class count",9**27,witness(9**27))


if __name__ == "__main__":
    run()
