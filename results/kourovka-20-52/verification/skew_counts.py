#!/usr/bin/env python3
"""Alternating matrix certificates in SKEW.md. All calculations are exact."""
from fractions import Fraction as F
from functools import cache
from itertools import product
from math import gcd
from pathlib import Path
import subprocess
import sys

from bands import auxiliary, descent_weights, small_norm, small_norm_gaps
from chain import CROSS, RAYS, alpha, coefficients, initial_norm, missing, offset
from check_matrices import rank
from lower import coefficients_sieve, matched_factor
from verify import exact, require

PENCIL = (
    "00000000000 00000000000 00000110002 00002002010 00010120020 "
    "00202001011 00201000021 00010200022 00000000000 00021211000 00100221000",
    "00000000210 00000000000 00002121120 00002201012 00110202111 "
    "00211010200 00100200101 00221000120 10202122001 20122001002 00012020210",
    "00000000000 00000000101 00001212210 00002201012 00210011202 "
    "00110011211 00202200110 00122200202 02101121000 00220220002 02011201010",
)
BASE = tuple([[int(c) for c in row] for row in s.split()] for s in PENCIL)
DIRECTIONS = (0,656,716,1,657,717,2,658,718,996)
ZERO = (0,0,0)

# Ranges for C, with the key for selecting words of a common length.
RANGES = (
    ("7-13",480000,1600000),
    ("7-10",1400000,3200000),
    ("7-6",2900000,4150000),
    ("7-4",3900000,4450000),
    ("8",480000,18000000),
    ("9",1600000,170000000),
    ("10",16000000,1500000000),
    ("11",147000000,14000000000),
    ("12",1250000000,F(23*9**12,50)),
)


@cache
def pencil(y):
    return [[sum(a*m[i][j] for a,m in zip(y,BASE)) % 3
             for j in range(11)] for i in range(11)]


def check_pencil():
    for y in (ZERO,*RAYS):
        E = pencil(y)
        require(all((E[i][j]+E[j][i])%3==0 for i,j in product(range(11),repeat=2)))
        require(rank(E)==(0 if y==ZERO else 4 if y==CROSS else 10))
        if y != ZERO:
            for c in ((0,1,8) if y==CROSS else (missing(y),)):
                require(not any(E[c]))


@cache
def direction(index):
    d = DIRECTIONS[index]
    return tuple([1+((d>>j)&1) for j in range(8)] + [1,(d//256)%3,(d//768)%3])


def matrix(x,y,table,word):
    n = len(x)
    require(n == len(table) == len(word)+1)
    z = 2*n
    m = z+12
    mat = [[0]*m for _ in range(m)]

    def edge(i,j,t):
        mat[i][j],mat[j][i] = t%3,(-t)%3

    D = [direction(int(k)) for k in "0"+word]
    for i,xi in enumerate(x):
        b = x[i-1] if i>0 else 0
        edge(i,n+i,xi)
        edge(z,n+i,b)
        for e in range(11):
            edge(i,z+1+e,b*D[i][e])
    E = pencil(tuple(y))
    for e in range(11):
        t = 0
        if e<9:
            t = offset(y)[e] + sum(x[i]*table[i][e]*D[i][e] for i in range(n))
        edge(z,z+1+e,t)
        for j in range(e+1,11):
            edge(z+1+e,z+1+j,E[e][j])
    return mat


@cache
def starting(L,i=0,j=0):
    """Class sums for a single repeated direction, with arbitrary digits."""
    n = L+1
    c = coefficients(L,i,j)
    H = sum(9**(h-1)*2**(n-h+1) for h in range(1,n+1))
    R = 11**n-9**n-H
    A = B = 9**(n+6)+9**5*H+9**4*R
    A += 2*(9**(n+3)+9**3*H+9**2*R)
    for y in RAYS:
        if y == CROSS:
            continue
        e = missing(y)
        h = offset(y)[e]
        value = 9**n*(1+8*int(h==0))+exact(R,9)
        tail = alpha(h)
        for r in reversed(range(n)):
            total = 2**(n-r)
            zeros = exact(total+tail*alpha(c[r][e]),3)
            require(0<=zeros<=total)
            value += 9**r*(total+8*zeros)
            tail *= alpha(c[r][e]-1)
        A += 2*value
        if y[0]==0:
            B += 2*value
    return A,B


@cache
def reductions(mask):
    """9^5 times the loss factors for field vectors with this descent set."""
    D = [direction(j) for j in range(10) if mask>>j&1]
    require(D)
    A = B = 0
    for y in (ZERO,*RAYS):
        E = pencil(y)
        block = [row+[(-d[e])%3 for d in D] for e,row in enumerate(E)]
        block += [list(row)+[0]*len(D) for row in D]
        r = exact(rank(block),2)
        r0 = 1 if y==ZERO else 3 if y==CROSS else 6
        require(r0<=r<=10)
        value = (9**(10-r0)-9**(10-r))*(1 if y==ZERO else 2)
        A += value
        if y[0]==0:
            B += value
    return A,B


@cache
def drops(word):
    require(set(word) <= set("0123456789"))
    if len(set(word))==1:
        return 0,0
    states = {0:0}
    A = B = 0
    for k,sub,i,t in descent_weights(len(word)):
        m = states[k] = states[sub] | (1 << int(word[i]))
        a,b = reductions(m)
        A += t*a
        B += t*b
    return exact(A,16*9**5),exact(B,16*9**5)


def literal(word,i,j):
    L = len(word)
    table = coefficients(L,i,j)
    A = B = 0
    for y in product(range(3),repeat=3):
        for x in product(range(3),repeat=L+1):
            mat = matrix(x,y,table,word)
            w = 9**(L+7-exact(rank(mat),2))
            A += w
            if y[0] == 0:
                B += w
    a,b = drops(word)
    a0,b0 = starting(L)
    require((A,B) == (a0+16*(i+j-a), b0+16*(i-b)))
    return 3**(L+4)


def order_factor(L):
    return 9**(L+7)*3**(L+6)


def segment(L,lo,hi,words):
    lo,hi = F(lo),F(hi)
    N = 9**L
    require(480000<=lo<hi and hi+8<N-1)
    rows = [drops(word) for word in words]
    W = rows[-1][0]-rows[0][0]
    Q = max(b for a,b in rows)-min(b for a,b in rows)
    G = max([0]+[v[0]-u[0] for u,v in zip(rows,rows[1:])])
    R = max([0]+[v[1]-u[1] for u,v in zip(rows,rows[1:])])
    A,B = starting(L)
    T = A-16*rows[-1][0]
    z = 8*(B-16*rows[-1][1])
    require(T>=9**7*N and T%2==1 and 0<z<=8*T and W>=0)
    J = 19*(N-1)//8
    for left,right,f,coef in (
        (lo,4450000,571,3),
        (4450000,35000000,17,30),
        (35000000,270000000,1,72),
        (270000000,hi,1,None),
    ):
        begin,end = max(lo,F(left)),min(hi,F(right))
        if begin>end or (begin==end and ((begin==hi and left==hi)
                                          or (end==lo and right==lo))):
            continue
        for C in (begin,end):
            if coef:
                e = (coef*T+F(f-1,2)*(T-z//8)+8*f*Q)/C
                require(F(413,200)*C+e <= F(99,100)*(J+W))
            else:
                H = F(99,100)*(J+W)-F(413,200)*C-8*f*Q/C
                require(H>0 and (F(25,4)*T)**4<=H**4*C**3)
            require(G+8*f*R/(F(99,100)*C)+F(1001,500)*C+8*f <= J)
    return T*lo+z,T*hi+z,T,z,words


@cache
def class_regions():
    data = {key:[] for key,lo,hi in RANGES}
    for line in Path(__file__).with_name("skew_words.txt").read_text().splitlines():
        key,word = line.split()
        require(len(word)==int(key.split("-")[0]))
        data[key].append(word)
    covered = 9**20
    output = []
    for key,lo,hi in RANGES:
        L = int(key.split("-")[0])
        entry = segment(L,lo,hi,data[key])
        require(entry[0]<=covered<entry[1],(key,entry[:2],covered))
        output.append(entry)
        covered = entry[1]
    for L in range(13,68):
        N = 9**L
        entry = segment(L,F(9*N,2000),F(23*N,50),["0"*L])
        require(entry[0]<=covered<entry[1],L)
        output.append(entry)
        covered = entry[1]
    require(covered>=9**144)
    return output


@cache
def defect_regions():
    covered = 9**120
    output = []
    for L in range(45,77):
        N = 9**L
        A,B = starting(L)
        T = order_factor(L)-A
        lo,hi = F(N,256),F(49*N,50)
        require(T>=9**10*N and 9**14<=lo<hi)
        for C in (lo,hi):
            H = F(117*N,50)-F(413,200)*C
            require(H>0 and (F(11,25)*T)**4<=H**4*C**3)
        entry = (T*lo-8*B,T*hi-8*B,T,-8*B,["0"*L])
        require(entry[0]<=covered<entry[1],L)
        output.append(entry)
        covered = entry[1]
    require(covered>=9**199)
    return output


def witness(target, defect=False, index=None):
    regions = defect_regions() if defect else class_regions()
    if index is None:
        index = next(k for k,(a,b,*_) in enumerate(regions) if a<=target<=b)
    left,right,T,z,words = regions[index]
    require(left<=target<=right and (target%16==0 if defect else target%2==1))
    L = len(words[0])
    N = 9**L
    C = F(target-z,T)
    A,B = starting(L)
    if defect:
        params = initial_norm(C,T,None,True)
        s,f = params[0]**2+3*params[1]**2,1
    else:
        residue = (target-z)*pow(T,-1,16)%16
        if C<=4450000:
            X = C-17*C*C/T
            e = int(X)-(int(X)-residue)%16
            while e%6!=1:
                e -= 16
            require(0<=X-e<=48)
            s,f,params = matched_factor(e)
        elif C<=35000000:
            s,f,params = auxiliary(C,T,residue)
        else:
            params = (small_norm(C,T,residue) if C<=270000000
                      else initial_norm(C,T,residue,False))
            s,f = params[0]**2+3*params[1]**2,1
    require(F(99,100)*C<=s<=F(1001,1000)*C and gcd(8*f,s)==1 and s+8*f<N-1)
    for word in words:
        a,b = drops(word)
        D = exact((target-(s*(A-16*a)+8*f*(B-16*b)) if not defect
                   else s*T+z-target),16)
        if D>=s*(s+8*f):
            break
    require(s*(s+8*f)<=D<=s*(19*(N-1)//8-s))
    i = D*pow(8*f,-1,s)%s
    j = exact(D-i*(s+8*f),s)
    if j>=N:
        h = (j-N)//(s+8*f)+1
        i += h*s
        j -= h*(s+8*f)
    require(0<=i<=11*(N-1)//8 and 0<=j<N)
    a1,b1 = starting(L,i,j)
    require((a1,b1)==(A+16*(i+j),B+16*i))
    k = (a1-16*a)*s+8*f*(b1-16*b)
    order = order_factor(L)*(s if f==1 else f*params[0])
    require(order%2==1 and 0<k<order and (order-k if defect else k)==target)
    return s,f,params,i,j,word


def literal_cutoff(binary):
    target = 9**20
    s,f,params,i,j,word = witness(target)
    L = len(word)
    table = coefficients(L,i,j)
    n = 2*(L+7)
    variables = L+4
    data = [n,0,variables]
    for k in range(variables):
        vec = [int(q==k) for q in range(variables)]
        mat = matrix(vec[3:],vec[:3],table,word)
        data.extend(x for row in mat for x in row)
    raw = subprocess.check_output([binary],text=True,input=" ".join(map(str,data)))
    bins = [list(map(int,r.split())) for r in raw.splitlines()]
    require(len(bins)==2 and all(len(r)==n+1 for r in bins))
    require(sum(map(sum,bins))==3**variables)
    require(not any(n for r in bins for n in r[1::2]))
    v = [sum(k*3**r for r,k in enumerate(row)) for row in bins]
    require((s+8*f)*v[0]+s*v[1]==target)
    print("PASS",3**variables,"literal alternating ranks for 9^20")


def run():
    check_pencil()
    small_norm_gaps()
    coefficients_sieve()
    print("PASS",sum(literal(*x) for x in (("94",80,9),("832",286,696),
          ("5293",4000,6200))),"literal alternating matrix evaluations")
    examples = 0
    for defect,regions in ((False,class_regions()),(True,defect_regions())):
        for i,(left,right,*_) in enumerate(regions):
            for r in ([0] if defect else range(1,16,2)):
                for t in (int(left)+17,int((left+right)/2),int(right)):
                    witness(t-(t-r)%16,defect,i)
                    examples += 1
        print("PASS",len(regions),"intervals for", "deficiencies" if defect else "class counts")
    print("PASS",examples,"generated witnesses")
    for t,flag in ((9**20,False),(9**120+15,True)):
        print("PASS target",t,witness(t,flag))
    if len(sys.argv)>1:
        literal_cutoff(sys.argv[1])


if __name__=="__main__":
    run()
