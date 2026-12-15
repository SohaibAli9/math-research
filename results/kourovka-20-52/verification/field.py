#!/usr/bin/env python3
"""The seven-coordinate pencil in FIELD.md. Python checks and data for rectangles.cpp."""
from functools import cache
from itertools import product
from pathlib import Path
import subprocess
import sys

from chain import RAYS, alpha
from check_matrices import rank
from verify import exact, require

# The first four rays have u=0. All coordinates, including field elements,
# are written with the constant coefficient or first coordinate first.
V = (0,)*6+(1,)
BASIS = (1036,1066,1083)
FIXED = (1,1,1,0,1,1,1,1,1,0,0,0,0)  # 1 means zero offset
RECTANGLES = (
    (4,1,7540,9690,21500,58300),
    (4,2,13340,17000,21500,58300),
    (4,3,19810,24290,21500,58300),
    (5,3,198000,207000,175000,515000),
    (5,3,198000,207000,320000,370000),
)


def digits(k,n=7):
    return tuple((k//3**j)%3 for j in range(n))


def code(x):
    return sum(a*3**j for j,a in enumerate(x))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b,strict=True))%3


def add(a,b):
    return tuple((x+y)%3 for x,y in zip(a,b,strict=True))


def neg(a):
    return tuple(-x%3 for x in a)


def mul(a,b):
    """F_27 = F_3[t]/(t^3-t-1)."""
    x,y,z = a
    u,v,w = b
    return ((x*u+y*w+z*v)%3,(x*v+y*u+y*w+z*v+z*w)%3,
            (x*w+y*v+z*u+z*w)%3)


def power(a,j):
    b = (1,0,0)
    for _ in range(j):
        b = mul(a,b)
    return b


def radical(y):
    return power(y,2)+power(y,8)+(1,)


@cache
def pencil(y):
    """Matrix of the alternating form on F_27, F_27 and F_3."""
    f,g = power(y,3),power(y,9)

    def form(a,b):
        x,z,c = a[:3],a[3:6],a[6]
        w,t,h = b[:3],b[3:6],b[6]
        return (mul(y,add(mul(x,t),neg(mul(z,w))))[0]
                +c*(mul(g,w)[0]-mul(f,t)[0])
                -h*(mul(g,x)[0]-mul(f,z)[0]))%3

    basis = [digits(3**i) for i in range(7)]
    return [[form(a,b) for b in basis] for a in basis]


def eliminate(A):
    """Reduced matrix and pivot indices over F_3."""
    rows = [list(r) for r in A]
    pivots = []
    for j in range(len(rows[0])):
        i = len(pivots)
        h = next((k for k in range(i,len(rows)) if rows[k][j]),None)
        if h is None:
            continue
        rows[i],rows[h] = rows[h],rows[i]
        rows[i] = [(x*rows[i][j])%3 for x in rows[i]]
        for k,r in enumerate(rows):
            if k!=i and r[j]:
                rows[k] = [(a-r[j]*b)%3 for a,b in zip(r,rows[i])]
        pivots.append(j)
    return rows,pivots


def offset_rows():
    return [[a*b%3 for a in radical(y) for b in y] for y in RAYS]


def check_pencil():
    require(len(RAYS)==13 and all((v[0]==0)==(i<4) for i,v in enumerate(RAYS)))
    zero = (0,0,0)
    axes = [pencil(digits(3**i,3)) for i in range(3)]
    for y in product(range(3),repeat=3):
        M = pencil(y)
        require(all(M[i][j]==sum(y[k]*axes[k][i][j] for k in range(3))%3
                    and (M[i][j]+M[j][i])%3==0 for i,j in product(range(7),repeat=2)))
        require(rank(M)==(0 if y==zero else 6))
        require(all(dot(r,radical(y))==0 for r in M))
    rows = offset_rows()
    relation = (1,1,1,2,1,2,2,1,1,1,2,1,1)
    require(len(eliminate(rows)[1])==12 and all(dot(relation,r)==0 for r in zip(*rows)))
    print("PASS 27 alternating matrices, 13 radicals and the rank-12 offset map")


@cache
def table():
    """Return the thirteen ternary evaluations of each vector."""
    rays = tuple(map(radical,RAYS))
    return tuple(tuple(dot(digits(k),g) for g in rays) for k in range(3**7))


@cache
def quotient():
    """Coordinates modulo the three specified vectors in F_3^7."""
    basis = list(map(digits,BASIS))
    require(len(eliminate(basis)[1])==3)
    for j in range(7):
        v = digits(3**j)
        if len(eliminate(basis+[v])[1])>len(basis):
            basis.append(v)
    require(len(basis)==7)
    values = {}
    for w in product(range(3),repeat=7):
        v = tuple(dot(w,c) for c in zip(*basis))
        values[v] = code(w[3:])
    require(len(values)==3**7 and values[V]!=0)
    for k in BASIS:
        require(all(table()[k]))
    return tuple(values[digits(i)] for i in range(3**7))


def parameters(n):
    N = 9**n
    H = sum(9**(j-1)*2**(n-j+1) for j in range(1,n+1))
    R = 11**n-N-H
    Q = N+H+exact(R,9)
    A = 9**(n+4)+729*H+81*R+26*Q
    B = A-18*Q
    return A,B,H


def contribution(values,zero_offset):
    """One projective ray's contribution to its integer, for d_i = V."""
    n = len(values)
    result = int(zero_offset)*9**n
    state = 2 if zero_offset else -1
    for j in reversed(range(n)):
        result += 9**j*exact(2**(n-j)+state*alpha(values[j]),3)
        state *= alpha(values[j]-1)
    return result


def matrix(x,y,lam,c,d):
    """Entries of the actual alternating matrix."""
    n = len(x)
    require(n==len(c)==len(d) and len(lam)==7)
    z = 2*n
    a = [[0]*(z+8) for _ in range(z+8)]

    def edge(i,j,t):
        a[i][j],a[j][i] = t%3,(-t)%3

    for j,xi in enumerate(x):
        b = x[j-1] if j else 0
        edge(j,n+j,xi)
        edge(z,n+j,b)
        for e in range(7):
            edge(j,z+1+e,b*d[j][e])
    E = pencil(tuple(y))
    for e in range(7):
        edge(z,z+1+e,dot(lam[e],y)+sum(v*r[e] for v,r in zip(x,c)))
        for j in range(e+1,7):
            edge(z+1+e,z+1+j,E[e][j])
    return a


def literal(c,lam):
    """Recount all forms of a small example by Gaussian elimination."""
    n = len(c)
    require(all(v[6]==1 for v in c))
    A,B,_ = parameters(n)
    for k,y in enumerate(RAYS):
        g = radical(y)
        h = dot(g,[dot(l,y) for l in lam])
        w = contribution([dot(g,v) for v in c],h==0)
        A += 16*w
        if k<4:
            B += 16*w
    a = b = 0
    for y in product(range(3),repeat=3):
        for x in product(range(3),repeat=n):
            w = 9**(n+4-exact(rank(matrix(x,y,lam,c,[V]*n)),2))
            a += w
            if y[0]==0:
                b += w
    require((a,b)==(A,B))
    return 3**(n+3)


def data(index):
    n,b,lo,hi,jlo,jhi = RECTANGLES[index]
    yield (index,n,b,lo,hi,jlo,jhi,quotient()[code(V)])
    for k,(q,values) in enumerate(zip(quotient(),table())):
        yield (k,q,*values)
    for a in range(81):
        yield tuple(code(add(digits(a,4),digits(b,4))) for b in range(81))
    yield tuple(code(neg(digits(a,4))) for a in range(81))
    yield tuple(contribution(digits(k,n),False) for k in range(3**n))


def verify_rectangle(binary,index,limits=()):
    require(0<=index<len(RECTANGLES))
    raw = "".join(" ".join(map(str,row))+"\n" for row in data(index))
    subprocess.run([binary,*map(str,limits)],input=raw,text=True,check=True)


def run():
    check_pencil()
    c = [digits(k) for k in (853,1112,925,1423)]
    lam = [digits(t,3) for t in (21,16,3,10,8,7,24)]
    print("PASS",sum(literal(c[:n],lam) for n in (2,3,4)),"literal matrix ranks")
    print("PASS quotient sizes",len(quotient()),quotient().count(0))
    if len(sys.argv)>1:
        indices = [int(sys.argv[2])] if len(sys.argv)>2 else range(len(RECTANGLES))
        for index in indices:
            verify_rectangle(str(Path(sys.argv[1]).resolve()),index,sys.argv[3:])


if __name__=="__main__":
    run()
