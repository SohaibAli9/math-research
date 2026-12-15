#!/usr/bin/env python3
"""Generate group parameters for any odd target >3. See README.md and FIELD.md."""
import argparse
from dataclasses import asdict
from functools import cache
import json
from math import gcd,isqrt
from pathlib import Path
import subprocess
import sys

import field
import supersolvable
import field_cover as cover
from chain import coefficients
from construct import construct
from skew_counts import matrix as skew_matrix, order_factor, witness as skew_witness
from sweep import witness as sweep_witness
from verify import exact,require

# The low-range lookup uses trial division only. Avoid trial division on the
# large algebraic constructions, which need no factorizations.
@cache
def prime(x):
    return x==2 or x>2 and x%2==1 and all(x%k for k in range(3,isqrt(x)+1,2))



def exact_powers(n):
    p = 2
    while p*p<=n:
        if n%p==0:
            power = 1
            while n%p==0:
                n //= p
                power *= p
            yield p,power
        p += 1
    if n>1:
        yield n,n


def free_scalar(a,r,uv=None):
    """Produce a unit with every nonidentity power fixed-point-free on C_a."""
    factors = tuple(p for p,_ in exact_powers(r))
    require(a>1 and r>1 and factors)

    def mod_prime(p):
        require((p-1)%r==0)
        for x in range(2,p):
            y = pow(x,(p-1)//r,p)
            if all(pow(y,r//q,p)!=1 for q in factors):
                return y
        raise ArithmeticError(p)

    if uv is not None and gcd(*uv)==1:
        u,v = uv
        require(r==3 and u*u+3*v*v==a)
        y = (u*pow(v,-1,a)-1)*pow(2,-1,a)%a
    else:
        # A nonprimitive numerator only occurs at a bounded scalar size.
        require(a<10**15)
        y = 0
        for p,m in exact_powers(a):
            z = pow(mod_prime(p),m//p,m)
            y += z*(a//m)*pow(a//m,-1,m)
        y %= a
    require(pow(y,r,a)==1 and all(gcd(pow(y,r//q,a)-1,a)==1 for q in factors))
    return y

def small(t,cyclic=False):
    if cyclic:
        m = t
        while m%3==0:
            m //= 3
        if m==1:
            return small(t)
        p = 0
        h = 5
        while h*h<=m:
            while m%h==0:
                p = h
                m //= h
            h += 2
        p = max(p,m)
        require(p>3 and prime(p))
        g = small(p)
        g["m"] = t//p
        g["order"] *= g["m"]
        return g
    if t%9==0:
        q,d,m = 19,3,t//9
    else:
        p = t//3 if t%3==0 else t
        p = next((h for h in range(5,isqrt(p)+1,2) if p%h==0),p)
        m = exact(t,p)
        d = next(k for k in range(3,min(8192,p),2) if prime(k) and prime(1+k*(p-k)))
        q = 1+d*(p-d)
    require(q>1 and prime(q) and m*(d+exact(q-1,d))==t)
    return dict(construction="(C_q semidirect C_d) times C_m",q=q,d=d,m=m,order=q*d*m)


@cache
def rect_input(index):
    return "".join(" ".join(map(str,row))+"\n" for row in field.data(index))


def solve_offsets(mask):
    support = [i for i,x in enumerate(mask) if not x]
    require(len(support)!=1)
    target = [0]*13
    relation = (1,1,1,2,1,2,2,1,1,1,2,1,1)
    if len(support)%2:
        for i in support[:3]:
            target[i] = relation[i]
        support = support[3:]
    for j,i in enumerate(support):
        target[i] = relation[i]*(-1)**j%3
    rows,pivots = field.eliminate([row+[h] for row,h in zip(field.offset_rows(),target)])
    require(len(pivots)==12 and pivots[-1]<21)
    a = [0]*21
    for row,pivot in zip(rows,pivots):
        a[pivot] = row[-1]
    require([field.dot(row,a) for row in field.offset_rows()]==target)
    return tuple(tuple(a[3*i:3*i+3]) for i in range(7))


def recover(binary,index,I,J):
    raw = subprocess.check_output([binary,"--find",str(I),str(J)],input=rect_input(index),text=True)
    label,*codes,mask = raw.split()
    n,b,lo,hi,jlo,jhi = field.RECTANGLES[index]
    require(label=="WITNESS" and len(codes)==n and len(mask)==13)
    c = [field.digits(int(k)) for k in codes]
    flags = tuple(map(int,mask))
    require(sum(flags[:4])==b and lo<=I<=hi and jlo<=J<=jhi)
    if index==4:
        require(flags==field.FIXED)
    values = []
    for y,h in zip(field.RAYS,flags):
        v = field.radical(y)
        values.append(field.contribution([field.dot(v,x) for x in c],h))
    require((sum(values[:4]),sum(values[4:]))==(I,J))
    return c,solve_offsets(flags)


def projected(n,k):
    """Lower corners before the support correction, with full preimages."""
    _,_,i0,i1,j0,j1 = field.RECTANGLES[4]
    layer = {(i0,j0):()}
    for t in range(6,n+1):
        a,b = 9**(t-1),field.parameters(t-1)[2]
        moves = []
        for (p,q),(v,sign) in cover.choices(k).items():
            moves.append((a*(31+p)+4*b,a*(54+q)+9*b,v,sign))
        layer = {(x-i-(i1-i0),y-j-(j1-j0)):path+((x,y,v,sign),)
                 for x,y,v,sign in moves for (i,j),path in layer.items()}
    return layer


def all_boxes(n):
    if n<=5:
        for index,(length,_,i,I,j,J) in enumerate(field.RECTANGLES[:4]):
            if n==length:
                yield i,j,I-i,J-j,index,field.code(field.V),()
    else:
        # Nonconstant directions generally provide the additional shifts.
        for k in cover.directions():
            dx,dy = cover.correction(n,k)
            for (i,j),path in projected(n,k).items():
                yield i+dx,j+dy,9000,50000,4,k,path


def ceil_ratio(x,y):
    return -((-x)//y)


def find_pair(t,n,A,B):
    C = exact(A-B,2)
    lo,hi = cover.STAGES[n][0][0],cover.STAGES[n][-1][1]
    if t<lo*A//2 or t>2*hi*A:
        return
    residue = next(a for a in range(3,48,6) if (a*A-t)%16==0)
    for i,j,w,z,index,k,path in all_boxes(n):
        low = max(lo,ceil_ratio(t,A+16*(i+j+w+z)))
        high = min(hi,9*t//(9*A+16*(9*i+j-C)))
        for r in range(low+(residue-low)%48,high+1,48):
            if r>z+1:
                continue
            D = exact(t-r*A,16)
            f0 = max(1,ceil_ratio(r-w-1,8),ceil_ratio(r*(i+j)-D,C+8*j))
            f1 = min((r-1)//9,(r*(i+j+w+z)-D)//(C+8*(j+z)))
            for f in range(f0+(f0%2==0),f1+1,2):
                if gcd(f,r)!=1:
                    continue
                q = 1+f*(r-9*f)
                if not prime(q):
                    continue
                s = r-8*f
                need = D+f*C-r*i-s*j
                x = need*pow(r,-1,s)%s
                y = exact(need-r*x,s)
                if y>z:
                    h = ceil_ratio(y-z,r)
                    x += h*s
                    y -= h*r
                if not (0<=x<=w and 0<=y<=z):
                    continue
                I,J = i+x,j+y
                require(r*A+16*(r*I+s*J-f*C)==t)
                return I,J,q,f,index,k,path


def middle(t,binary):
    for n in range(4,10):
        A,B,_ = field.parameters(n)
        answer = find_pair(t,n,A,B)
        if answer is None:
            continue
        I,J,q,f,index,k,path = answer
        ci,cj = I,J
        if n>5:
            dx,dy = cover.correction(n,k)
            ci -= dx
            cj -= dy
            for x,y,v,sign in reversed(path):
                ci,cj = x-ci,y-cj
        c,lam = recover(binary,index,ci,cj)
        d = [field.V]*len(c)
        for x,y,v,sign in path:
            direction = field.digits(k)
            beta = field.digits(v)
            d.append(direction)
            c.append(field.add(direction,beta if sign==1 else field.neg(beta)))
        s = f+exact(q-1,f)
        require(n==len(c)==len(d) and s*(A+16*(I+J))+8*f*(B+16*I)==t)
        return dict(construction="FIELD",q=q,f=f,I=I,J=J,
                    c=list(map(field.code,c)),d=list(map(field.code,d)),
                    offsets=list(map(field.code,lam)),order=9**(n+5)*3**(n+3)*q*f)
    raise ArithmeticError(t)


def skew(t,cyclic=False):
    if t<9**20:
        word,i,j,q,f = sweep_witness(t)
        aux = (q,)
    else:
        _,f,aux,i,j,word = (supersolvable.short(t) if cyclic else skew_witness(t))
    kernel = f*aux[0] if len(aux)==1 else aux[0]**2+3*aux[1]**2
    return dict(construction="SKEW",aux=aux,f=f,word=word,i=i,j=j,
                order=order_factor(len(word))*kernel)


def group(t,rectangles=None,cyclic=False):
    require(t>3 and t%2==1,t)
    if t<=cover.LEFT:
        g = small(t,cyclic)
    elif t<cover.RIGHT:
        require(rectangles is not None,"use --rectangles with the compiled rectangles.cpp")
        g = middle(t,rectangles)
    elif t<9**(supersolvable.START if cyclic else 144):
        g = skew(t,cyclic)
    else:
        w = supersolvable.large(t) if cyclic else construct(t)
        g = dict(construction="LARGE",order=w.order(),**asdict(w))
    require(g["order"]>t and (g["order"]-t)%16==0)
    if cyclic:
        if "q" in g:
            a = g["q"]
        elif "aux" in g:
            p = g["aux"]
            a = p[0] if len(p)==1 else p[0]**2+3*p[1]**2
        else:
            a = g["U"]**2+3*g["V"]**2
        h = exact(g["order"],a)
        require(a>1 and h>1 and gcd(a,h)==1)
        r = g["d"] if "m" in g else 3*g.get("f",1)
        uv = None
        if "U" in g:
            uv = g["U"],g["V"]
        elif len(g.get("aux",()))==2:
            uv = g["aux"]
        scalar = free_scalar(a,r,uv)
        g.update(cyclic_kernel=a,nilpotent_complement=h,scalar=scalar,scalar_order=r)
    return dict(classes=t,**g)

def recount(g,binary):
    """Check a concrete witness by visiting every vector of form parameters."""
    if g["construction"]=="FIELD":
        c = [field.digits(k) for k in g["c"]]
        d = [field.digits(k) for k in g["d"]]
        lam = [field.digits(k,3) for k in g["offsets"]]
        variables,n = len(c)+3,2*len(c)+8
        get = lambda v:field.matrix(v[3:],v[:3],lam,c,d)
        aux = (g["q"],)
    elif g["construction"]=="SKEW":
        word = g["word"]
        variables,n = len(word)+4,2*(len(word)+7)
        c0 = coefficients(len(word),g["i"],g["j"])
        get = lambda v:skew_matrix(v[3:],v[:3],c0,word)
        aux = g["aux"]
    else:
        raise ValueError("matrix recount is for FIELD or SKEW")
    require(variables<=16 and n<=64,"explicit matrix exceeds recount.cpp limits")
    f = g["f"]
    if len(aux)==1:
        q = aux[0]
        if "cyclic_kernel" in g and f==1:
            require(supersolvable.split(q))
        else:
            require(prime(q))
        require((q-1)%(3*f)==0)
        s = f+exact(q-1,f)
    else:
        s = aux[0]**2+3*aux[1]**2
        require(f==1 and s>1 and gcd(s,6)==1)
        if "cyclic_kernel" in g:
            require(supersolvable.split(gcd(*aux)))
    data = [n,0,variables]
    for k in range(variables):
        mat = get([int(i==k) for i in range(variables)])
        require(len(mat)==n and all(len(row)==n for row in mat))
        data.extend(x for row in mat for x in row)
    raw = subprocess.check_output([binary],text=True,input=" ".join(map(str,data)))
    bins = [list(map(int,r.split())) for r in raw.splitlines()]
    require(len(bins)==2 and all(len(row)==n+1 for row in bins))
    require(sum(map(sum,bins))==3**variables)
    require(not any(x for row in bins for x in row[1::2]))
    a,b = [sum(t*3**j for j,t in enumerate(row)) for row in bins]
    require(s*(a+b)+8*f*a==g["classes"],g)
    return 3**variables


def run():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target",type=int,nargs="+")
    parser.add_argument("--rectangles",type=Path)
    parser.add_argument("--recount",type=Path)
    parser.add_argument("--supersolvable",action="store_true",
                        help="Use a cyclic normal Hall subgroup with a class-at-most-two complement.")
    args = parser.parse_args()
    for t in args.target:
        g = group(t,args.rectangles.resolve() if args.rectangles else None,args.supersolvable)
        if args.recount:
            g["ranks_recounted"] = recount(g,args.recount.resolve())
        print(json.dumps(g,sort_keys=True),flush=True)


if __name__=="__main__":
    if hasattr(sys,"set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    run()
