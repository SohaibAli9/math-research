#!/usr/bin/env python3
"""Separate checks of the pencil, quotient matching and rectangle witnesses."""
from itertools import product
from pathlib import Path
import subprocess
import sys

from class_witness import recover,solve_offsets
import field
import field_cover as cover
from check_matrices import rank
from verify import require,exact


def matched_orbits(q,f):
    """Literal conjugation orbits in a matched Heisenberg and scalar group."""
    t = 3*f
    a = next(z for z in range(2,q) if pow(z,t,q)==1 and
             all(pow(z,i,q)!=1 for i in range(1,t)))
    power = [pow(a,i,q) for i in range(t)]

    def mul(g,h):
        x,i,b,c = g
        y,j,d,e = h
        return (x+power[i]*y)%q,(i+j)%t,(b+d)%3,(c+e+i*d)%3

    def inv(g):
        x,i,b,c = g
        return (-power[-i]*x)%q,(-i)%t,(-b)%3,(i*b-c)%3

    gens = [(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    pairs = [(g,inv(g)) for g in gens]
    order = q*t*9
    seen = set()
    k = 0
    for g in product(range(q),range(t),range(3),range(3)):
        require(mul(g,inv(g))==(0,0,0,0))
        if g in seen:
            continue
        k += 1
        pending = [g]
        seen.add(g)
        while pending:
            x = pending.pop()
            for h,z in pairs:
                y = mul(mul(h,x),z)
                if y not in seen:
                    seen.add(y)
                    pending.append(y)
    require(len(seen)==order and k==3*(f+exact(q-1,f))+8*f)
    return order,k


def column_checks():
    # Count tail solutions from actual sequences of signs. No use of alpha.
    total = 0
    for n in (4,5):
        for row in product(range(3),repeat=n):
            for h in range(3):
                w = 9**n if h==0 else 0
                for j in range(n):
                    for vals in product((1,-1),repeat=n-j):
                        s = h+vals[0]*row[j]+sum(x*(c-1) for x,c in zip(vals[1:],row[j+1:]))
                        if s%3==0:
                            w += 9**j
                require(w==field.contribution(row,h==0))
                total += 1
    print("PASS",total,"one-ray values by enumerating signs")
    count = 0
    for mask in product((0,1),repeat=13):
        if sum(mask)==12:
            continue
        lam = solve_offsets(mask)
        for y,z in zip(field.RAYS,mask):
            require((field.dot(field.radical(y),[field.dot(r,y) for r in lam])==0)==bool(z))
        count += 1
    print("PASS",count,"offset supports by solving the linear system")


def descent_checks():
    # First compute weights independently, directly on ternary vectors.
    weights = {}
    for n in range(6,10):
        low = high = 0
        for x in product(range(3),repeat=n):
            at = [k for k in range(1,n) if x[k-1] and x[k]==0]
            if at and at[-1]>=5:
                if at[0]<5:
                    low += 9**x.count(0)
                else:
                    high += 9**x.count(0)
        weights[n] = low,high
        require(cover.changes(n)==(exact(72*low,16),exact(high,9)))

    def reduced(y,rows):
        block = [row+[(-d[e])%3 for d in rows] for e,row in enumerate(field.pencil(y))]
        block.extend(list(d)+[0]*len(rows) for d in rows)
        return exact(rank(block),2)

    # Count the radical by solving its six equations, comparing to all
    # 2187 possible row projections rather than relying on field arithmetic.
    for j,y in enumerate(field.RAYS):
        rows,pivots = field.eliminate(field.pencil(y))
        require(pivots==list(range(6)))
        g = tuple((-rows[i][6])%3 for i in range(6))+(1,)
        require(g==field.radical(y))
        for t,values in enumerate(field.table()):
            require(field.dot(g,field.digits(t))==values[j])
    count = 0
    for k in cover.directions():
        d = field.digits(k)
        for y in ((0,0,0),*field.RAYS):
            single = reduced(y,[d])
            mixed = reduced(y,[d,field.V])
            if any(y):
                require(mixed==4 and single==3+int(field.dot(d,field.radical(y))!=0))
            else:
                require(single==1 and mixed==1+int(d!=field.V))
            count += 2
    require(count==30240)
    print("PASS all",count,"bordered ranks at 1080 directions and all ternary support sums")


def from_matrices(recount,c,d,lam):
    dim = 2*len(c)+8
    variables = len(c)+3
    data = [dim,0,variables]
    for k in range(variables):
        vec = [int(i==k) for i in range(variables)]
        mat = field.matrix(vec[3:],vec[:3],lam,c,d)
        data.extend(x for row in mat for x in row)
    raw = subprocess.check_output([recount],input=" ".join(map(str,data)),text=True)
    bins = [list(map(int,r.split())) for r in raw.splitlines()]
    require(len(bins)==2 and all(len(row)==dim+1 for row in bins))
    require(sum(map(sum,bins))==3**variables)
    require(not any(x for row in bins for x in row[1::2]))
    b,r = [sum(x*3**i for i,x in enumerate(row)) for row in bins]
    return b+r,b


def examples(binary,recount):
    tested = ranks = 0
    for index,(n,z,lo,hi,left,right) in enumerate(field.RECTANGLES):
        for I,J in ((lo,left),(hi,right),(lo,right),(hi,left),((lo+hi)//2,(left+right)//2)):
            c,lam = recover(binary,index,I,J)
            d = [field.V]*n
            A,B,_ = field.parameters(n)
            require(from_matrices(recount,c,d,lam)==(A+16*(I+J),B+16*I))
            tested += 1
            ranks += 3**(n+3)

    # Append nontrivial upper rows with and without zero evaluations on
    # projective rays. Count the resulting matrices without any rank formula.
    codes = tuple(cover.directions())
    for n in range(6,10):
        for k in (field.code(field.V),codes[0],codes[271],codes[-1]):
            I,J = 202500,345000
            c,lam = recover(binary,4,I,J)
            d = [field.V]*5
            changes = sorted(cover.choices(k).items())
            for j in range(6,n+1):
                (p,q),(v,sign) = changes[(j+k)%len(changes)]
                t = field.digits(k)
                u = field.digits(v)
                c.append(field.add(t,u if sign==1 else field.neg(u)))
                d.append(t)
                h = field.parameters(j-1)[2]
                I,J = 9**(j-1)*(31+p)+4*h-I,9**(j-1)*(54+q)+9*h-J
            x,y = cover.correction(n,k)
            I += x
            J += y
            A,B,_ = field.parameters(n)
            require(from_matrices(recount,c,d,lam)==(A+16*(I+J),B+16*I),(n,k))
            ranks += 3**(n+3)
            tested += 1
    print("PASS",tested,"recovered and extended rectangles with",ranks,"literal matrix ranks")


def run():
    print("PASS matched groups by conjugation",
          [matched_orbits(q,f) for q,f in ((7,1),(31,5),(151,25))])
    column_checks()
    descent_checks()
    if len(sys.argv)>1:
        require(len(sys.argv)==3,"supply rectangles and recount")
        examples(*(str(Path(path).resolve()) for path in sys.argv[1:]))


if __name__=="__main__":
    run()
