#!/usr/bin/env python3
"""Alternate interval check. Rebuild all high boxes without the update (3)."""
from functools import cache
from itertools import product
from pathlib import Path
import subprocess
import sys

import field
import field_cover
from verify import exact,require

# Deliberately overlapping verification windows. Each high window is
# checked separately in all eight residues, using aligned complete blocks.
WINDOWS = {
    6:(175*10**11,169*10**12),
    7:(168*10**12,160*10**13),
    8:(158*10**13,148*10**14),
    9:(147*10**14,45*10**15),
}


@cache
def tail(h,a,n):
    return sum((h+a*t[0]+sum(t[1:]))%3==0 for t in product((1,-1),repeat=n))


def supports(n):
    fields = [0]*4
    for x in product(range(3),repeat=n):
        d = {i>=5 for i in range(1,n) if x[i-1] and not x[i]}
        kind = (1 if True in d else 0)+(2 if False in d else 0)
        if kind:
            fields[kind] += 9**x.count(0)
    return fields


def amounts(n):
    """Baseline weights by direct enumeration of nonzero supports."""
    single = 9**(n+4)
    other = 9**n
    for x in product((0,1),repeat=n):
        if not any(x):
            continue
        z = x.count(0)
        w = 2**(n-z)
        if x==tuple(sorted(x)):
            single += w*9**(z+3)
            other += w*9**z
        else:
            single += w*9**(z+2)
            other += w*9**(z-1)
    return single+26*other,single+8*other


def generate(n):
    basis = [field.digits(t) for t in (1036,1066,1083)]
    vectors = basis+[field.neg(x) for x in basis]
    span = {tuple(field.dot(t,col) for col in zip(*basis)) for t in product(range(3),repeat=3)}
    directions = {d for d in product(range(3),repeat=7)
                  if d not in span and d<field.neg(d)}
    require(len(directions)==1080)
    weights = supports(n)
    shifts = set()
    sign = (-1)**(n-5)
    lower = [198000,320000] if sign==1 else [207000,370000]
    # The sign multiplying the old variable count is (-1)^(n-5).
    # All higher coefficients c-d evaluate to a nonzero scalar on every ray.
    fixed = sum(9**j*exact(2**(n-j)-sign*2**(5-j),3) for j in range(5))
    a = sign*lower[0]+(9**n-sign*9**5)*3+4*fixed
    b = sign*lower[1]+(9**n-sign*9**5)*5+9*fixed
    rays = tuple(map(field.radical,field.RAYS))
    for d in directions:
        mask = [not field.dot(d,g) for g in rays]
        mix = 0 if d==field.V else exact(72*weights[3],16)
        x = a-mix+sum(mask[:4])*exact(weights[1],9)
        y = b+sum(mask[4:])*exact(weights[1],9)
        layer = {(x,y)}
        for j in range(5,n):
            vals = []
            for v in vectors:
                c = field.add(d,v)
                line = [tail(int(not zero),field.dot(c,g),n-j)
                        for zero,g in zip(field.FIXED,rays)]
                vals.append((sum(line[:4])*9**j,sum(line[4:])*9**j))
            layer = {(u+p,v+q) for u,v in layer for p,q in vals}
        shifts.update(layer)
    return shifts


def high(binary,n):
    A,B = amounts(n)
    require((A,B)==field.parameters(n)[:2])
    s = generate(n)
    original = field_cover.corners(n)
    require(len(original)==len(s) and all(t in s for t in original))
    del original
    print("PASS independent upper tails and all",len(s),"corners for",n,flush=True)
    lo,hi = WINDOWS[n]
    text = f"{n} {lo} {hi} {A} {B} {len(s)}\n"+"".join(f"{i} {j}\n" for i,j in sorted(s))
    del s
    subprocess.run([binary],input=text,text=True,check=True)


def small(binary):
    rows = []
    for n,z,i0,i1,j0,j1 in field.RECTANGLES[:4]:
        A,B = amounts(n)
        rows.append((A,B,i0,i1,j0,j1))
    data = "0\n"+"".join(" ".join(map(str,row))+"\n" for row in rows)
    subprocess.run([binary],input=data,text=True,check=True)


def run():
    require(len(sys.argv)>=2,"supply check_cover executable")
    binary = str(Path(sys.argv[1]).resolve())
    levels = list(map(int,sys.argv[2:])) or [0,*WINDOWS]
    for n in levels:
        if n==0:
            small(binary)
        else:
            high(binary,n)
    if levels==[0,*WINDOWS]:
        reached = 18*10**12
        for a,b in WINDOWS.values():
            require(a<=reached<b)
            reached = b
        require(reached>=45*10**15)
        print("PASS secondary FIELD interval cover from 10^11 through 45*10^15")


if __name__=="__main__":
    run()
