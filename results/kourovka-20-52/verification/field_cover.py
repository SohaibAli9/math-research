#!/usr/bin/env python3
"""Generate and check the projected intervals in FIELD.md using field_cover.cpp."""
from pathlib import Path
import subprocess
import sys

from field import (BASIS, FIXED, RECTANGLES, V, code, digits, parameters,
                   quotient, table)
from verify import exact, require

# Closed ranges for r. The third entry keeps approximately 1/d of the
# boxes, rounded up. Every retained box has the same proof.
STAGES = {
    4: ((1300,35500,1),),
    5: ((1300,49000,1),),
    6: ((3000,48500,1),),
    7: ((3200,48500,1),),
    8: ((3400,49500,4),),
    9: ((4550,6900,2),(6901,16500,8)),
}
LEFT = 10**11
RIGHT = 45*10**15
ODD = tuple(range(1,16,2))


def choices(direction):
    """Digit changes for one common upper direction, with a preimage."""
    a = table()[direction]
    result = {}
    for k in BASIS:
        for sign in (1,2):
            v = tuple((x+sign*y)%3 for x,y in zip(a,table()[k]))
            w = [(2 if zero else -1)*int(c==0) for zero,c in zip(FIXED,v)]
            result[(sum(w[:4]),sum(w[4:]))] = (k,sign)
    return result


def changes(n):
    """Two support weights, one for mixed descents and one for upper only."""
    low = high = 0
    for supp in range(1<<n):
        descent = supp & ~(supp>>1) & ((1<<(n-1))-1)
        if descent>>4:
            z = n-supp.bit_count()
            weight = 9**z*2**(n-z)
            if descent&15:
                low += weight
            else:
                high += weight
    return exact(72*low,16),exact(high,9)


def directions():
    for k,q in enumerate(quotient()):
        if q and next(x for x in digits(k) if x)==1:
            yield k


def correction(n,k):
    mixed,upper = changes(n)
    v = table()[k]
    return (upper*v[:4].count(0)-(mixed if k!=code(V) else 0),
            upper*v[4:].count(0))


def offsets(n,k):
    """Return all lower left corners at direction k, before descent shifts."""
    _,_,i0,i1,j0,j1 = RECTANGLES[4]
    digits = choices(k)
    layer = {(i0,j0)}
    for t in range(6,n+1):
        a,b = 9**(t-1),parameters(t-1)[2]
        layer = {(a*(31+p)+4*b-i-(i1-i0),a*(54+q)+9*b-j-(j1-j0))
                 for i,j in layer for p,q in digits}
    return layer


def corners(n):
    """Distinct lower corners. Keep one valid direction for reconstruction."""
    out = {}
    require(n in range(6,10))
    mixed,upper = changes(n)
    for k in directions():
        v = table()[k]
        x = upper*v[:4].count(0)-(mixed if k!=code(V) else 0)
        y = upper*v[4:].count(0)
        for i,j in offsets(n,k):
            out[(i+x,j+y)] = k
    return out


def boxes(n):
    if n<6:
        return [(l,b,h-l,c-b) for t,g,l,h,b,c in RECTANGLES[:4] if t==n]
    _,_,l,h,b,c = RECTANGLES[4]
    return [(i,j,h-l,c-b) for i,j in sorted(corners(n))]


def raw_input(n):
    A,B,_ = parameters(n)
    values = boxes(n)
    rows = [(n,A,exact(A-B,2),len(values),len(STAGES[n])),*values,*STAGES[n]]
    return "".join(" ".join(map(str,row))+"\n" for row in rows)


def parse(text,n):
    ranges = {r:[] for r in ODD}
    statistics = []
    for line in text.splitlines():
        label,*rest = line.split()
        if label=="checked":
            level,l,h,size,count = map(int,rest)
            require(level==n and size>0 and count>=size)
            statistics.append((l,h))
        else:
            require(label=="range")
            r,a,b = map(int,rest)
            require(0<a<=b and r==a%16==b%16)
            require(not ranges[r] or ranges[r][-1][1]+16<a)
            ranges[r].append((a,b))
    require(statistics==[(l,h) for l,h,d in STAGES[n]])
    require(all(ranges[r] for r in ODD))
    return ranges


def verify(ranges):
    for r in ODD:
        start = LEFT+(r-LEFT)%16
        end = RIGHT-(RIGHT-r)%16
        cursor = start
        for a,b in sorted(x for n in STAGES for x in ranges[n][r]):
            if a>cursor or cursor>end:
                break
            cursor = max(cursor,b+16)
        require(cursor>end,(r,cursor))
        print("PASS residue",r,start,end)
    print("PASS every odd target from",LEFT,"through",RIGHT)


def run():
    require(len(sys.argv)>=2,"supply the field_cover executable")
    binary = str(Path(sys.argv[1]).resolve())
    stages = list(map(int,sys.argv[2:])) or list(STAGES)
    ranges = {}
    for n in stages:
        text = subprocess.check_output([binary],text=True,input=raw_input(n))
        ranges[n] = parse(text,n)
        for line in text.splitlines():
            if line.startswith("checked"):
                print(line,flush=True)
        print("PASS stage",n,"intervals",sum(map(len,ranges[n].values())),flush=True)
    if set(stages)==set(STAGES):
        verify(ranges)


if __name__=="__main__":
    run()
