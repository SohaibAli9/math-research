#!/usr/bin/env python3
"""Absorption into rotations via rank blocks with one missing position."""
from argparse import ArgumentParser
from collections import Counter, deque
from functools import lru_cache
from itertools import accumulate, chain, product
from math import gcd
from random import Random

from punctures import check, puncture
from repetitions import walk
from two_levels import divide
from verify import verify


def congruence(g, generators, target):
    """Shortest nonnegative combination modulo g."""
    if not target:
        return []
    chosen = dict()
    for i,x in enumerate(generators):
        if x%g:
            chosen[x%g] = i
    via = {0:None}
    todo = deque([0])
    while todo:
        t = todo.popleft()
        for delta,i in chosen.items():
            r = (t+delta)%g
            if r in via:
                continue
            via[r] = (t,i)
            if r == target:
                answer = []
                while r:
                    r,j = via[r]
                    answer.append(j)
                return answer
            todo.append(r)
    raise ArithmeticError("residue not reachable")


def cap(p,q,c,up):
    """Return pairs of group sizes climbing from zero to c or descending."""
    g,d = p+q,gcd(p,q)
    z = c if up else -c
    length = next(i for i in range(c//d,c//d+g//d) if (i*p-z)%g==0)
    positive = (z+length*q)//g
    negative = length-positive
    check(min(positive,negative)>=0, "cap signs")
    h = 0 if up else c
    out = []
    for i in range(1,length+1):
        if positive and (h < q or not negative):
            h += p
            positive -= 1
        else:
            h -= q
            negative -= 1
        u = 1+((i-1-length if up else i)*p)%g
        check(0<=h<=c, "cap height")
        out.append((u,h))
    check(h==(c if up else 0), "cap endpoint")
    return out


def plan(t,p,q):
    """Return a path and indices of the stationary blocks to be filled."""
    z = walk(t)
    h = list(accumulate(z, initial=0))
    s = len(t)
    g = p+q
    c = 2*g+(-p*s*(s+1)//2)%g
    r = [x-i*p for i,x in enumerate(h)]
    need = (-(s-1)*c-sum(h))%g
    check(need%gcd(g,*r)==0, "modular obstruction")
    counts = Counter(congruence(g,r,need))
    counts[0] += 2*g-counts.total()
    left = cap(p,q,c,True)
    items = []
    step = 0
    for i in range(s+1):
        for _ in range(counts[i]):
            step += 1
            items.append((1,c+h[i]+step*p%g))
        if i<s:
            items.append((1,c+h[i+1]+step*p%g))
    check(step==2*g and items[-1]==(1,c), "interior endpoint")
    total = sum(v for u,v in items[:-1])
    check(total%g==0 and min(v for u,v in items)>=2*g, "tile partition")
    return left+items+cap(p,q,c,False), len(left), len(left)+len(items)-1


@lru_cache(1024)
def tile(p,q,h):
    return puncture(p,q,h)


def assign(groups,p,q,lo,hi):
    """Produce permutations of the path positions, with holes in the central tiles."""
    sizes = list(chain.from_iterable(groups))
    cum = list(accumulate(sizes, initial=0))
    n = cum[-1]
    a,b = list(range(n)), list(range(n))
    for j in range(len(sizes)-1):
        row = (a,b)[j%2]
        x,y,z = cum[j:j+3]
        row[x:z] = list(range(x+z-y,z))+list(range(x,x+z-y))
    g = p+q
    source = [x for i in range(lo,hi) for x in range(cum[2*i+1],cum[2*i+2])]
    for k in range(0,len(source),g):
        seg = source[k:k+g]
        start = seg[0]
        hole, = set(range(g+1))-{x-start for x in seg}
        block = tile(p,q,hole)
        for x in seg:
            check(a[x]==x-1 and b[x]==x+1, "wrong untranslated ranks")
            u,v = block[x-start]
            a[x],b[x] = start+u-1,start+v+1
    return a,b


def compressed(t,p,q):
    """Count the actual contributions without storing a ballot."""
    w,lo,hi = plan(t,p,q)
    counts = Counter()
    size = 0
    for i,(u,v) in enumerate(w):
        previous = w[i-1][1] if i else 0
        following = w[i+1][0] if i+1<len(w) else 0
        counts[v-previous] += u
        if lo<=i<hi:
            check(following==u==1, "nonstationary block in a tile")
            size += v
        elif v:
            counts[following-u] += v
    check(size%(p+q)==0, "tile size")
    counts[p] += q*(size//(p+q))
    counts[-q] += p*(size//(p+q))
    a = max(p,q,max(map(abs,t)))
    check(counts.total()<=12*a*(len(t)+20*a), "size bound")
    extra = counts.copy()
    extra.subtract(t)
    check(all(k in (p,-q) and v>0 or v==0 for k,v in extra.items()) and
          sum(k*v for k,v in extra.items())==0, "unbalanced extras")
    return counts


def actual(t,p,q):
    w,lo,hi = plan(t,p,q)
    a,b = assign(w,p,q,lo,hi)
    n = len(a)
    check(sorted(a)==sorted(b)==list(range(n)), "rank permutations")
    # Scanning by index, no earlier point may be strictly northeast.
    # Fenwick tree of maxima indexed by reversed first rank.
    peaks = [-1]*(n+1)
    for x,y in zip(a,b):
        j = n-x-1
        while j:
            check(peaks[j]<y, "common inversion")
            j -= j&-j
        j = n-x
        while j<=n:
            peaks[j] = max(peaks[j],y)
            j += j&-j
    check(Counter(x+y-2*i for i,(x,y) in enumerate(zip(a,b)))==compressed(t,p,q),
          "incorrect actual shifts")
    return a,b


def tests():
    cases = large = samples = 0
    rng = Random(261215764)
    for p,q in product(range(2,22,2),repeat=2):
        for length in range(2,22):
            points = [0]+[rng.randint(-10,10) for _ in range(length-1)]+[0]
            t = [x-y for x,y in zip(points,points[1:])]
            rng.shuffle(t)
            compressed(t,p,q)
            cases += 1
            if length in (4,13) or max(p,q)<=8:
                actual(t,p,q)
                large += 1
    for p,q in product((2,4,6),repeat=2):
        for t in ((2,-2),(4,2,-6),(2,2,2,2,-8),(4,4,-2,-2,-2,-2)):
            a,b = actual(t,p,q)
            if not len(a)%2:
                a.append(len(a))
                b.append(len(b))
            n = len(a)
            expected = compressed(t,p,q)
            expected[0] += n-expected.total()
            scores = sorted((t+n-1)//2 for t in expected.elements())
            verify(scores,divide(a,b,2))
            samples += 1
    print(f"PASS {cases} residue schedules, {large} rank pairs, {samples} full profiles")


if __name__=='__main__':
    tests()
