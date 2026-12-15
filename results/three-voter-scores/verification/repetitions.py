#!/usr/bin/env python3
"""Unit ballots from an arbitrary repeated, balanced list of margins."""
from argparse import ArgumentParser
from collections import Counter
from itertools import accumulate, combinations_with_replacement
from math import gcd
import json

from two_levels import divide
from verify import verify


def walk(t):
    """Order a zero-sum word with nonnegative partial sums below p+q."""
    if not t or sum(t):
        raise ValueError("use a nonempty balanced word")
    up, down = [x for x in t if x > 0], [x for x in t if x < 0]
    q, top = -min(t), max(t)-min(t)
    h = 0
    ans = [0]*t.count(0)
    while up or down:
        x = up.pop() if up and h < q else down.pop()
        h += x
        if not 0 <= h < top:
            raise ArithmeticError("walk left its interval")
        ans.append(x)
    return ans


def blocks(t, c):
    z = walk(t)
    h = list(accumulate(z, initial=0))
    if c < 1 or max(h) > c:
        raise ValueError("repetition count too small for this walk")
    w = []
    for i in range(1,len(z)+1):
        w.extend((c-h[len(z)+1-i],h[i]))
    return w


def pairs(t, c):
    """Two rank permutations with disjoint inversions. Each shift occurs c times per copy."""
    w = blocks(t, c)
    start = list(accumulate(w, initial=0))
    n = c*len(t)
    a, b = list(range(n)), list(range(n))
    if start[-1] != n:
        raise ArithmeticError("length")
    for j in range(len(w)-1):
        v = (a,b)[j % 2]
        lo, mid, hi = start[j:j+3]
        v[lo:hi] = list(range(lo+w[j+1],hi))+list(range(lo,lo+w[j+1]))
    shifts = Counter(x+y-2*i for i,(x,y) in enumerate(zip(a,b)))
    if shifts != {k:c*v for k,v in Counter(t).items()}:
        raise ArithmeticError("incorrect multiplicity")
    return a,b


def ballots(scores):
    """Use the largest common multiplicity of the noncentral scores."""
    n = len(scores)
    counts = Counter(2*d-n+1 for d in scores)
    zeros = counts.pop(0,0)
    c = gcd(*counts.values()) or 1
    t = [x for x,k in sorted(counts.items()) for _ in range(k//c)]
    a,b = pairs(t,c) if t else ([],[])
    a.extend(range(n-zeros,n))
    b.extend(range(n-zeros,n))
    v = divide(a,b,2)
    verify(scores,v)
    return v


def tests(limit):
    splits = profiles = zeros = 0
    for m in range(2,limit+1):
        for t in combinations_with_replacement(range(-4,5),m):
            if sum(t) or not any(t):
                continue
            c = max(t)-min(t)-gcd(*t)
            for k in (c,c+1):
                a,b = pairs(t,k)
                n = len(a)
                if (sorted(a) != list(range(n)) or sorted(b) != list(range(n)) or
                    any(a[i]>a[j] and b[i]>b[j] for i in range(n) for j in range(i+1,n))):
                    raise ArithmeticError("invalid disjoint-inversion pair")
                splits += 1
                if any((x+n-1)%2 for x in t):
                    continue
                d = sorted((x+n-1)//2 for x in t for _ in range(k))
                verify(d,divide(a,b,2))
                ballots(d)
                profiles += 1
                if n%2:
                    extra = sorted([x+1 for x in d]+[(n+1)//2]*2)
                    ballots(extra)
                    zeros += 1
    for n in range(1,40,2):
        ballots([n//2]*n)
    print(f"PASS {splits} pairs, {profiles} repeated profiles, {zeros} added central pairs, 20 regular")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through",type=int,default=10)
    parser.add_argument('scores',type=int,nargs='*')
    args = parser.parse_args()
    if args.scores:
        print(json.dumps(dict(scores=args.scores,ballots=ballots(args.scores))))
    else:
        tests(args.through)
