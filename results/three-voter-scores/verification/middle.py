#!/usr/bin/env python3
"""Three score levels at odd order with the middle level at the mean."""
from argparse import ArgumentParser
import json
from math import gcd

from staircase import regular_swap
from two_levels import check, divide, flip, pair
from verify import landau, verify


def possible(h, p, q, size):
    g = p+q
    if g <= h or size == g:
        return True
    d = gcd(p, q)
    m = g//d
    width = h+1-(g-d)
    return width > 0 and ((size//m+width-1)//width)*(g-d)+size//m <= 2*h+1


def alternative(h, p, q, size):
    """size is the total number off the mean, p the rise, q the fall."""
    n = 2*h+1
    g = p+q
    check(min(p, q, size) > 0 and size <= n and size*p % g == 0, "input parameters")
    if not possible(h, p, q, size):
        return None
    if size == g and g >= h+1:
        return regular_swap(p, q, n-g)
    if size >= 2*g:
        a, b = pair(size*q//g, size*p//g, 2*p, 2*q)
        return divide(a+list(range(size, n)), b+list(range(size, n)), 2)
    a, b = list(range(n)), list(range(n))
    # Restrict rotation by p to selected residue classes modulo d.
    d = gcd(p, q)
    copies = size//(g//d)
    capacity = h+1-g+d
    start = 0
    while copies:
        selected = min(d, copies, capacity)
        check(selected > 0, "impossible packet")
        length = g-d+selected
        check(start+length <= n and length <= h+1, "packet span")
        for i in range(length):
            if i % d < selected:
                b[start+i] = start+(i+p) % g
        start += length
        copies -= selected
    cut = 0
    # The unmodified baselines are cyclic rotations separated by h.
    A = [(i-cut) % n for i in range(n)]
    B = [(x+h) % n for x in A]
    C = [3*h-x-y for x, y in zip(A, B)]
    aa, bb = [A[i] for i in b], [B[i] for i in a]
    check(sorted(aa) == sorted(bb) == sorted(C) == list(range(n)), "rank permutations")
    old = [x+y for x, y in zip(A, B)]
    delta = [aa[i]+bb[i]-old[i] for i in range(n)]
    check(sorted(delta) == [-q]*(size*p//g)+[0]*(n-size)+[p]*(size*q//g),
          "incorrect changes")
    return [[1+i for i in sorted(range(n), key=r.__getitem__, reverse=True)]
            for r in (aa, bb, C)]


def reduce(l, k, p, q):
    """Minimal-size pair for l copies of +p, k copies of -q, and some zeros."""
    check(min(l, k, p, q) > 0 and l*p == k*q, "unbalanced parameters")
    n = max(l+k, l+p, k+q)
    if n == l+k:
        return pair(l,k,p,q)
    if n != k+q:
        x,y = reduce(k,l,q,p)
        return flip(x),flip(y)
    # The last k candidates attain equality in the lower-end cut.
    # The first q have shifts p-k (l times), -k (q-l times).
    x,y = pair(l,q-l,p-k,k)
    return x+list(range(q,n)), [j+k for j in y]+list(range(k))


def construct(h, p, q, size):
    """Rank reduction with any allowed number of central scores."""
    n = 2*h+1
    g = p+q
    check(min(p,q,size)>0 and size<=n and size*p%g==0, "input parameters")
    l,k = size*q//g, size*p//g
    a,b = reduce(l,k,2*p,2*q)
    m = len(a)
    check(size<=m<=n and m==max(size,l+2*p,k+2*q), "minimal order")
    check([x+y-2*i for i,(x,y) in enumerate(zip(a,b))] ==
          [2*p]*l+[0]*(m-size)+[-2*q]*k, "shift split")
    return divide(a+list(range(m,n)), b+list(range(m,n)), 2)


def examples(through):
    tally = dict(sparse=0, repeated=0, crossing=0, exact=0)
    skipped = 0
    full = 0
    for n in range(3, through+1, 2):
        h = n//2
        for p in range(1, h+1):
            for q in range(1, h+1):
                g = p+q
                for span in range(g//gcd(p, q), n, g//gcd(p, q)):
                    low = span*p//g
                    high = span-low
                    if 2*q+low > n or 2*p+high > n:
                        continue
                    target = (h-q,)*low+(h,)*(n-span)+(h+p,)*high
                    check(landau(target), "target enumeration")
                    verify(target,construct(h, p, q, span))
                    full += 1
                    v = alternative(h, p, q, span)
                    if v is None:
                        check(g>h and span!=g, "miss in proved range")
                        skipped += 1
                        continue
                    verify(target, v)
                    kind = ('exact' if span == g else 'crossing' if g > h else
                            'sparse' if span < g else 'repeated')
                    tally[kind] += 1
    print(f"PASS all {full} three-level profiles containing the mean through {through}")
    print(f"PASS {sum(tally.values())} alternative profiles, {tally}, {skipped} only by reduction")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=51)
    parser.add_argument("scores", type=int, nargs="*")
    args = parser.parse_args()
    if args.scores:
        n = len(args.scores)
        h = n//2
        if not (landau(args.scores) and n % 2 and len(set(args.scores)) == 3 and h in args.scores):
            parser.error("use an odd order and three scores with the mean present")
        v = construct(h, args.scores[-1]-h, h-args.scores[0], n-args.scores.count(h))
        verify(args.scores, v)
        print(json.dumps(dict(scores=args.scores, ballots=v)))
    else:
        examples(args.through)
