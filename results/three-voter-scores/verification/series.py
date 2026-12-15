#!/usr/bin/env python3
"""Exact search for a series-parallel poset of upsets along a fixed order."""
from functools import lru_cache
from itertools import combinations
from search import sequences
from verify import labelled_scores
from sys import argv


def reverse(e):
    return tuple(-x for x in reversed(e))


def decision(e):
    return solve(min(e, reverse(e)))


@lru_cache(140000)
def solve(e):
    n = len(e)
    if n == 1:
        return True if e == (0,) else None
    if sum(e) or any(t < -i or t >= n-i for i, t in enumerate(e)):
        return None
    s = 0
    for i in range(1, n):
        s += e[i-1]
        if s == i*(n-i):
            if (decision(tuple(z-n+i for z in e[:i])) and
                    decision(tuple(z+i for z in e[i:]))):
                return ('series', i)
            return None
        if not s:
            if decision(e[:i]) and decision(e[i:]):
                return ('cut', i)
            return None
        if not 0 <= s <= i*(n-i):
            return None
    if 0 in e:
        k = e.index(0)
        if decision(e[:k]+e[k+1:]):
            return ('parallel', (k,))
    x = max(range(n), key=lambda j: abs(e[j]))
    rest = tuple(i for i in range(n) if i != x)
    for k in range(n-1, abs(e[x]), -1):
        for subset in combinations(rest, n-k):
            if sum(e[i] for i in subset):
                continue
            if (decision(tuple(e[j] for j in subset)) and
                    decision(tuple(e[j] for j in range(n) if j not in subset))):
                return ('parallel', subset)
    return None

if __name__ == '__main__':
    for n in range(int(argv[1]), int(argv[2])+1):
        count=0
        for d in sequences(n):
            e=tuple(z-i for i,z in enumerate(d))
            if not decision(e):
                print('MISS', n, d, e, flush=True)
                break
            count+=1
        else:
            print(n,count,solve.cache_info(),flush=True)
            continue
        break
