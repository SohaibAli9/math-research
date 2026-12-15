#!/usr/bin/env python3
"""Independent audit of the finite diagram certificates and the size-16 exclusion.

Reads JSON lines on stdin. Only Python's standard library is used. No imports
from the mathematical construction, solver, exporter or ballot checker.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
import sys


def require(test, error):
    if not test:
        raise ArithmeticError(error)


def sorted_groups(groups):
    return tuple(sorted(tuple(sorted(x)) for x in groups))


def base_keys():
    target = {}
    u, v, w, z = (1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 2, 3)
    removable = [(u,), (v, w), (v, v, v), (w, w, w), (z, z)]
    for g in removable:
        target['pure', sorted_groups(g), 0, 0] = 0
    for i, j, k, l in product(range(9), range(7), range(6), range(5)):
        for end in ((), ((1,),), ((1, 1),), ((1, 2),)):
            g = sorted_groups((u,)*i+(v,)*j+(w,)*k+(z,)*l+end)
            size = sum(sum(x) for x in g)
            if size > 26:
                continue
            for singles, doubles in product(range(4), range(1, 7)):
                left = size-singles-2*doubles
                if singles+doubles <= 6 and left >= 0 and left % 3 == 0:
                    target['normal', g, singles, doubles] = 0
            if not any(all(g.count(x) >= p.count(x) for x in set(p)) for p in removable):
                require(size <= 19, 'packet bound')
                for t in (0, 1, 2, -1):
                    if size % 3 == t % 3:
                        target['special', g, t] = 0
    return target


@lru_cache(maxsize=None)
def partitions(maximum, budget):
    # All partitions of weight <= budget, in decreasing order.
    if maximum == 0:
        return ((),)
    return tuple((maximum,)*j + tail for j in range(budget//maximum + 1)
                 for tail in partitions(maximum-1, budget-j*maximum))


def exceptional_keys():
    expected = {}
    states = 0
    for x in range(1, 11):
        for y in range(1, x+1):
            for z in range(1, min(8, y)+1):
                if x-y > 1 or y-z > 1:
                    continue
                # All later entries are <=z. Removed weight is at most
                # 2*x+y-2 and the last possibly retained tail weighs <=3.
                for later in partitions(z, 2*x+y+1):
                    if not set(range(1, z)).issubset(later):
                        continue
                    for a in range(x):
                        for b in range(x+y):
                            p, q, i = a, b, 0
                            while i < len(later):
                                if p >= later[i]:
                                    p -= later[i]
                                    i += 1
                                elif i+1 < len(later) and q >= sum(later[i:i+2]):
                                    q -= sum(later[i:i+2])
                                    i += 2
                                else:
                                    break
                            if len(later)-i > 2:
                                continue
                            states += 1
                            r, s = p+q%2, q//2+1
                            require(0 <= r <= 3 and 1 <= s <= 6-r, 'short-row range')
                            diff = (r+2*s) - (x+y+z-3*(z-1)+sum(later[i:]))
                            require(diff <= 5, 'normalization bound')
                            if diff == 3:
                                seq = (x, y, z) + later
                                cost = sum(seq)-a-b-2
                                if cost >= 3 and cost % 3 == 0:
                                    expected['exception', seq, a, b] = 0
    require(states == 6719, 'last-group enumeration')
    print(f'PASS {states} independently enumerated terminal states')
    return expected


def validate(record):
    kind, args, groups, heights, data, pair = record
    rows = [tuple(row) for row in data]
    g = sorted_groups(groups)
    n = len(heights)
    extra = []
    pos = 0
    for block in groups:
        require(sorted(block) == sorted(heights[pos:pos+len(block)]), 'block heights')
        if len(block) == 3:
            extra.append((pos, 3))
        pos += len(block)
    if kind == 'exception':
        a, b, seq = args
        require(not groups and sorted(seq) == sorted(heights), 'exception heights')
        key = kind, tuple(seq), a, b
        r, s = a+b%2, b//2+1
    else:
        require(pos == n, 'group coverage')
        if kind == 'special':
            key = kind, g, args
            r, s = max(args, 0), int(args == -1)
        else:
            r, s = args
            key = kind, g, r, s
    # Construct the 0/1 matrix literally, count its column sums and test
    # every ordered pair of intervals for forbidden strict containment.
    matrix = []
    for left, length in rows:
        require(type(left) is int and type(length) is int, 'row type')
        require(0 <= left < left+length <= n and length <= 3, 'row bounds')
        matrix.append([int(left <= j < left+length) for j in range(n)])
    require([sum(col) for col in zip(*matrix)] == heights, 'matrix column sums')
    for start, size in rows+extra:
        for i, d in rows+extra:
            require(not (start < i and i+d < start+size), 'strict containment')
    if pair is not None:
        l, j = pair
        require(kind == 'special' and j in (l, l+1), 'invalid nested pair')
        rows.remove((l, 2))
        rows.remove((j, 1))
    require(sum(d == 1 for _, d in rows) == r, 'wrong singles')
    require(sum(d == 2 for _, d in rows) == s, 'wrong doubles')
    triples = sum(d == 3 for _, d in rows) + int(pair is not None)
    require(3*triples+r+2*s == sum(heights), 'wrong triples')
    if r:
        require((0, 1) in rows or (n-1, 1) in rows, 'ordinary singleton is not exposed')
    if kind == 'special' and args == -1:
        require((0, 2) in rows and [0, 1] not in data, 'double is not exposed')
    return key


def diagrams():
    # Independently enumerate the two nondecreasing endpoint lists. A
    # seven-row diagram uses all eight columns and has area 25.
    required = [1, 2, 3, 4, 5, 5, 5]
    by_area = defaultdict(list)
    for ends in combinations_with_replacement(range(1, 9), 6):
        by_area[sum(ends)+8].append(ends+(8,))
    answer = Counter()
    for tail in combinations_with_replacement(range(8), 6):
        L = (0,)+tail
        for R in by_area[sum(L)+25]:
            if sorted(r-l for l, r in zip(L, R)) != required:
                continue
            q = tuple(sorted(sum(l <= j < r for l, r in zip(L, R)) for j in range(8)))
            if q[0]:
                answer[q] += 1
    require(sum(answer.values()) == 2216 and len(answer) == 50, 'diagram count')
    require((1, 2, 2, 2, 3, 4, 5, 6) not in answer, 'unexcluded ordinary minimum')
    print('PASS independent endpoint enumeration, 2216 diagrams and 0 matches')


def main():
    keys = base_keys() | exceptional_keys()
    for line in sys.stdin:
        key = validate(json.loads(line))
        require(key in keys, f'unexpected key {key}')
        keys[key] += 1
    require(set(keys.values()) == {1}, 'missing or duplicated case')
    counts = dict(sorted(Counter(k[0] for k in keys).items()))
    print(f'PASS {len(keys)} positive diagram certificates {counts}')
    diagrams()


if __name__ == '__main__':
    main()
