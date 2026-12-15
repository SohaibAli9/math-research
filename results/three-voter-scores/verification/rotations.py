#!/usr/bin/env python3
"""A regular profile with short intervals on one ballot free to permute."""

from collections import Counter
import argparse
import json

from search import sequences, witness
from verify import landau, verify


def regular(h):
    n = 2*h+1
    u = [(i+h) % n for i in range(n)]
    v = [3*h-i-u[i] for i in range(n)]
    return [sorted(range(n), key=x.__getitem__, reverse=True) for x in (list(range(n)), u, v)]


def move(blocks, h, even=False):
    """Use one-based candidates. Each block specifies a permutation of local ranks."""
    v = regular(h)
    if even:
        v = [[x-int(x > h) for x in ballot if x != h] for ballot in v]
    slots = list(range(len(v[0])))
    pos = 0
    for b in blocks:
        m = len(b)
        if sorted(b) != list(range(m)) or m > h+1-int(even):
            raise ValueError(f"invalid block {b}")
        slots[pos:pos+m] = [pos+x for x in b]
        pos += m
    if pos != len(slots):
        raise ValueError("the blocks must tile the rank positions")
    v[0] = sorted(range(pos), key=slots.__getitem__, reverse=True)
    return [[x+1 for x in ballot] for ballot in v]


def unit_steps(shifts):
    """Use length p+1 cycles giving p increases of one and one drop of p."""
    if max(shifts, default=0) > 1 or sum(shifts) != 0:
        raise ValueError("bad steps")
    blocks = []
    for z in shifts:
        if z < 0:
            blocks.append(list(range(1, 1-z))+[0])
        if z == 0:
            blocks.append([0])
    return blocks


def small_steps(shifts):
    """Handle every zero-sum multiset supported in [-2, 2]."""
    c = Counter(shifts)
    blocks = []
    cut = min(c[-2], c[2])
    c[2] -= cut
    c[-2] -= cut
    blocks.extend([[2, 3, 0, 1]]*(cut//2))
    if cut % 2:
        if c[0]:
            blocks.append([2, 1, 0])
            c[0] -= 1
        elif c[1] and c[-1]:
            blocks.append([2, 0, 3, 1])
            c[1] -= 1
            c[-1] -= 1
        else:
            sign = 1 if c[2] else -1
            p = [2, 0, 4, 1, 3]
            blocks.append(p if sign == 1 else [4-x for x in p[::-1]])
            c[2*sign] -= 1
            c[-sign] -= 2
    if min(c.values(), default=0) < 0:
        raise ArithmeticError("incorrect remainder")
    rest = list(c.elements())
    if not c[2]:
        blocks += unit_steps(rest)
    else:
        blocks += [[len(b)-1-x for x in b[::-1]] for b in unit_steps([-x for x in rest])]
    return blocks


def construct(scores):
    """Return a checked profile, or None when no case of this lemma applies."""
    d = tuple(scores)
    if not landau(d):
        raise ValueError("not a score sequence")
    n = len(d)
    h = n//2
    if n % 2 and d[-1] <= h+1:
        v = move(unit_steps([x-h for x in d]), h)
    elif n % 2 and d[0] >= h-1:
        v = [b[::-1] for b in move(unit_steps([h-x for x in d]), h)]
    elif n % 2 and d[0] >= h-2 and d[-1] <= h+2:
        v = witness(d) if n < 9 else move(small_steps([x-h for x in d]), h)
    elif n % 2 and len(set(d)) == 2 and n % (d[-1]-d[0]) == 0:
        p, q = h-d[0], d[-1]-h
        size = p+q
        block = [(i+q) % size for i in range(size)]
        v = move([block]*(n//size), h)
    elif n % 2 == 0 and d[-1] <= h:
        blocks = [[0]]*h + unit_steps([x-(h-1) for x in d[:h]])
        v = move(blocks, h, even=True)
    elif n % 2 == 0 and d[0] >= h-1:
        v = [b[::-1] for b in construct(tuple(n-1-x for x in reversed(d)))]
    else:
        return None
    verify(d, v)
    return v


def tests(limit):
    from random import Random
    checked = 0
    for n in range(1, limit+1):
        for d in sequences(n):
            checked += construct(d) is not None
    print(f"PASS {checked} rotation-family cases through {limit}", flush=True)
    checked = 0
    for n in range(3, 100, 2):
        for k in range(2, n//2+1):
            if n % k:
                continue
            for p in range(1, k):
                q = k-p
                d = (n//2-p,)*(n*q//k) + (n//2+q,)*(n*p//k)
                verify(d, construct(d))
                checked += 1
    print(f"PASS {checked} odd two-level rotations through 99", flush=True)
    rng = Random(15764)
    for h in range(4, 61):
        for _ in range(12):
            n = 2*h+1
            # Pairs and triples of steps, padded by zeros if needed.
            steps = []
            while len(steps) < n:
                block = rng.choice([(2,-2), (1,-1), (-2,1,1), (2,-1,-1), (0,)])
                steps.extend(block if len(steps)+len(block) <= n else (0,))
            d = tuple(sorted(x+h for x in steps))
            verify(d, construct(d))
    print("PASS 684 centered examples")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", default=13, type=int)
    parser.add_argument("scores", type=int, nargs="*")
    args = parser.parse_args()
    if args.scores:
        v = construct(args.scores)
        if v is None:
            parser.error("outside the rotation families")
        print(json.dumps(dict(scores=args.scores, ballots=v)))
    else:
        tests(args.through)
