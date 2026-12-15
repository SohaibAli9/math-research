#!/usr/bin/env python3
"""Unit ballots for two score levels via a recursive pair of rank permutations."""
from argparse import ArgumentParser
import json
from math import gcd

from verify import labelled_scores, landau, verify


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def flip(v):
    return [len(v)-1-i for i in reversed(v)]


def pair(l, k, p, q):
    """Split +p repeated l times and -q repeated k times between two permutations.

    The first permutation preserves both consecutive groups. Their inversions
    are disjoint. The recursion stack is explicit so it has no depth limit.
    """
    reductions = []
    while True:
        check(0 < p <= k and 0 < q <= l and l*p == k*q, "pair parameters")
        if p == k:
            a = list(range(l+k))
            b = list(range(p, p+l))+list(range(p))
            break
        if p < q:
            reductions.append(None)
            l, k, p, q = k, l, q, p
        reductions.append((l, k, p))
        l, k, p, q = p, k-p, l-q, q
    for step in reversed(reductions):
        if step is None:
            a, b = flip(a), flip(b)
            continue
        l, k, p = step
        a, b = (list(range(l))+[l+i for i in b],
                list(range(p, p+l))+[i+l*(i >= p) for i in a])
    return a, b


def divide(a, b, factor):
    """Compress aligned residue classes in a pair of rank permutations."""
    n = len(a)
    c = [n-1-i for i in b]
    check(sorted(a) == sorted(c) == list(range(n)), "rank permutations")
    check(all((x-y) % factor == 0 for x, y in zip(a, c)), "residue mismatch")
    order = sorted(range(n), key=lambda x: (x % factor, x))
    positions = [0]*n
    for i, t in enumerate(order):
        positions[t] = i
    return [[1+i for i in sorted(range(n), key=r.__getitem__, reverse=True)]
            for r in ([positions[x] for x in a], [n-1-positions[x] for x in c],
                      list(reversed(range(n))))]


def construct(d):
    """In voter 3, high scores come first, and equal scores use label order."""
    if not landau(d) or len(set(d)) != 2:
        raise ValueError("use a sorted two-level tournament score sequence")
    n = len(d)
    l = d.count(d[-1])
    p, q = 2*d[-1]-n+1, n-1-2*d[0]
    a, b = pair(l, n-l, p, q)
    return divide(a, b, 2)


def validate_pair(l, k, p, q):
    n = l+k
    a, b = pair(l, k, p, q)
    check(sorted(a) == sorted(b) == list(range(n)), "not permutations")
    check(set(a[:l]) == set(range(l)), "first permutation mixes groups")
    check(all(x+y-2*i == (p if i<l else -q) for i, (x, y) in enumerate(zip(a, b))),
          "wrong shifts")
    # Check disjoint inversions independently, including within each group.
    mask = 0
    below = []
    for r in (a, b):
        inv = [0]*n
        x = 0
        for i in sorted(range(n), key=r.__getitem__):
            inv[i] = x & ~((1 << (i+1))-1)
            x |= 1 << i
        below.append(inv)
    for x, y in zip(*below):
        mask |= x & y
    check(not mask, "common inversion")


def examples(limit):
    pairs = count = mixed = odd = even = 0
    for n in range(2, limit+1):
        for l in range(1, n):
            k = n-l
            d = gcd(l, k)
            for i in range(1, d+1):
                p, q = k//d*i, l//d*i
                validate_pair(l, k, p, q)
                pairs += 1
        # Independently enumerate by multiplicity and score of the lower level.
        for k in range(1, n):
            for low in range(k//2, (n+1)//2):
                high, rem = divmod(n*(n-1)//2-k*low, n-k)
                if rem or high <= low or high >= n:
                    continue
                target = (low,)*k+(high,)*(n-k)
                if not landau(target):
                    continue
                profile = construct(target)
                if labelled_scores(profile) != target[::-1] or profile[2] != list(range(1, n+1)):
                    raise ArithmeticError("wrong order on fixed ballot")
                count += 1
                mixed += n % (high-low) != 0
                odd += n % 2
                even += 1-n % 2
    print(f"PASS {pairs} rank splits through length {limit}", flush=True)
    print(f"PASS {count} two-level profiles ({odd} odd, {even} even, {mixed} with a nondividing gap)")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=101)
    parser.add_argument("scores", type=int, nargs="*")
    args = parser.parse_args()
    if args.scores:
        d = args.scores
        if not (landau(d) and len(set(d)) == 2):
            parser.error("use a sorted two-level tournament score sequence")
        ballots = construct(d)
        verify(d, ballots)
        print(json.dumps(dict(scores=d, ballots=ballots)))
    else:
        examples(args.through)
