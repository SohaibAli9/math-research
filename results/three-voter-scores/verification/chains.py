#!/usr/bin/env python3
"""Check the stronger requirement of transitive parts and acyclic cross arcs."""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import comb

from paths import dual
from rotations import construct
from search import sequences
from verify import landau, labelled_scores, verify


def as_votes(d, word):
    """The word is in ascending order in the cross ballot.

    Each entry gives the score, block index and within-block outdegree.
    """
    ids = list(range(len(d)))
    labels = sorted(ids, key=lambda x: word[x][0])
    ranks = {x: j+1 for j, x in enumerate(labels)}
    v = [sorted(ids, key=lambda x: (word[x][1], word[x][2]), reverse=True),
         sorted(ids, key=lambda x: (word[x][1], x)), ids[::-1]]
    votes = [[ranks[x] for x in ballot] for ballot in v]
    if labelled_scores(votes) != d:
        raise ArithmeticError(f"unverified transitive partition {d}")
    return votes


def two_classes(d):
    """Positive search for a word using at most two classes."""
    n = len(d)
    for size in range(n//2, 0, -1):
        @lru_cache(maxsize=20000)
        def visit(scores, a, b):
            if not scores:
                return ()
            i, j = size-a.bit_count(), n-size-b.bit_count()
            # Unused internal ranks can only gain further cross wins.
            if (scores[0] < min(i, j) or (a and j+a.bit_length()-1 > scores[-1])
                    or (b and i+b.bit_length()-1 > scores[-1])):
                return None
            for block, available, offset in ((0, a, j), (1, b, i)):
                for z, value in enumerate(scores):
                    r = value-offset
                    if r < 0 or not (available >> r) & 1 or (z and scores[z-1] == value):
                        continue
                    if z and offset == scores[0] == min(i, j):
                        continue
                    u, v = (a, b ^ (1 << r)) if block else (a ^ (1 << r), b)
                    rest = visit(scores[:z]+scores[z+1:], u, v)
                    if rest is not None:
                        return ((value, block, r),)+rest
            return None

        found = visit(d, (1 << size)-1, (1 << (n-size))-1)
        visit.cache_clear()
        if found is not None:
            return found
    return None


def patterns(n, a, b, num_low):
    """Every allowed single class in a two-level score list."""
    for s in range(1, b+2):
        for k in range(min(s, num_low)+1):
            for low in combinations(range(s), k):
                offsets = sorted(((a if r in low else b)-r, r) for r in range(s))
                if offsets[0][0] < 0 or offsets[-1][0] > n-s:
                    continue
                places = tuple(t+j for j, (t, _) in enumerate(offsets))
                mask = sum(1 << x for x in places)
                yield mask, low, tuple((x, t+r, r) for x, (t, r) in zip(places, offsets))


def exact(d, max_parts=None):
    """A complete search by the greatest uncovered position. Return the number of nodes at each depth."""
    a, b, n = d[0], d[-1], len(d)
    if a == b or d != tuple(sorted(d)) or set(d) != {a, b} or not landau(d):
        raise ValueError("use a two-level Landau list")
    num_low = d.count(a)
    rows = list(patterns(n, a, b, num_low))
    count = Counter()

    def cover(mask, need, depth):
        count[depth] += 1
        if not mask:
            if need:
                raise ArithmeticError("wrong number of low scores")
            return ()
        if depth == max_parts:
            return None
        for places, low, entries in rows:
            if (len(low) > need or mask.bit_length() != places.bit_length()
                    or mask & places != places):
                continue
            rest = cover(mask ^ places, need-len(low), depth+1)
            if rest is not None:
                return (entries,)+rest
        return None

    parts = cover((1 << n)-1, num_low, 0)
    if parts is not None:
        word = [None]*n
        for j, entries in enumerate(parts):
            for i, t, r in entries:
                word[i] = (t, j, r)
        as_votes(d, word)
    return parts, len(rows), tuple(count[i] for i in range(len(count)))


def smaller(through):
    # Reuse direct sums and duality, with verification after translating back.
    @lru_cache(maxsize=20000)
    def get(d):
        n = len(d)
        if n == 1:
            return ((0, 0, 0),)
        if d > dual(d):
            w = get(dual(d))
            cnt = Counter(c for _, c, _ in w)
            return tuple((n-1-s, c, cnt[c]-1-r) for s, c, r in reversed(w))
        for k in range(1, n):
            if sum(d[:k]) == comb(k, 2):
                v = get(d[:k])
                cnt = Counter(c for _, c, _ in v)
                w = get(tuple(x-k for x in d[k:]))
                return v+tuple((s+k, c, cnt[c]+r) for s, c, r in w)
        v = two_classes(d)
        if not v:
            raise ArithmeticError(f"missing positive certificate {d}")
        return v

    total = 0
    for n in range(1, through+1):
        for d in sequences(n):
            word = get(d)
            as_votes(d, word)
            total += 1
    print(f"PASS {total} two-class witnesses through {through}", flush=True)


def check():
    for k, a, b in ((3, 3, 8), (5, 3, 9)):
        d = (a,)*k+(b,)*(15-k)
        parts, size, counts = exact(d, 2)
        positive = exact(d, 3)[0]
        if parts is not None or not positive or len(positive) != 3:
            raise ArithmeticError("size-15 obstruction")
        print(f"PASS 15 labels, {k} low, {size} patterns, search {counts}, minimum 3 classes")
    total = 0
    for n in range(2, 21):
        for k in range(1, n):
            for a in range((n-1)//2+1):
                b, r = divmod(comb(n, 2)-k*a, n-k)
                if r or b <= a:
                    continue
                d = (a,)*k+(b,)*(n-k)
                if landau(d):
                    parts = exact(d, 3)[0]
                    if not parts:
                        raise ArithmeticError(f"missing three-class witness {d}")
                    total += 1
    print(f"PASS {total} two-level score lists through 20 use at most 3 classes")
    for r in range(3, 9):
        d = (r+1,)*3+(3*r+2,)*(6*r)
        parts, size, counts = exact(d)
        if parts is not None:
            raise ArithmeticError("purported obstruction has a cover")
        verify(d, construct(d))
        print(f"PASS r={r}, {size} patterns, search {counts}, no cover, rotation profile verified")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=14)
    args = parser.parse_args()
    check()
    smaller(args.through)
