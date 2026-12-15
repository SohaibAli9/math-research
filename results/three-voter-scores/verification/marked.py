#!/usr/bin/env python3
"""A designated candidate at the bottom of a ballot via smaller profiles."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import accumulate
from math import comb

from lift import join, profile
from search import sequences
from verify import landau, labelled_scores


@lru_cache(maxsize=40000)
def fixed(t, limit=2000):
    """Try three ballots with the specified scores in top-to-bottom voter 1 order."""
    n = len(t)
    if not landau(sorted(t)):
        return None
    d = [x+i for i, x in enumerate(t)]
    a, b = [-1]*n, [-1]*n
    mask = (1 << n)-1
    visits = 0

    def search(left, right, unused, free):
        nonlocal visits
        if not unused:
            return True
        visits += 1
        if visits > limit:
            return False  # heuristic only; no impossibility assertion
        count = n+1
        for i in unused:
            shift = d[i]+1-n
            opt = free[i] & left & (right << shift if shift >= 0 else right >> -shift)
            if not opt:
                return False
            if opt.bit_count() < count:
                count, pivot, bits = opt.bit_count(), i, opt
        others = [j for j in unused if j != pivot]
        while bits and visits <= limit:
            bit = bits & -bits
            bits ^= bit
            row = bit.bit_length()-1
            col = d[pivot]-row
            allowed = free.copy()
            for j in others:
                if j > pivot and d[j] < d[pivot]:
                    lo, hi = max(0, d[j]-col+1), row
                elif j < pivot and d[j] > d[pivot]:
                    lo, hi = row+1, min(n, d[j]-col)
                else:
                    continue
                if lo < hi:
                    allowed[j] &= ~((1 << hi)-(1 << lo))
            if search(left^bit, right^(1 << (n-1-col)), others, allowed):
                a[pivot], b[pivot] = row, col
                return True
        return False

    if not search(mask, mask, list(range(n)), [mask]*n):
        return None
    first = list(range(1, n+1))
    result = [first]+[sorted(first, key=lambda x: -p[x-1]) for p in (a, b)]
    if labelled_scores(result) != t:
        raise ArithmeticError("prescribed order verification")
    return result


def ferrers(a, b, weight):
    if not a:
        if not weight:
            yield ()
        return
    for first in range(min(b, weight), (weight+a-1)//a-1, -1):
        for rest in ferrers(a-1, first, weight-first):
            yield (first,)+rest


@lru_cache(maxsize=5000)
def opposed(d, k):
    """Make voters 1 and 2 put the first k above and below the rest respectively."""
    n = len(d)
    if k in (0, n):
        return profile(d)
    # At a tight cut the prefix always loses to the suffix. Splitting
    # either part can be done recursively without restricting the other.
    for j in range(1, n):
        if sum(d[:j]) == comb(j, 2):
            lo = opposed(d[:j], min(j, k))
            hi = opposed(tuple(x-j for x in d[j:]), max(0, k-j))
            hi = [[x+j for x in row] for row in hi]
            v = [lo[0]+hi[0], hi[1]+lo[1], hi[2]+lo[2]]
            first = set(range(1, k+1))
            if (labelled_scores(v) != d or set(v[0][:k]) != first or set(v[1][-k:]) != first):
                raise ArithmeticError("tight split failed")
            return v
    for p in ferrers(k, n-k, sum(d[:k])-comb(k, 2)):
        q = [sum(x >= n-j for x in p) for j in range(k, n)]
        a = fixed(tuple(x-z for x, z in zip(reversed(d[:k]), p)), 100000)
        if not a:
            continue
        b = fixed(tuple(x-k+z for x, z in zip(reversed(d[k:]), q)), 100000)
        if not b:
            continue
        pivot, high, low = join(a, b, p)
        ids = list(range(k, 0, -1))+list(range(n, k, -1))
        v = [[ids[x-1] for x in row] for row in (high, low, pivot)]
        first = set(range(1, k+1))
        if (labelled_scores(v) != d or set(v[0][:k]) != first or set(v[1][-k:]) != first):
            raise ArithmeticError("opposed split failed")
        return v
    raise ArithmeticError(f"unverified opposed split {d}, {k}")


def marked_bottom(scores, mark, limit=None, both=False):
    """Input labels are the positions in scores. The first ballot puts mark last."""
    d = tuple(scores)
    if not landau(sorted(d)) or not 0 <= mark < len(d):
        raise ValueError("invalid input")
    if len(d) == 1:
        return [[1], [1], [1]]

    labels = sorted((i for i in range(len(d)) if i != mark), key=d.__getitem__)
    m = len(labels)
    slack = [0]+list(accumulate(d[x]-i for i, x in enumerate(labels)))
    floor = list(accumulate(slack[::-1], min))[::-1]
    losses = [0]
    for cap in floor[1:]:
        losses.append(min(losses[-1]+1, cap))
    if losses[-1] != m-d[mark]:
        raise ArithmeticError("wrong number of losses")

    ends = [i for i in range(m+1) if losses[i] == slack[i]]
    pieces = list(zip(ends, ends[1:]))
    large = sorted(range(len(pieces)), key=lambda j: pieces[j][0]-pieces[j][1])[:1 if both else 2]
    first = [mark+1]
    up, down, middle, other = [], [], [], []
    special = {}
    for j, (l, r) in enumerate(pieces):
        size = r-l
        if limit is not None and size > limit:
            raise ArithmeticError("oversized X-ray request")
        k = losses[r]-losses[l]
        if any(losses[i]-losses[l] != min(i-l, k) for i in range(l, r+1)):
            raise ArithmeticError("winning set not a prefix")
        sub = tuple(d[labels[i]]-l-int(i-l < k) for i in range(l, r))
        if not landau(sub):
            raise ArithmeticError("invalid residual piece")
        if j in large:
            v = profile(sub)
            if len(large) == 2 and j == large[1]:
                v = [v[1], v[0], v[2]]
        else:
            if size > (12 if both else 8):
                raise ArithmeticError("larger opposed table required")
            v = opposed(sub, k)
        x, y, z = [[labels[l+i-1]+1 for i in row] for row in v]
        first = z+first
        if j in large:
            special[j] = x, y, k
        else:
            up += x[:k]
            down += x[k:]
            middle = y[:size-k]+middle
            other = y[size-k:]+other

    x, y, k = special[large[0]]
    u, v, t = special[large[1]] if len(large) == 2 else ([], [], 0)
    second = up+x[:k]+[mark+1]+x[k:]+down+u
    third = v[:t]+[mark+1]+v[t:]+middle+y+other
    ballots = [first, second, third]
    if first[-1] != mark+1 or labelled_scores(ballots) != d:
        raise ArithmeticError("marked profile failed")
    return ballots


def marked_ends(d, mark, limit=None):
    """Put the specified label first on one ballot and last on the next."""
    a, b, c = marked_bottom(d, mark, limit, both=True)
    if c[0] != mark+1 or a[-1] != mark+1:
        raise ArithmeticError("marked opposite ends failed")
    return [c, a, b]


def marked_top(d, mark, limit=None):
    v = marked_bottom(tuple(len(d)-1-x for x in d), mark, limit)
    return [row[::-1] for row in v]


def tests(through, marked):
    ncuts = nmarks = 0
    for m in range(2, through+1):
        for d in sequences(m):
            for k in range(1, m):
                opposed(d, k)
                ncuts += 1
    print(f"PASS {ncuts} opposed splits (m=2..{through})", flush=True)
    for m in range(1, marked+1):
        for d in sequences(m):
            for j in range(m):
                marked_bottom(d, j, m-1)
                marked_ends(d, j, m-1)
                nmarks += 1
    print(f"PASS {nmarks} designated candidates, last-place and opposite-end profiles (m=1..{marked})")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=8)
    parser.add_argument("--marked-through", type=int, default=11)
    args = parser.parse_args()
    tests(args.through, args.marked_through)
