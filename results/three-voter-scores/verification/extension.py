#!/usr/bin/env python3
"""Replay the finite reduction on individual score lists, building full ballots.

The cross-check enumerates entire lists, without the endpoint and cut pruning
used by finite.py. It fails if a residual was omitted or if any class selected
by a sufficient inequality fails to produce a directly verified profile.
"""
import argparse
import json
from collections import Counter
from itertools import accumulate

from finite import H, arms, covered, groups, height, one_recipient, orders, shape, star_options
from lift import join, lift_two, profile
from marked import ferrers, fixed, marked_bottom, marked_ends, marked_top
from paths import dual
from search import sequences, structured
from verify import landau, labelled_scores


def reflected(v):
    n = len(v[0])
    return [[n+1-x for x in reversed(row)] for row in v]


def outer(d, ids, w):
    """Sort rows by cross wins. Check the actual residual list, not its bound."""
    n = len(d)
    m = n-len(ids)
    data = sorted(((d[i]-a, i, a) for i, a in zip(ids, w)), reverse=True)
    p = tuple(z for z, _, _ in data)
    if min(p) < 0 or max(p) > m:
        return None
    rest = [i for i in range(n) if i not in ids]
    b = tuple(d[i]-len(ids)+sum(z >= m-j for z in p) for j, i in enumerate(rest))
    if not landau(b):
        return None
    votes = fixed(tuple(a for _, _, a in data))
    if votes is None:
        return None
    v = join(votes, profile(b), p)
    labels = [i for _, i, _ in data]+rest
    return [[labels[x-1]+1 for x in row] for row in v]


def direct_left(d, k, h):
    """Try a short-side witness, with the actual long list substituted."""
    if k <= 5:
        for w in orders(k):
            v = outer(d, tuple(range(k)), w)
            if v is not None:
                return v
    for p in ferrers(k, len(d)-k, h):
        v = outer(d, tuple(reversed(range(k))), tuple(x-y for x, y in zip(reversed(d[:k]), p)))
        if v is not None:
            return v
    raise ArithmeticError("short block did not reconstruct")


def split(d, k, h, widths, option=None):
    n = len(d)
    if option is not None:
        _, ids, ranks, sizes, q = option
        x = len(ids)
        if x:
            core = [i for i in range(k) if i not in ids]
            target = tuple(d[i]-x-q*int(i == k-1) for i in core)
            internal = marked_ends(target, len(core)-1, len(core)-1)
            u, v, w = [[core[i-1]+1 for i in row] for row in internal]
            donors = sorted([(q, k)]+[(s, i+1) for s, i in zip(sizes, ids)], reverse=True)
            p = [s for s, _ in donors]+[0]*(len(core)-1)
            order = [i for _, i in donors]
            ranked = [i+1 for _, i in sorted(zip(ranks, ids), reverse=True)]
            a = [order+u[1:], v[:-1]+order[::-1], w+ranked]
        else:
            p = [h]+[0]*(k-1)
            a = marked_top(d[:k-1]+(d[k-1]-h,), k-1, k-1)
    else:
        p = []
        weight = h
        for width in widths:
            p.append(min(weight, width))
            weight -= p[-1]
        p += [0]*(k-len(p))
        a = profile(tuple(d[j]-p[j] for j in range(k)))
    b = tuple(d[i]-k+sum(x >= n-i for x in p) for i in range(k, n))
    return join(a, profile(b), p)


def build(d, r):
    """Construct votes using the branch predicted by each sufficient inequality."""
    n = len(d)
    slacks = [0]+list(accumulate(x-j for j, x in enumerate(d)))
    if 0 in slacks[1:-1]:
        k = slacks[1:-1].index(0)+1
        a, b = lift_two(d[:k]), lift_two(tuple(x-k for x in d[k:]))
        return 'tight', join(a, b, [0]*k)
    if d[0] == 1 and d[-1] == n-2:
        v = [[x+1 for x in row] for row in lift_two(tuple(x-1 for x in d[1:-1]))]
        return 'cycle', [[1, n]+v[0], [n]+v[1]+[1], v[2]+[1, n]]
    A, B = d[:r-1], dual(d)[:r-1]
    h, k = min((slacks[j], j) for j in range(r, n-r+1))
    if h >= height(n, r, A, B):
        for x in range(1, r):
            ids = tuple(range(x))+tuple(range(n-r+x, n))
            for w in orders(r):
                v = outer(d, ids, w)
                if v is not None:
                    return 'mixed', v
        raise ArithmeticError(f"false mixed bound {d}")
    for turn, z, j, X, Y in ((False, d, k, A, B), (True, dual(d), n-k, B, A)):
        widths = shape(X, Y, j, n-j)
        if sum(widths) >= h:
            tag, v = 'diagram', split(z, j, h, widths)
        elif (choice := next((c for c in star_options(X, Y, j, n-j, h) if z[j-1] > c[0]), None)):
            tag = 'detached' if choice[1] else 'marked'
            v = split(z, j, h, (), choice)
        elif j <= n-j and covered(n, z[:j], Y, h):
            tag, v = 'short', direct_left(z, j, h)
        else:
            continue
        return tag, reflected(v) if turn else v
    for turn, z, X, Y in ((False, d, A, B), (True, dual(d), B, A)):
        if not one_recipient(n, X, Y, h):
            continue
        t = r-1
        s = H(X)[-1]
        a = fixed(tuple(v-int(i < s) for i, v in enumerate(reversed(X))))
        a = [[t+1-x for x in row] for row in a]
        b = tuple(v-t+s*int(i == 0) for i, v in enumerate(z[t:]))
        v = join(a, marked_bottom(b, 0, n-r), [1]*s+[0]*(t-s))
        return 'one recipient', reflected(v) if turn else v
    return 'direct', profile(d)


def construct(scores, r):
    d = tuple(scores)
    if not landau(d) or not 2*r <= len(d) <= 30 or r not in (3, 4, 5):
        raise ValueError("use a score sequence with twice the width to 30 entries")
    branch, v = build(d, r)
    if labelled_scores(v) != d:
        raise ArithmeticError(f"incorrect {branch} profile {d}")
    return branch, v


def tested_residuals(n, r):
    emitted = set()
    for small, args in groups(n, r, Counter()):
        for other in arms(*args):
            for d in small:
                seq = d+tuple(n-1-x for x in reversed(other))
                if landau(seq):
                    emitted.add(min(seq, dual(seq)))
    return emitted


def controls(through, sample):
    for r in (3, 4, 5):
        cnt = Counter()
        for n in range(2*r, through+1):
            emitted = tested_residuals(n, r)
            for d in sequences(n):
                branch, _ = construct(d, r)
                cnt[branch] += 1
                if branch == 'direct' and min(d, dual(d)) not in emitted:
                    raise ArithmeticError(f"unlisted residual {r} {d}")
        print(f"PASS width {r}, all {sum(cnt.values())} constructions through {through}, {dict(cnt)}",
              flush=True)
    cnt = Counter()
    for n in range(max(8, through+1), sample+1):
        for d in structured(n):
            key, _ = construct(d, 4)
            cnt[key] += 1
    print(f"PASS {sum(cnt.values())} structured constructions through {sample}, {dict(cnt)}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=12)
    parser.add_argument("--sample-through", type=int, default=20)
    parser.add_argument("--width", type=int, choices=(3, 4, 5), default=4)
    parser.add_argument("scores", type=int, nargs="*")
    args = parser.parse_args()
    if args.scores:
        tag, votes = construct(args.scores, args.width)
        print(json.dumps(dict(scores=args.scores, ballots=votes, construction=tag)))
    else:
        controls(args.through, args.sample_through)
