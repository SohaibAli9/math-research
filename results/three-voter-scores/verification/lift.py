#!/usr/bin/env python3
"""Unit-profile lift at a minimum Landau slack and complementary two levels."""

import argparse
import json
from collections import Counter
from itertools import accumulate

from paths import ballots_from_intervals, dual
from search import sequences, witness
from verify import landau, labelled_scores, verify


def profile(d):
    """Use only the stronger solver, and independently check its extra hypothesis."""
    if not landau(d):
        raise ArithmeticError(f"invalid subproblem {d}")
    ballots = witness(d)
    if (ballots is None or labelled_scores(ballots) != tuple(d)
            or list(ballots[0]) != list(range(1, len(d)+1))):
        raise ArithmeticError(f"no verified anti-score ballot for {d}")
    return ballots


def join(a, b, p):
    """Join two profiles with low scores first on ballot 1.

    p is a nonincreasing list giving the numbers of cross wins of the
    first group in its first-ballot order. Candidate labels are local.
    """
    k, m = len(a[0]), len(b[0])
    if len(p) != k or any(x < 0 or x > m for x in p) or list(p) != sorted(p, reverse=True):
        raise ValueError("invalid row lengths")
    b = [[x+k for x in row] for row in b]
    w, j = [], 0
    for x, below in zip(a[0], p):
        while j < m - below:
            w.append(b[0][j])
            j += 1
        w.append(x)
    w.extend(b[0][j:])
    return [w, a[1]+b[1], b[2]+a[2]]


def lift(d):
    """One minimum-slack reduction. Neither recursive part needs size len(d)."""
    d = tuple(d)
    if not landau(d):
        raise ValueError("not a score sequence")
    n = len(d)
    if n == 1:
        return [[1], [1], [1]]
    slack = list(accumulate(s-i for i, s in enumerate(d)))
    h = min(slack[:-1])
    k = slack.index(h)+1
    if k > n-k:
        # The same minimal cut reflected has a sufficiently large right side.
        v = lift(dual(d))
        result = [[n+1-x for x in reversed(row)] for row in v]
    else:
        a = (d[0]-h,) + d[1:k]
        b = tuple(d[i]-k+int(i >= n-h) for i in range(k, n))
        result = join(profile(a), profile(b), [h]+[0]*(k-1))
    if labelled_scores(result) != d:
        raise ArithmeticError("incorrect lift")
    return result


def two_equal_levels(m, a):
    """m copies of a and m copies of 2m-1-a, for all admissible a."""
    if m < 1 or 2*a < m-1 or a >= m:
        raise ValueError("need m >= 1 and (m-1)/2 <= a < m")
    d = (a,)*m+(2*m-1-a,)*m
    t = m-1-a
    # Positive deviations a,...,1 then t,...,1. Negative magnitudes are
    # 1,...,t then 1,...,a. The two zeros are independent of these components.
    first = list(range(a+1, m)) + list(range(m+2*t+1, 2*m))
    second = list(range(m+t+1, m+2*t+1))
    sinks = first + second
    rows = ([(i, a-1, i) for i in range(a)] +
            [(a+j, a+t-1, m+j) for j in range(t)])
    ballots = ballots_from_intervals(2*m, sinks, rows)
    if labelled_scores(ballots) != d:
        raise ArithmeticError("bad staircase construction")
    return ballots


def tests(through, largest):
    count = 0
    branches = Counter()
    for m in range(2, through+1):
        for d in sequences(m):
            lift(d)
            lift_two(d, branches)
            count += 1
    print(f"PASS {count} minimum-slack lifts (m=2..{through})", flush=True)
    print(f"PASS two-step lifts, branch counts {dict(branches)}", flush=True)
    tested = 0
    for k in range(1, largest+1):
        for a in range(k//2, k):
            two_equal_levels(k, a)
            tested += 1
    print(f"PASS {tested} equal-multiplicity two-level cases (m=2..{2*largest})")


def arbitrary_two(first, second):
    """First ballot is [1,2], with whichever internal winner is requested."""
    if sorted((first, second)) != [0, 1]:
        raise ArithmeticError("invalid pair")
    return [[1, 2], [1, 2] if first else [2, 1], [2, 1]]


def pair_join(d, indices, solve):
    n = len(d)
    low, high = indices
    # Candidate high beats low inside the two-person group.
    ordered = sorted([(d[low], low, 0), (d[high]-1, high, 1)], reverse=True)
    p = [v for v, _, _ in ordered]
    labels = [i for _, i, _ in ordered]
    a = arbitrary_two(*(w for _, _, w in ordered))
    rest = [i for i in range(n) if i not in indices]
    b = tuple(d[i]-2+sum(v >= n-2-j for v in p) for j, i in enumerate(rest))
    perm = labels + rest
    v = join(a, solve(b), p)
    return [[perm[x-1]+1 for x in row] for row in v]


def lift_two(scores, branch=None):
    """Use X-rays only on subproblems of order at most n-2 (for n >= 4)."""
    d = tuple(scores)
    if not landau(d):
        raise ValueError("not a score sequence")
    n = len(d)
    if n <= 3:
        return profile(d)

    def call(key):
        if branch is not None:
            branch[key] += 1

    def solve(s):
        if len(s) > n-2:
            raise ArithmeticError("subproblem too large")
        return profile(s)

    a, b = d[0], n-1-d[-1]
    if a == 0:
        call("singleton")
        u = lift(tuple(x-1 for x in d[1:]))
        result = join([[1], [1], [1]], u, [0])
    elif b == 0:
        call("dual")
        v = lift_two(dual(d), branch)
        result = [[n+1-x for x in reversed(row)] for row in v]
    else:
        H = [0] + list(accumulate(s-i for i, s in enumerate(d)))
        h, k = min((H[i], i) for i in range(2, n-1))
        if h >= a+b:
            call("extremes")
            result = pair_join(d, (0, n-1), solve)
        elif k == 2 and k < b:
            call("bottom pair")
            result = pair_join(d, (0, 1), solve)
        elif n-k == 2 and n-k < a:
            call("top pair")
            v = pair_join(dual(d), (0, 1), solve)
            result = [[n+1-x for x in reversed(row)] for row in v]
        else:
            call("rectangle")
            width, height = min(a, n-k), min(b, k)
            if h > width*height:
                raise ArithmeticError(f"cut does not fit: {d}")
            p = [min(width, max(0, h-i*width)) for i in range(k)]
            u = tuple(d[i]-p[i] for i in range(k))
            v = tuple(d[j]-k+sum(t >= n-j for t in p) for j in range(k, n))
            result = join(solve(u), solve(v), p)
    if labelled_scores(result) != d:
        raise ArithmeticError(f"incorrect two-step lift for {d}")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=13)
    parser.add_argument("--largest-half", type=int, default=60)
    parser.add_argument("scores", type=int, nargs="*")
    args = parser.parse_args()
    if args.scores:
        d = args.scores
        b = lift_two(d)
        verify(d, b)
        print(json.dumps(dict(scores=d, ballots=b)))
    else:
        tests(args.through, args.largest_half)
