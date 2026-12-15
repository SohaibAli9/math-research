#!/usr/bin/env python3
"""Find unit profiles via the stronger binary X-ray condition.

All ranks, scores and diagonal sums inside the solver are zero based. Ballots
returned to the checker list labels 1,...,m from most to least preferred.
"""

import argparse
import json
from itertools import combinations_with_replacement
from math import comb
from random import Random

from verify import landau, verify

# OEIS A000571, offset 0. https://oeis.org/A000571/b000571.txt
COUNTS = (1, 1, 1, 2, 4, 9, 22, 59, 167, 490, 1486, 4639, 14805, 48107, 158808,
          531469, 1799659, 6157068, 21258104, 73996100, 259451116)


def sequences(m):
    """Enumerate all sorted Landau sequences, pruning by prefix and mean."""
    target = comb(m, 2)
    a = [0] * m

    def visit(i, total, lo):
        if i == m:
            if total == target:
                yield tuple(a)
            return
        least = max(lo, comb(i + 1, 2) - total)
        greatest = min(m - 1, (target - total) // (m - i))
        if i == m - 1:
            least = max(least, target - total)
        for value in range(least, greatest + 1):
            a[i] = value
            yield from visit(i + 1, total + value, value)

    return visit(0, 0, 0)


def split(scores):
    """A tight Landau cut allows independent subproblems."""
    start = total = 0
    for i, d in enumerate(scores, 1):
        total += d
        if total == comb(i, 2):
            yield start, tuple(x - start for x in scores[start:i])
            start = i


def solve_block(scores):
    """Exact cover by one cell per diagonal, row and column, or return None."""
    m = len(scores)
    ds = tuple(i + d for i, d in enumerate(scores))
    answer = [-1] * m
    mask = (1 << m) - 1

    def visit(rows, revcols, left):
        # Column c corresponds to bit m-1-c. Shifting that bit by d+1-m
        # gives the bit for row d-c on antidiagonal d.
        if not left:
            return True
        best_count = m + 1
        for i in left:
            shift = ds[i] + 1 - m
            allowed = rows & (revcols << shift if shift >= 0 else revcols >> -shift)
            count = allowed.bit_count()
            if count == 0:
                return False
            if count < best_count:
                best_count, choices, pivot = count, allowed, i
        rest = [i for i in left if i != pivot]
        while choices:
            bit = choices & -choices
            choices ^= bit
            row = bit.bit_length() - 1
            if visit(rows ^ bit, revcols ^ (1 << (m - 1 - ds[pivot] + row)), rest):
                answer[pivot] = row
                return True
        return False

    return answer if visit(mask, mask, list(range(m))) else None


def witness(scores):
    """By Karpov and Karabekyan, Proposition 2, rank small scores first."""
    rows = []
    for start, block in split(scores):
        chosen = solve_block(block)
        if chosen is None:
            return None  # Does not rule out a general unit profile.
        rows.extend(start + x for x in chosen)
    cols = [i + d - rows[i] for i, d in enumerate(scores)]
    ids = list(range(1, len(scores) + 1))
    return [ids, sorted(ids, key=lambda x: -rows[x - 1]),
            sorted(ids, key=lambda x: -cols[x - 1])]


def structured(m):
    """All sequences with at most three levels, plus cut and skew examples."""
    target = comb(m, 2)
    out = set()
    for a in range(m):
        for b in range(a, m):
            for i in range(1, m):
                for j in range(1, m - i + 1):
                    left = target - a * i - b * j
                    k = m - i - j
                    if k == 0:
                        if left != 0:
                            continue
                        c = b
                    else:
                        c, remainder = divmod(left, k)
                        if remainder or c < b or c >= m:
                            continue
                    s = (a,) * i + (b,) * j + (c,) * k
                    if landau(s):
                        out.add(s)
    transitive = tuple(range(m))
    out.add(transitive)
    # Reverse all arcs at distance >= threshold, and an isolated long arc.
    for t in range(1, m):
        out.add(tuple(sorted(i + max(m - t - i, 0) - max(i - t + 1, 0)
                             for i in range(m))))
        for j in range(t):
            d = list(transitive)
            d[j] += 1
            d[t] -= 1
            out.add(tuple(sorted(d)))
    for k in range(1, m):
        # Concatenate balanced blocks, then perturb the tight cut by one arc.
        def balanced(size):
            return [(size - 1) // 2] * ((size + 1) // 2) + [size // 2] * (size // 2)
        d = balanced(k) + [k + x for x in balanced(m - k)]
        out.add(tuple(d))
        d[0] += 1
        d[-1] -= 1
        out.add(tuple(sorted(d)))
    # Reproducible, generally nonsymmetric scores at different upset densities.
    rng = Random(261215764 + m)
    for prob in (2, 10, 25, 50):
        for _ in range(40):
            d = list(transitive)
            for i in range(m):
                for j in range(i + 1, m):
                    if rng.randrange(100) < prob:
                        d[i] += 1
                        d[j] -= 1
            out.add(tuple(sorted(d)))
    return sorted(out)


def run(upper, sample, output=None):
    total = 0
    for m in range(1, max(upper, sample) + 1):
        targets = sequences(m) if m <= upper else structured(m)
        if m <= 8:
            independent = (s for s in combinations_with_replacement(range(m), m) if landau(s))
            if list(sequences(m)) != list(independent):
                raise ArithmeticError("enumeration disagreement")
        n = 0
        for scores in targets:
            if not landau(scores):
                raise ArithmeticError(f"bad generated target {scores}")
            ballots = witness(scores)
            if ballots is None:
                raise RuntimeError(f"unresolved by X-rays: {scores}")
            verify(scores, ballots)
            if output is not None:
                print(json.dumps(dict(scores=scores, ballots=ballots),
                                 separators=(",", ":")), file=output)
            n += 1
        if m <= upper and n != COUNTS[m]:
            raise ArithmeticError(f"size {m}: expected {COUNTS[m]}, got {n}")
        total += n
        print(f"PASS m={m:2d} {'all' if m <= upper else 'structured'} {n}", flush=True)
    print(f"PASS {total} unit profiles")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", default=13, type=int, choices=range(1, 21))
    parser.add_argument("--sample-through", default=20, type=int, choices=range(0, 21))
    parser.add_argument("--write", type=argparse.FileType("w"))
    args = parser.parse_args()
    run(args.through, args.sample_through, args.write)
