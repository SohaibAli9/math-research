#!/usr/bin/env python3
"""Check arbitrary side forests along a positive common chain of ancestors."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
from pathlib import Path

from flint import ctx, fmpz_poly

from stream_rank import decode
from verify import forests, order, parents, record_counts, require, threshold_counts

ctx.threads = 1
X = fmpz_poly([0, 1])


@lru_cache(maxsize=16384)
def info(code):
    tree = decode(code)
    require(len(tree) == 1, code)
    f = tree[0]
    p = parents(f)
    sizes = [1] * len(p)
    depths = []
    for u in p:
        depths.append(1 if u < 0 else depths[u] + 1)
    for v in reversed(range(len(p))):
        if p[v] >= 0:
            sizes[p[v]] += sizes[v]
    return (f, tuple(Counter(depths).items()),
            tuple(Counter(len(p)-s for s in sizes).items()))


def subtract(x, y):
    result = dict(x)
    for j, c in y:
        result[j] = result.get(j, 0) - c
    return tuple(sorted((i, c) for i, c in result.items() if c))


@lru_cache(maxsize=32768)
def positive_roots(eq):
    """Integer z>0 with sum_i c_i/(z+i) = 0. The input is nonempty."""
    # If all partial sums have one sign, summation by parts gives strict sign.
    part = 0
    pos = neg = False
    for _, c in eq:
        part += c
        pos |= part > 0
        neg |= part < 0
    if not (pos and neg):
        return ()
    num = fmpz_poly()
    den = fmpz_poly([1])
    for i, c in eq:
        num = (X + i) * num + c * den
        den *= X + i
    require(not num.is_zero(), eq)
    coeffs = num.coeffs()
    if min(coeffs) >= 0 or max(coeffs) <= 0:
        return ()
    return tuple(sorted(-int(h[0]) for h, _ in num.factor()[1]
                        if h.degree() == 1 and h[1] == 1 and h[0] < 0))


def by_t(f, g, m):
    rows = [Counter() for _ in range(m + 1)]
    for (i, k), c in threshold_counts(f).items():
        rows[k][i] = c
    for (i, k), c in threshold_counts(g).items():
        rows[k][i] -= c
    return [tuple((i, c) for i, c in row.items() if c) for row in rows]


def first_at_one(rows):
    for j in range(2, len(rows)):
        row = Counter()
        for k in range(j, len(rows)):
            mult = comb(k, j)
            for i, c in rows[k]:
                row[i] += c * mult
        eq = tuple(sorted((i, c) for i, c in row.items() if c))
        if eq:
            return eq
    raise AssertionError("identical threshold polynomials")



def high_pass(high, offsets):
    """Expand high(x) in (1-x) and apply leading terms of the grafts."""
    c = Counter()
    for i, v in high:
        for j in range(i + 1):
            c[j] += v * (-1)**j * comb(i, j)
    return sum(Fraction(v, prod(d+j for d in offsets)) for j, v in c.items() if v) == 0


def graft_context(f, sides):
    for subforest in sides:
        f = (tuple(sorted(f + subforest)),)
    return f


stats = Counter()


def remaining(m, x, y, f, g, a, b, rows):
    high = next(row for row in reversed(rows) if row)
    for u in a:
        for v in b:
            if v < u:
                continue
            stats["endpoints"] += 1
            require(comb(v-1, u-1) <= 1000000, ("large endpoint case", m, x, y, u, v))
            for inner in combinations(range(1, v), u-1):
                offsets = inner + (v,)
                if not high_pass(high, offsets):
                    continue
                stats["placements"] += 1
                sizes = tuple(r-l-1 for l, r in zip((0,)+inner, offsets))
                print("checking side sizes", m, x, y, sizes, flush=True)
                require(sum(sizes) <= 15 and u <= 100, ("large context", m, x, y, sizes))
                for sides in product(*(forests(h) for h in sizes)):
                    first, second = graft_context(f, sides), graft_context(g, sides)
                    require(first != second and order(first) == order(second) == m+v,
                            (x, y, sizes))
                    left, right = record_counts(first), record_counts(second)
                    stats["full_tests"] += 1
                    require(left != right, ("record collision", first, second))
                    print("  first differing power", next(j for j in range(len(left))
                                                         if left[j] != right[j]), flush=True)
    return "screened"


def screen(m, x, y, stem, total):
    f, d1, n1 = info(x)
    g, d2, n2 = info(y)
    require(f != g and sum(c for _, c in d1) == sum(c for _, c in d2) == m and
            not set(f).intersection(g), (m, x, y))
    d, n = subtract(d1, d2), subtract(n1, n2)
    a = positive_roots(d) if d else None
    if a == ():
        return "mean"
    b = positive_roots(n) if n else None
    if b == ():
        return "sizes"
    rows = by_t(f, g, m)
    if a is None:
        a = positive_roots(first_at_one(rows))
        if not a:
            return "next_at_one"
    if b is None:
        b = positive_roots(tuple(sorted(next(row for row in rows if row))))
        if not b:
            return "next_at_zero"
    if stem:
        if stem not in a or total-m not in b:
            return "residue_only"
        a, b = (stem,), (total-m,)
    return remaining(m, x, y, f, g, a, b, rows)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", type=Path)
    args = parser.parse_args()
    count = Counter()
    seen = 0
    size = 0
    with args.pairs.open() as stream:
        for line in stream:
            m, x, y, stem, total = map(int, line.split())
            if size != m:
                if size:
                    print(f"m={size} total={seen} {dict(count)}", flush=True)
                size = m
            seen += 1
            count[screen(m, x, y, stem, total)] += 1
            if seen % 500 == 0:
                threshold_counts.cache_clear()
                order.cache_clear()
            if seen % 50000 == 0:
                print(f"processed={seen} extra={dict(stats)}", flush=True)
    print(f"m={size} total={seen} {dict(count)}", flush=True)
    print(f"PASS all {seen} supplied replacement candidates, {dict(stats)}")


if __name__ == "__main__":
    main()
