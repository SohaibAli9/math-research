#!/usr/bin/env python3
"""Finish the common-stem test using rational identities in the total order."""
from argparse import ArgumentParser
from collections import Counter
from math import prod
from pathlib import Path

from flint import ctx, fmpz_poly

from stream_rank import decode
from verify import encode, order, parents, require, threshold_counts
from structural import subtree_sizes

ctx.threads = 1


def depths(f):
    result = []
    for p in parents(f):
        result.append(1 if p < 0 else result[p] + 1)
    return result


def difference(a, b):
    c = Counter(a)
    c.subtract(b)
    return {i: z for i, z in c.items() if z}


def equations(f, g, m):
    # Each dict represents sum_{r} c_r/(N-r). All r <= m < N.
    yield "mean", difference((m-d for d in depths(f)), (m-d for d in depths(g)))
    yield "one", difference(subtree_sizes(f), subtree_sizes(g))
    ff, gg = threshold_counts(f), threshold_counts(g)
    for k in range(m + 1):
        a = {m-i: x for (i, j), x in ff.items() if j == k}
        b = {m-i: x for (i, j), x in gg.items() if j == k}
        yield "full", difference(a, b)


def clear(eq, n):
    d = prod(n - r for r in eq)
    return sum(c * (d // (n - r)) for r, c in eq.items())


def integral_roots(eq, m):
    z = fmpz_poly([0, 1])
    d = prod((z - r for r in eq), start=fmpz_poly([1]))
    p = sum((c * (d // (z - r)) for r, c in eq.items()), start=fmpz_poly())
    require(not p.is_zero(), eq)
    roots = set()
    for factor, _ in p.factor()[1]:
        if factor.degree() == 1 and factor[1] == 1:
            n = -int(factor[0])
            if n > m:
                require(clear(eq, n) == 0, (eq, n))
                roots.add(n)
    return roots


def screen(f, g, m, n):
    require(f != g and order(f) == order(g) == m and (n == 0 or n > m),
            (f, g, m, n))
    candidates = {n} if n else None
    for reason, eq in equations(f, g, m):
        if not eq:
            continue
        if candidates is None:
            candidates = integral_roots(eq, m)
        else:
            candidates = {z for z in candidates if not clear(eq, z)}
        if not candidates:
            return reason
    raise AssertionError(("record collision", encode(f), encode(g), candidates))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("candidates", type=Path)
    args = parser.parse_args()
    total = any_order = 0
    removed = Counter()
    with args.candidates.open() as candidates:
        for line in candidates:
            m, a, b, n = map(int, line.split())
            total += 1
            any_order += n == 0
            x, y = decode(a), decode(b)
            require(len(x) == len(y) == 1, (a, b))
            removed[screen(x[0], y[0], m, n)] += 1
            if total % 1000 == 0:
                threshold_counts.cache_clear()
                order.cache_clear()
    print(f"PASS common stems candidates={total} symbolic={any_order} "
          f"eliminated={dict(sorted(removed.items()))}")


if __name__ == "__main__":
    main()
