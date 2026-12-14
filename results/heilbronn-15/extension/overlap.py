"""Continuous reinsertion, closed constraints. No approximate rejection tests."""

import sys
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, gcd

import local
from witnesses import grid

P = [(int(x * 31), int(y * 33), 1) for x, y in grid(16)]
BOX = ((0, 0, 1), (31, 0, 1), (31, 33, 1), (0, 33, 1))


def clip(poly, line):
    a, b, c = line
    vals = [a * x + b * y + c * z for x, y, z in poly]
    if min(vals) >= 0:
        return poly
    if max(vals) < 0:
        return ()
    out = []
    for i, (p, v) in enumerate(zip(poly, vals)):
        u = vals[i - 1]
        if u * v < 0:
            t = tuple(abs(u) * x + abs(v) * y for x, y in zip(p, poly[i - 1]))
            g = gcd(*t)
            out.append(tuple(x // g for x in t))
        if v >= 0:
            out.append(p)
    return tuple(dict.fromkeys(out))


def fits(p, q, r):
    x, y, z = p
    u, v, w = q
    a, b, c = r
    return (
        abs(x * (v * c - b * w) + y * (a * w - u * c) + z * (u * b - a * v))
        >= 42 * z * w * c
    )


@lru_cache(maxsize=40000)
def cells(ids):
    if len(ids) < 2:
        return (BOX,)
    polys = cells(ids[:-1])
    u, v, _ = P[ids[-1]]
    for i in ids[:-1]:
        x, y, _ = P[i]
        lines = [(s * (y - v), s * (u - x), s * (x * v - y * u) - 42) for s in (-1, 1)]
        polys = tuple(q for poly in polys for line in lines if (q := clip(poly, line)))
    return polys


@lru_cache(maxsize=100000)
def size(poly):
    widths = []
    for i in (0, 1):
        a = [Q(p[i], p[2]) for p in poly]
        widths.append((max(a) - min(a), i, (max(a) + min(a)) / 2))
    return max(widths)


def halves(poly):
    w, i, x = size(poly)
    assert w > 0
    line = (
        x.denominator if i == 0 else 0,
        x.denominator if i == 1 else 0,
        -x.numerator,
    )
    return clip(poly, line), clip(poly, tuple(-v for v in line))


def close(poly, i):
    a, b, _ = P[i]
    return all(
        158 * abs(x - a * z) <= 31 * z and 158 * abs(y - b * z) <= 33 * z
        for x, y, z in poly
    )


def products(ids):
    target = 16 - len(ids)

    def pair(p, q):
        return all(any(fits(P[i], a, b) for a in p for b in q) for i in ids)

    def triple(p, q, r):
        return any(fits(a, b, c) for a in p for b in q for c in r)

    pool = list(cells(ids))
    unit = []
    while pool:
        p = pool.pop()
        if pair(p, p):
            pool.extend(halves(p))
        else:
            unit.append(p)
    links = [{j for j in range(i) if pair(p, unit[j])} for i, p in enumerate(unit)]

    def visit(taken, choices):
        if len(taken) == target:
            yield tuple(unit[j] for j in taken)
            return
        while len(taken) + len(choices) >= target:
            i = max(choices)
            choices.remove(i)
            if all(
                triple(unit[i], unit[j], unit[k]) for j, k in combinations(taken, 2)
            ):
                yield from visit(taken + [i], choices & links[i])

    return visit([], set(range(len(unit)))), pair, triple


def check(ids):
    missing = set(range(16)) - set(ids)
    groups, pair, triple = products(ids)
    nodes = local_count = 0

    def exclude(polys, depth):
        nonlocal nodes, local_count
        nodes += 1
        if depth > 150 or nodes > 100000:
            raise RuntimeError(
                (
                    ids,
                    nodes,
                    depth,
                    [
                        (round(p[0][0] / p[0][2], 5), round(p[0][1] / p[0][2], 5))
                        for p in polys
                    ],
                )
            )
        used = set()
        wide = []
        for i, p in enumerate(polys):
            for j in missing:
                if close(p, j):
                    used.add(j)
                    break
            else:
                wide.append(i)
        if len(used) == len(missing):
            local_count += 1
            return
        idx = max(
            range(len(polys)), key=lambda i: size(polys[i])[0] * (2 if i in wide else 1)
        )
        if size(polys[idx])[0] == 0:
            idx = max(range(len(polys)), key=lambda i: size(polys[i])[0])
        others = polys[:idx] + polys[idx + 1 :]
        for p in halves(polys[idx]):
            if all(pair(p, q) for q in others) and all(
                triple(p, q, r) for q, r in combinations(others, 2)
            ):
                exclude(others + (p,), depth + 1)

    for group in groups:
        exclude(group, 0)
    assert local_count > 0
    return nodes, local_count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    local.solve(16)
    for m in range(1, int(sys.argv[1]) + 1):
        total = nodes = matched = 0
        for ids in combinations(range(16), 16 - m):
            a, b = check(ids)
            total += 1
            nodes += a
            matched += b
        assert total == comb(16, m)
        print(m, total, nodes, matched, flush=True)
