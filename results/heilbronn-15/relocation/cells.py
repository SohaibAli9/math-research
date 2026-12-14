"""All coordinates in homogeneous integers with positive last coordinate."""

from itertools import combinations as pairs_of
from math import gcd
from fractions import Fraction as Q
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
P = [
    (*p, 1)
    for p in json.loads((ROOT / "evolution/rational.json").read_text())["points"]
]
BOX = [(0, 0, 1), (45, 0, 1), (45, 33, 1), (0, 33, 1)]


def det(a, b, c):
    x, y, z = a
    u, v, w = b
    i, j, k = c
    return x * (v * k - w * j) + y * (w * i - u * k) + z * (u * j - v * i)


def enough(a, b, c):
    return abs(det(a, b, c)) > 62 * a[2] * b[2] * c[2]


def anchors(k):
    for ids in pairs_of(range(15), k):
        if all(enough(P[i], P[j], P[t]) for i, j, t in pairs_of(ids, 3)):
            yield ids


def clip(poly, line):
    a, b, c = line
    values = [a * x + b * y + c * z for x, y, z in poly]
    if max(values) <= 0:
        return []
    out = []
    for i, (p, v) in enumerate(zip(poly, values)):
        q, u = poly[i - 1], values[i - 1]
        if v * u < 0:
            t = tuple(abs(u) * x + abs(v) * y for x, y in zip(p, q))
            g = gcd(*t)
            out.append(tuple(x // g for x in t))
        if v >= 0:
            out.append(p)
    return out


def cells(ids):
    polys = [BOX]
    for i, j in pairs_of(ids, 2):
        x, y, _ = P[i]
        u, v, _ = P[j]
        lines = [(s * (y - v), s * (u - x), s * (x * v - y * u) - 62) for s in (-1, 1)]
        polys = [q for poly in polys for line in lines if (q := clip(poly, line))]
    return polys


def compatible(p, q, ids):
    return all(any(enough(P[i], a, b) for a in p for b in q) for i in ids)


def split(poly):
    axis = max(
        range(2),
        key=lambda d: (
            max(Q(p[d], p[2]) for p in poly) - min(Q(p[d], p[2]) for p in poly)
        ),
    )
    low = min(poly, key=lambda p: Q(p[axis], p[2]))
    high = max(poly, key=lambda p: Q(p[axis], p[2]))
    a = 2 * low[2] * high[2]
    c = -(low[axis] * high[2] + high[axis] * low[2])
    line = (a, 0, c) if axis == 0 else (0, a, c)
    assert a > 0 and high[axis] * low[2] > low[axis] * high[2]
    return clip(poly, line), clip(poly, tuple(-v for v in line))


def unit_polys(ids):
    pending = cells(ids)
    while pending:
        p = pending.pop()
        if compatible(p, p, ids):
            pending.extend(split(p))
        else:
            yield p


def groups(ids, n):
    polys = list(unit_polys(ids))
    links = [
        {j for j in range(i) if compatible(p, polys[j], ids)}
        for i, p in enumerate(polys)
    ]

    def visit(selected, choices):
        if len(selected) == n:
            yield [polys[i] for i in selected]
            return
        while len(choices) + len(selected) >= n:
            i = max(choices)
            choices.remove(i)
            if all(
                any(
                    enough(a, b, c)
                    for a in polys[i]
                    for b in polys[j]
                    for c in polys[k]
                )
                for j, k in pairs_of(selected, 2)
            ):
                yield from visit(selected + [i], choices & links[i])

    yield from visit([], set(range(len(polys))))
