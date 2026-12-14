"""Branch on convex cells. Floats rank splits only, never decide feasibility."""

from cells import clip, P, enough, pairs_of, split, compatible
from math import gcd
import stress


def center(poly):
    from fractions import Fraction as Q

    x, y = [sum(Q(p[j], p[2]) for p in poly) / len(poly) for j in (0, 1)]
    a = x.numerator * y.denominator
    b = y.numerator * x.denominator
    c = x.denominator * y.denominator
    d = gcd(a, b, c)
    return (a // d, b // d, c // d)


def all_good(points):
    return all(enough(a, b, c) for a, b, c in pairs_of(points, 3))


def pack(ids, polys, depth=0):
    global nodes, exclusions
    nodes += 1
    if stress.excluded(ids, polys):
        exclusions += 1
        return None
    if depth > 180:
        raise RuntimeError([center(p) for p in polys])
    sample = [center(p) for p in polys]
    if all_good([P[i] for i in ids] + sample):
        return sample
    # Prefer large polygons involved in violated triples.
    votes = [0] * len(polys)
    for i, j in pairs_of(range(len(polys)), 2):
        for a in ids:
            if not enough(P[a], sample[i], sample[j]):
                votes[i] += 1
                votes[j] += 1
    for i, j, k in pairs_of(range(len(polys)), 3):
        if not enough(sample[i], sample[j], sample[k]):
            for h in (i, j, k):
                votes[h] += 1

    def weight(i):
        x, y, z = sample[i]
        return votes[i] * max(
            abs(a / c - x / z) + abs(b / c - y / z) for a, b, c in polys[i]
        )

    i = max(range(len(polys)), key=weight)
    cut = stress.isolate(ids, polys) if depth >= 15 else None
    if cut:
        i, line = cut
        halves = [clip(polys[i], line), clip(polys[i], [-x for x in line])]
    else:
        halves = split(polys[i])
    others = polys[:i] + polys[i + 1 :]
    for half in halves:
        assert len(half) >= 3
        if not all(compatible(half, q, ids) for q in others):
            continue
        if not all(
            any(enough(a, b, c) for a in half for b in q for c in r)
            for q, r in pairs_of(others, 2)
        ):
            continue
        result = pack(ids, others + [half], depth + 1)
        if result is not None:
            return result
    return None


nodes = 0
exclusions = 0
