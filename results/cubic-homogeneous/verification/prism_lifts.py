#!/usr/bin/env python3
"""Cyclic lifts of the two-port prism, with equal exterior labels."""

from itertools import pairwise, product
from math import gcd
from pathlib import Path

from cyclic import prime
from verify import check

# Vertex order a,b,c,x,y,z. The last two edges have shifts X,Y,
# and the first has shift Z. In the triangular region X moves onto ax.
EDGES = ((0, 1), (0, 2), (1, 2), (0, 3), (1, 4), (2, 5), (3, 5), (4, 5))
ROOT = Path(__file__).parent


def labels(word):
    check(set(word) <= set("0123") and len(word) % 6 == 0, "word")
    return [word[i : i + 6] for i in range(0, len(word), 6)]


def test(rows, X, Y, Z, moved=False):
    n = len(rows)
    adj = [["" for _ in range(6)] for _ in range(n)]
    shifts = [Z, 0, 0, X if moved else 0, 0, 0, 0 if moved else X, Y]
    for (u, v), d in zip(EDGES, shifts, strict=True):
        for i in range(n):
            j = (i + d) % n
            adj[i][u] += rows[j][v]
            adj[j][v] += rows[i][u]
    for i, word in enumerate(rows):
        for j, c in enumerate(word):
            t = adj[i][j]
            if j in (3, 4):
                t += "0"
                check(c in "12", ("port list", i, j))
            check(
                len(t) == 3 and c not in t and len(set(t)) == 2, ("star", X, Y, Z, i, j)
            )


def cellwise(word):
    m = len(word) // 6
    return ["".join(word[j * m + i] for j in range(6)) for i in range(m)]


def regions():
    # Keep X=Y simultaneous on the first word. The only other offset is Z.
    for a, b in product((0, 1), (1, 2)):
        test(cellwise("231231323112112000"), a, a, b)
    # Here X has been moved onto ax. The fractional part of 6Z is at
    # least that of 6X, so the pair of roundings (2,3) cannot occur.
    for x, z in [(1, 3), (1, 4), (2, 4)]:
        test(cellwise("200133320013033301111222111221302110"), x, 0, z, True)
    print("PASS prism regions, 4 rectangular and 3 triangular choices")


def strips():
    bounds = {}
    for line in (ROOT / "prism-strips.txt").read_text().splitlines():
        t, a, b, m, w, z = line.split()
        t, a, b, m = map(int, (t, a, b, m))
        q = labels(w), labels(z)
        check(t in (0, 1) and a > 0 and max(a, abs(b)) <= m, "strip data")
        check([len(p) for p in q] == [m, m + 1], "strip lengths")
        # Every possible consecutive triple. Only adjacent words can
        # affect the middle word, as all shifts have magnitude at most m.
        for u, v, h in product(q, repeat=3):
            test(u + v + h, a, t * a, b)
        bounds[t, a, b] = m * (m - 1)
    check(len(bounds) == 19, "strip count")
    for j in (-1, 0, 1):
        check(bounds[1, 1, j] == 2, "equal shifts")
    print("PASS 19 pairs of strips, all 152 concatenation tests")
    return {(a, b): k for (t, a, b), k in bounds.items() if not t}


def region(x, z, p):
    return p <= 6 * x <= 2 * p and 3 * p <= 6 * z <= 4 * p and 3 * (z - x) >= p


def thick(a, b):
    # Every multiple within radius 1/1024 of the sample must work.
    n = 1024
    for j in range(n):
        x, z = a * j % n, b * j % n
        if (
            6 * (x - a) >= n
            and 3 * (x + a) <= n
            and 2 * (z - abs(b)) >= n
            and 3 * (z + abs(b)) <= 2 * n
            and 3 * (z - x - abs(b - a)) >= n
        ):
            return True
    return False


def directions(bound):
    weights = (9, 17, 25, 32, 38, 43, 47, 49, 50, 49, 47, 43, 38, 32, 25, 17, 9)
    r0 = sum(x * x for x in weights)
    r1 = sum(x * y for x, y in pairwise(weights))
    check(68 * r0 - 4000 * (r0 - r1) == 159392, "positive mean")
    # 2 - 2 cos(pi/12) = 2 - sqrt(2+sqrt(3)) > 68/1000.
    z = 1932**2 - 2 * 1000**2
    check(z > 0 and z * z > 3 * 1000**4, "threshold")
    covered = 0
    missing = set()
    for a, b in product(range(1, 18), range(-17, 18)):
        if gcd(a, b) != 1:
            continue
        if thick(a, b):
            covered += 1
        else:
            missing.add((a, b))
    check(missing == set(bound) and max(bound.values()) <= 512, "direction list")
    print(f"PASS {covered} prism directions by intervals, {len(missing)} by strips")


def small(bound):
    cases = {(7, 1, y, z) for y in range(2, 7) for z in range(7)}
    total = 0
    hit = 0
    bystrip = 0
    for p in range(2, 512):
        if not prime(p):
            continue
        slopes = {
            b * pow(a, -1, p) % p for (a, b), m in bound.items() if p >= m and a % p
        }
        for z in range(p):
            total += 1
            if any(region(x, x * z % p, p) for x in range(1, p)):
                hit += 1
            elif z in slopes:
                bystrip += 1
            else:
                cases.add((p, 1, 0, z))
    check(len(cases) == 199, "small case count")
    print(f"PASS {total} small slopes, {hit} by region, {bystrip} by strips")
    for line in (ROOT / "prism-witnesses.txt").read_text().splitlines():
        p, x, y, z, w = line.split()
        q = tuple(map(int, (p, x, y, z)))
        check(q in cases and len(w) == 6 * q[0], ("small witness", q))
        test(labels(w), *q[1:])
        cases.remove(q)
    check(not cases, ("missing", len(cases)))
    print("PASS all 199 direct prism witnesses")


def run():
    regions()
    bound = strips()
    directions(bound)
    small(bound)


if __name__ == "__main__":
    run()
