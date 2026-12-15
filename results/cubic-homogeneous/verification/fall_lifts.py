#!/usr/bin/env python3
"""Independent integer-coordinate Gaussian determinants for FALL-LIFTS.md."""

from fractions import Fraction as F
from functools import cache
from itertools import product
from math import lcm

from moments import allowed, determinant, pairs
from reductions import exceptions
from verify import EXAMPLES, check, edges_of, graph6


def inverse(a):
    # Fraction-free Gauss-Jordan on a positive definite integer matrix.
    n = len(a)
    m = [row[:] + [int(i == j) for j in range(n)] for i, row in enumerate(a)]
    prev = 1
    for i, row in enumerate(m):
        pivot = row[i]
        check(pivot > 0, "positive covariance pivot")
        for j, t in enumerate(m):
            if i == j:
                continue
            x = t[i]
            for k in range(i + 1, 2 * n):
                t[k], rem = divmod(pivot * t[k] - x * row[k], prev)
                check(rem == 0, "fraction-free inverse")
        prev = pivot
    adj = [x[n:] for x in m]
    for i, row in enumerate(a):
        u = [(j, x) for j, x in enumerate(row) if x]
        for k in range(n):
            check(
                sum(x * adj[j][k] for j, x in u) == prev * (i == k),
                "inverse product",
            )
    return prev, adj


@cache
def setup(r):
    s, d, q = 3**r, 2**r, 6**r
    positions = sorted((i, j) for a, b in pairs(r, 3) for i, j in [(a, b), (b, a)])
    # Free lattice coordinates at a vertex. Record all but the last centre
    # count, then all but one count in each row in each of the three slots.
    rows = [[j for k, j in positions if k == i] for i in range(s)]
    retained = [(i, j) for i in range(s) for j in rows[i][:-1]]
    size = s - 1 + 3 * len(retained)
    count = 0
    mean = [d] * (s - 1) + [1] * (3 * len(retained))
    cross = [[0] * size for _ in range(size)]
    for i in range(s):
        for t in product(rows[i], repeat=3):
            if not allowed(t, r, True, 3):
                continue
            count += 1
            terms = [i] if i + 1 < s else []
            terms.extend(
                s - 1 + k * len(retained) + retained.index((i, j))
                for k, j in enumerate(t)
                if (i, j) in retained
            )
            for x in terms:
                for y in terms:
                    cross[x][y] += 1
    check(count == 18**r, "state count")
    den = lcm(count // q, q)
    # This is den times q times the covariance of one star.
    cov = [
        [
            cross[i][j] * (den * q // count) - x * y * (den // q)
            for j, y in enumerate(mean)
        ]
        for i, x in enumerate(mean)
    ]
    det, adj = inverse(cov)
    precision = [[F(x * den, det) for x in row] for row in adj]
    scale = lcm(*(x.denominator for row in precision for x in row))
    prec = [[int(x * scale) for x in row] for row in precision]
    # Choose the free positions of a table with prescribed row/column sums.
    seen = {0}
    tree = []
    while len(seen) < 2 * s:
        for i, j in positions:
            if (i in seen) != (j + s in seen):
                tree.append((i, j, j + s if i in seen else i))
                seen.update((i, s + j))
                break
        else:
            raise AssertionError("disconnected support")
    free = sorted(set(positions) - {(i, j) for i, j, _ in tree})
    check(len(free) == q - 2 * s + 1, "table dimension")
    return positions, retained, tree[::-1], free, F(det, den**size), scale, prec


def compatible(g, r):
    # Each free unit vector is extended to all tables by solving the margins
    # on the chosen tree. The map uses only integer additions and subtractions.
    s = 3**r
    pos, retained, tree, free, _, _, _ = setup(r)
    edges = edges_of(g)
    n = len(g)
    dim = n * (s - 1) + len(edges) * len(free)
    for k in range(dim):
        t = []
        for u in range(n):
            a = [int(k == u * (s - 1) + i) for i in range(s - 1)]
            t.append(a + [-sum(a)])
        out = {}
        z = []
        for idx, (u, v) in enumerate(edges):
            h = t[u] + t[v]
            a = {}
            for f, (i, j) in enumerate(free):
                x = int(k == n * (s - 1) + idx * len(free) + f)
                a[i, j] = x
                h[i] -= x
                h[j + s] -= x
            for i, j, leaf in tree:
                x = h[leaf]
                a[i, j] = x
                h[i] -= x
                h[j + s] -= x
            check(not any(h), "margin solution")
            out[u, v] = a
            out[v, u] = {(j, i): x for (i, j), x in a.items()}
            z.extend(a[p] for p in pos)
        y = [
            t[u][:-1] + [out[u, v][p] for v in g[u] for p in retained] for u in range(n)
        ]
        yield y, z


def quadratic(rows, weights, dest, scale):
    for i, row in enumerate(rows):
        for j, x in enumerate(row):
            if not x:
                continue
            for t, y in enumerate(weights[j]):
                if not y:
                    continue
                for k, z in enumerate(rows):
                    if z[t]:
                        dest[i][k] += scale * x * y * z[t]


def prefactor_inverse_square(g, r):
    _, _, _, _, det, scale, prec = setup(r)
    inputs, tables = zip(*compatible(g, r), strict=True)
    dim = len(inputs)
    mat = [[0] * dim for _ in range(dim)]
    for u in range(len(g)):
        quadratic([x[u] for x in inputs], prec, mat, 1)
    for i, table in enumerate(tables):
        for j, x in enumerate(table):
            if x:
                for k, b in enumerate(tables):
                    mat[i][k] -= scale * x * b[j]
    check(mat == [list(row) for row in zip(*mat)], "symmetric precision")
    p = F(determinant(mat), scale**dim)
    check(p > 0, "positive determinant")
    return (6**r) ** len(edges_of(g)) * det ** len(g) * p


def predicted(g, r):
    # Direct nonbacktracking matrix, using conjugate pairs in the Q spectrum.
    arcs = [(x, y) for x in range(len(g)) for y in g[x]]
    m = len(arcs)
    b = [[int(v == w and u != z) for w, z in arcs] for u, v in arcs]
    b2 = [[sum(row[t] * b[t][j] for t in range(m)) for j in range(m)] for row in b]

    def factor(den, linear, square=0):
        a = [
            [den * (i == j) + linear * b[i][j] + square * b2[i][j] for j in range(m)]
            for i in range(m)
        ]
        return F(determinant(a), den**m)

    one = factor(3, -1) * factor(3, 2, 1) ** 2
    if r == 1:
        return one
    check(r == 2, "second moment")
    return (
        one**2
        * factor(9, -1)
        * factor(27, 6, 1) ** 4
        * factor(9, 2, 1) ** 4
        * factor(3, -1) ** 8
    )


def run():
    gs = exceptions()
    gs["K33"] = graph6(EXAMPLES["K33"])
    for r in (1, 2):
        tested = 0
        for name, g in gs.items():
            if r == 2 and name != "F0":
                continue
            val = prefactor_inverse_square(g, r)
            check(val == predicted(g, r), ("lift prefactor", name, r, val))
            tested += 1
        print(f"PASS fall lift Gaussian determinant, moment {r}, {tested} bases")


if __name__ == "__main__":
    run()
