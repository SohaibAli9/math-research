#!/usr/bin/env python3
"""Exact coefficient certificate for the three-function inequality in LIFTS.md."""

from collections import Counter
from itertools import product
from math import comb

from verify import check


def indices(n):
    return [(u, v) for u in range(n + 1) for v in range(n + 1 - u)]


def bilinear_power(sign):
    # The pair (u,v) records how many times the largest and the middle
    # value occur. The multiplicity of the smallest is determined by degree.
    m = Counter()
    for omitted in range(3):
        current = Counter({(0, 0, 0, 0): 1})
        pairs = [
            (i, j)
            for i, j in product(range(3), repeat=2)
            if (i + sign * j - omitted) % 3
        ]
        check(len(pairs) == 6, "six terms")
        for _ in range(6):
            new = Counter()
            for (u, v, w, x), n in current.items():
                for i, j in pairs:
                    new[u + (i == 0), v + (i == 1), w + (j == 0), x + (j == 1)] += n
            current = new
        m += current
    check(sum(m.values()) == 3 * 6**6, "sixth power")
    return [[m[a + b] for b in indices(6)] for a in indices(6)]


def expand(degree, u, v, i, j):
    # (x+y+z)^(degree*u) (x+y)^(degree*v) times a power of x.
    if j > degree * u:
        return 0
    return comb(degree * u, j) * comb(degree * (u + v) - j, i)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def certificate(sign):
    q = indices(30)
    matrix = bilinear_power(sign)
    c = [[expand(5, u, v, i, j) for u, v in indices(6)] for i, j in q]
    m = [
        sum(comb(5, u) * comb(5 - u, v) * expand(6, u, v, i, j) for u, v in indices(5))
        for i, j in q
    ]
    h = [[dot(row, b) for row in matrix] for b in c]
    zero = 0
    total = 0
    for i, a in enumerate(c):
        for j, b in enumerate(h):
            coeff = 64 * m[i] * m[j] - 27 * dot(a, b)
            check(coeff >= 0, ("negative coefficient", sign, q[i], q[j]))
            check((coeff == 0) == (sum(q[i]) <= 1 and sum(q[j]) <= 1), "zero locations")
            zero += coeff == 0
            total += coeff
    # At x=y=z=1 the sorted roots are 3,2,1. Evaluate without expanding.
    f = (3**5, 2**5, 1)
    direct = 64 * (3**6 + 2**6 + 1) ** 10 - 27 * sum(
        sum(
            f[i] * f[j]
            for i, j in product(range(3), repeat=2)
            if (i + sign * j - k) % 3
        )
        ** 6
        for k in range(3)
    )
    check(total == direct, "coefficient sum")
    print(f"PASS lift inequality sign {sign}, {len(q) ** 2} coefficients, {zero} zeros")


def run():
    check(4**4 > 6**3, "edge fourth-order remainder")
    for sign in (-1, 1):
        certificate(sign)


if __name__ == "__main__":
    run()
