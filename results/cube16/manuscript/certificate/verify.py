"""Both affine four-cube bounds. Requires only Python and certificate.txt."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
from typing import NamedTuple


class K(NamedTuple):
    """a + b sqrt(53), exact coefficients. Use sign() for ordering."""

    a: Q
    b: Q = Q(0)

    def __add__(x, y):
        return K(x.a + y.a, x.b + y.b)

    def __neg__(x):
        return K(-x.a, -x.b)

    def __sub__(x, y):
        return x + -y

    def __mul__(x, y):
        return K(x.a * y.a + 53 * x.b * y.b, x.a * y.b + x.b * y.a)

    def __truediv__(x, y):
        z = x * K(y.a, -y.b)
        d = y.a * y.a - 53 * y.b * y.b
        return K(z.a / d, z.b / d)

    def sign(x):
        a, b = x
        v = a if a * a > 53 * b * b else b
        return int(v > 0) - int(v < 0)


ZERO, ONE = K(Q(0)), K(Q(1))
BITS = list(product((0, 1), repeat=4))
CENTERS = [
    (
        K(Q(8, 11), Q(-1, 11)),
        K(Q(-45, 22), Q(7, 22)),
        K(Q(-13, 28), Q(3, 28)),
        K(Q(9, 28), Q(-1, 28)),
    ),
    tuple(K(Q(a, b)) for a, b in [(2, 31), (8, 31), (10, 33), (2, 33)]),
]
TARGET = [K(Q(181, 154), Q(-24, 154)), K(Q(14, 341))]
R = Q(1, 256)


def image(bit, x, neg, one):
    a, b, c, d = bit
    u, v, s, t = x
    # Conditional summation works with either integers or field elements.
    z = one - one
    return (
        (one - u - v if a else z) + (u if c else z) + (v if d else z),
        (one - s - t if b else z) + (s if c else z) + (t if d != neg else z),
    )


def area(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def inverse(cols):
    rows = [
        list(r) + [ONE if j == i else ZERO for j in range(4)]
        for i, r in enumerate(zip(*cols))
    ]
    for j in range(4):
        k = next((k for k in range(j, 4) if rows[k][j] != ZERO), None)
        if k is None:
            return
        rows[j], rows[k] = rows[k], rows[j]
        rows[j] = [z / rows[j][j] for z in rows[j]]
        for k in range(4):
            if k != j:
                rows[k] = [z - rows[k][j] * y for z, y in zip(rows[k], rows[j])]
    return list(zip(*(r[4:] for r in rows)))


def local(neg):
    x = CENTERS[neg]
    u, v, s, t = x
    assert (
        min(z.sign() for z in (*x, ONE - u - v, ONE - s - t, v - u, s + t - u - v)) > 0
    )
    assert (TARGET[neg] - K(8 * R + 16 * R * R)).sign() > 0 and 80 * R < 1
    assert (TARGET[1] - TARGET[0]).sign() > 0

    def points(y):
        return [image(bit, y, neg, ONE) for bit in BITS]

    p = points(x)
    shifted = [
        points(tuple(z + K(Q(i == j)) for i, z in enumerate(x))) for j in range(4)
    ]
    for axis in (0, 1):
        lo, hi = [[z[1 - axis] for z in p if z[axis] == c] for c in (ZERO, ONE)]
        if neg:
            assert {(a - b).sign() for a in lo for b in hi} >= {1, -1}
    if not neg:
        assert (ZERO, ZERO) in p and (ONE, ONE) in p
    gradients = set()
    tight = 0
    for i, j, k in combinations(range(16), 3):
        value = area(p[i], p[j], p[k])
        orient = ONE if value.sign() > 0 else -ONE
        gap = orient * value - TARGET[neg]
        assert gap.sign() >= 0
        if gap == ZERO:
            tight += 1
            gradients.add(
                tuple(orient * (area(y[i], y[j], y[k]) - value) for y in shifted)
            )
    assert tight == (64 if neg else 62) and len(gradients) == 9
    proved = set()
    for cols in combinations(sorted(gradients), 4):
        inv = inverse(cols)
        if inv is None:
            continue
        for j, w in enumerate(inv):
            for sign in (-ONE, ONE):
                coeff = [sign * a for a in w]
                if (
                    min(c.sign() for c in coeff) < 0
                    or (sum(coeff, ZERO) - K(Q(5))).sign() > 0
                ):
                    continue
                for i, row in enumerate(zip(*cols)):
                    assert sum((a * b for a, b in zip(coeff, row)), ZERO) == (
                        sign if i == j else ZERO
                    )
                proved.add((j, sign))
    assert len(proved) == 8
    return p


def outside(x):
    u, v, s, t = x
    # Each box is [i,i+1]/den. The simplex tests are made by visit.
    return u > v + 1 or u + v > s + t + 2


def near(x, den, neg):
    return all(
        (K(Q(i, den) + R) - z).sign() >= 0 and (z + K(R - Q(i + 1, den))).sign() >= 0
        for i, z in zip(x, CENTERS[neg])
    )


def replay(tokens, neg):
    stats = Counter()

    def visit(x, den):
        code = next(tokens)
        stats["nodes"] += 1
        if code == "+":
            for h in BITS:
                visit(tuple(2 * i + j for i, j in zip(x, h)), 2 * den)
        elif code == "X":
            assert x[0] + x[1] > den or x[2] + x[3] > den or outside(x)
            stats["outside"] += 1
        elif code == "L":
            assert near(x, den, neg)
            stats["local"] += 1
        else:
            assert len(code) == 3
            tri = [BITS[int(c, 16)] for c in code]
            assert len(set(tri)) == 3
            for offset in BITS:
                y = tuple(i + j for i, j in zip(x, offset))
                det = abs(area(*(image(b, y, neg, den) for b in tri)))
                if neg:
                    assert 341 * det < 14 * den**2
                else:
                    # 154 det / den² < 181 - 24 sqrt(53).
                    a = 181 * den**2 - 154 * det
                    assert a > 0 and a * a > 53 * (24 * den**2) ** 2
            stats["triangle"] += 1

    visit((0, 0, 0, 0), 1)
    return stats


def verify(text):
    if not __debug__:
        raise RuntimeError("Assertions required")
    tokens = iter(text.split())
    for neg in (0, 1):
        local(neg)
        print("negative" if neg else "positive", replay(tokens, neg))
    assert next(tokens, None) is None


if __name__ == "__main__":
    verify(Path(__file__).with_name("certificate.txt").read_text())
