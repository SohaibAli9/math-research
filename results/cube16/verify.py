"""Standalone proof checker. Run python3 verify.py next to tree.txt."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

BITS = list(product((0, 1), repeat=4))
TARGET = Q(14, 341)  # twice the benchmark
CENTERS = [
    (Q(a, 31), Q(b, 31), Q(c, 33), Q(d, 33))
    for a, b, c, d in [(2, 8, 10, 2), (8, 2, 2, 10)]
]
CENTERS += [(y, z, u, v) for u, v, y, z in CENTERS]


def image(bit, x, negative, one=1):
    a, b, c, d = bit
    u, v, s, t = x
    return (
        a * (one - u - v) + c * u + d * v,
        b * (one - s - t) + c * s + (1 - d if negative else d) * t,
    )


def area(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def inverse_columns(cols):
    # Reduce [G | I] for a choice of four gradient columns.
    rows = [list(r) + [Q(i == j) for j in range(4)] for i, r in enumerate(zip(*cols))]
    for j in range(4):
        pivot = next((k for k in range(j, 4) if rows[k][j]), None)
        if pivot is None:
            return
        rows[j], rows[pivot] = rows[pivot], rows[j]
        rows[j] = [z / rows[j][j] for z in rows[j]]
        for k in range(4):
            if k != j:
                rows[k] = [z - rows[k][j] * y for z, y in zip(rows[k], rows[j])]
    return list(zip(*(r[4:] for r in rows)))


def local(center):
    points = [image(b, center, True) for b in BITS]
    assert all(0 <= z <= 1 for p in points for z in p)
    gradients = set()
    tight = 0
    for tri in combinations(BITS, 3):

        def f(x, tri=tri):
            return area(*(image(b, x, True) for b in tri))

        value = f(center)
        assert abs(value) >= TARGET
        if abs(value) == TARGET:
            tight += 1
            g = tuple(
                f([z + int(i == j) for i, z in enumerate(center)]) - value
                for j in range(4)
            )
            gradients.add(tuple(v if value > 0 else -v for v in g))
    assert tight == 64
    proved = set()
    for cols in combinations(sorted(gradients), 4):
        inv = inverse_columns(cols)
        if inv is None:
            continue
        for j, w in enumerate(inv):
            for sign in (-1, 1):
                coeff = [sign * a for a in w]
                if min(coeff) >= 0 and sum(coeff) <= 4:
                    assert all(
                        sum(a * b for a, b in zip(coeff, row)) == sign * int(i == j)
                        for i, row in enumerate(zip(*cols))
                    )
                    proved.add((j, sign))
    assert len(proved) == 8
    for axis in (0, 1):
        lo, hi = [[p[1 - axis] for p in points if p[axis] == z] for z in (0, 1)]
        assert min(lo) < max(hi) and min(hi) < max(lo)
    return set(points)


def replay(tokens):
    corners = list(product((0, 1), repeat=4))
    counts = Counter()

    def visit(neg, x, den):
        code = next(tokens)
        counts["nodes"] += 1
        u, v, s, t = x
        if code == "+":
            for offset in corners:
                visit(neg, tuple(2 * a + b for a, b in zip(x, offset)), 2 * den)
        elif code == "X":
            assert u + v > den or s + t > den
            counts["outside"] += 1
        elif code in ("L0", "L1", "L2", "L3"):
            assert neg
            for a, c in zip(x, CENTERS[int(code[1])]):
                assert max(abs(Q(a, den) - c), abs(Q(a + 1, den) - c)) <= Q(1, 256)
            counts["local"] += 1
        else:
            assert len(code) == 3 and len(set(code)) == 3
            tri = [BITS[int(d, 16)] for d in code]
            assert len(set(tri)) == 3
            for offset in corners:
                y = tuple(a + b for a, b in zip(x, offset))
                det = area(*(image(b, y, neg, den) for b in tri))
                assert 341 * abs(det) < 14 * den * den
            counts["triangle"] += 1

    for neg in (False, True):
        visit(neg, (0, 0, 0, 0), 1)
    assert next(tokens, None) is None
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    bench = local(CENTERS[0])
    variants = [
        {
            (abs(x - a), abs(y - b)) if not swap else (abs(y - b), abs(x - a))
            for x, y in bench
        }
        for a, b, swap in product((0, 1), repeat=3)
    ]
    for c in CENTERS[1:]:
        assert local(c) in variants
    print("Four exact centers, 64 tight triples each, all signed directions verified")
    print(replay(iter(Path(__file__).with_name("tree.txt").read_text().split())))
