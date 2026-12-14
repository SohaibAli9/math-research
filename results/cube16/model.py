"""Model for the 16 labelled vertices and the comparator."""

from fractions import Fraction as Q
from itertools import product

BITS = list(product((0, 1), repeat=4))


def axis(rank, swap, negative):
    # Return 16 linear forms x = const + u*first + v*second
    weights = [(0, 1, 0), (0, 0, 1), (1, -1, -1)]
    anchor = weights.pop(rank)
    if swap:
        weights.reverse()
    return [
        tuple(o * a + c * b + (d ^ negative) * e for a, b, e in zip(anchor, *weights))
        for o, _, c, d in BITS
    ]


def charts():
    for i in range(3):
        x = axis(i, 0, 0)
        for j in range(3):
            for swap, neg in product(range(2), repeat=2):
                y = axis(j, swap, neg)
                yield (
                    (i, j, swap, neg),
                    x,
                    [y[h ^ (12 if (h & 12) in (4, 8) else 0)] for h in range(16)],
                )


def values(forms, u, v):
    return [a + b * u + c * v for a, b, c in forms]


if __name__ == "__main__":
    import sys
    from pathlib import Path

    sys.path.insert(
        0, str(Path(__file__).resolve().parents[1] / "heilbronn-15" / "extension")
    )
    from witnesses import determinants, grid, sym

    found = []
    for tag, x, y in charts():
        pts = list(zip(values(x, Q(2, 31), Q(8, 31)), values(y, Q(2, 33), Q(10, 33))))
        if set(pts) in sym(grid(16)):
            assert min(determinants(pts)) == Q(14, 341)
            found.append(tag)
    print(found)
