"""Produce a candidate tree. Rounding here is irrelevant to the exact checker."""

from itertools import product
from math import sqrt
from pathlib import Path

from make_tree import D, bound, candidates, coords

s = sqrt(53)
x, y = (224 - 28 * s) / 308, (-143 + 33 * s) / 308
a, b = 1 - x - (714 - 70 * s) / 308, 1 - y - (352 - 22 * s) / 308
refs = [(x, a, y, b), (a, x, b, y), (y, b, x, a), (b, y, a, x)]
fs = candidates(*coords(0))
tree = []


def dfs(pt, h):
    u, v, s, t = pt
    if u + v > D or s + t > D:
        tree.append("X")
        return
    for f, tri in fs:
        if bound(f, *pt, h, 100000, 4076 * D * D):
            tree.append(tri)
            return
    if any(
        max(max(abs(i / D - j), abs((i + h) / D - j)) for i, j in zip(pt, ref))
        < 1 / 510
        for ref in refs
    ):
        tree.append("L")
        return
    if h == 1:
        raise RuntimeError(pt)
    tree.append("+")
    for offset in product((0, h // 2), repeat=4):
        dfs(tuple(i + j for i, j in zip(pt, offset)), h // 2)


if __name__ == "__main__":
    dfs((0, 0, 0, 0), D)
    Path(__file__).with_name("corner.txt").write_text(
        "\n".join(" ".join(tree[i : i + 24]) for i in range(0, len(tree), 24)) + "\n"
    )
