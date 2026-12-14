"""Exploratory two-chart run with the older local radius."""

from collections import Counter
from itertools import product

from scan import D, bound, forms, near


def coords(neg):
    return [(a, c - a, d - a) for a, b, c, d in product(range(2), repeat=4)], [
        (b, c - b, (d ^ neg) - b) for a, b, c, d in product(range(2), repeat=4)
    ]


def refs():
    for a, b, c, d, p, q in ((2, 8, 10, 2, 31, 33), (10, 2, 2, 8, 33, 31)):
        yield a, b, c, d, p, q
        yield b, a, d, c, p, q


def run(neg):
    x, y = coords(neg)
    fs = forms(x, y)
    stats = Counter()

    def dfs(u, v, s, t, h):
        stats["node"] += 1
        if u + v > D or s + t > D:
            stats["domain"] += 1
            return
        for f in fs:
            if bound(f, u, v, s, t, h):
                stats["triangle"] += 1
                return
        if neg and any(
            near(u, v, a, b, p, h) and near(s, t, c, d, q, h)
            for a, b, c, d, p, q in refs()
        ):
            stats["local"] += 1
            return
        if h == 1:
            raise RuntimeError((neg, u, v, s, t))
        m = h // 2
        for a, b, c, d in product((0, m), repeat=4):
            dfs(u + a, v + b, s + c, t + d, m)

    dfs(0, 0, 0, 0, D)
    print(neg, stats, flush=True)


for neg in [0, 1]:
    run(neg)
