"""Dyadic exact branch and bound. A chart is the product of two triangles."""

from collections import Counter
from itertools import combinations, product

from make_tree import D, bound, delta
from model import charts


def forms(x, y):
    # Determinant as a bilinear form in (1,u,v) and (1,s,t).
    unique = {}
    for i, j, k in combinations(range(16), 3):
        a, b = delta(x[j], x[i]), delta(x[k], x[i])
        c, d = delta(y[j], y[i]), delta(y[k], y[i])
        f = tuple(a[r] * d[h] - b[r] * c[h] for r, h in product(range(3), repeat=2))
        unique.setdefault(max(f, tuple(-v for v in f)), (i, j, k))
    assert (0,) * 9 not in unique
    return sorted(unique, key=lambda f: sum(map(abs, f)))


def near(u, v, a, b, den, h):
    return (
        158
        * (
            max(abs(den * u - D * a), abs(den * (u + h) - D * a))
            + max(abs(den * v - D * b), abs(den * (v + h) - D * b))
        )
        <= den * D
    )


def run(tag, x, y):
    counts = Counter()
    fs = forms(x, y)

    def visit(u, v, s, t, h, depth):
        counts["nodes"] += 1
        if u > v + h or u + 2 * v > D or s > t + h or s + 2 * t > D:
            counts["order"] += 1
            return
        for f in fs:
            if bound(f, u, v, s, t, h):
                counts["area"] += 1
                return
        if tag == (2, 2, 1, 1) and any(
            near(u, v, 2, b, d, h) and near(s, t, 2, e, a, h)
            for b, d, e, a in ((8, 31, 10, 33), (10, 33, 8, 31))
        ):
            counts["local"] += 1
            return
        if h == 1:
            print("OPEN", tag, u, v, s, t, h, flush=True)
            raise RuntimeError
        m = h // 2
        for i, j, k, l in product(range(2), repeat=4):
            visit(u + i * m, v + j * m, s + k * m, t + l * m, m, depth + 1)

    visit(0, 0, 0, 0, D, 0)
    return counts


if __name__ == "__main__":
    total = Counter()
    for tag, x, y in charts():
        c = run(tag, x, y)
        print(tag, c, flush=True)
        total.update(c)
    print(total)
