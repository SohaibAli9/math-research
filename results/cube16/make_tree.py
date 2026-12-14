"""Generate a proof tree. Only verify.py is needed to check the tree."""

from itertools import combinations, product
from pathlib import Path

D = 2**16
S = 14 * D * D
CORNERS = ((0, 0), (0, 1), (1, 0), (1, 1))


def delta(a, b):
    return tuple(i - j for i, j in zip(a, b))


def bound(f, u, v, s, t, h, denominator=341, cutoff=S):
    a, b, c, d, e, g, l, m, n = f
    # Evaluate at the four x-corners; y extrema follow by signs.
    for i, j in CORNERS:
        p = u + i * h
        q = v + j * h
        w = a * D + d * p + l * q
        r = b * D + e * p + m * q
        z = c * D + g * p + n * q
        val = w * D + r * s + z * t
        if (
            denominator * (val + h * (max(r, 0) + max(z, 0))) >= cutoff
            or denominator * (val + h * (min(r, 0) + min(z, 0))) <= -cutoff
        ):
            return False
    return True


def coords(neg):
    return [(a, c - a, d - a) for a, b, c, d in product((0, 1), repeat=4)], [
        (b, c - b, (d ^ neg) - b) for a, b, c, d in product((0, 1), repeat=4)
    ]


def candidates(x, y):
    forms = {}
    for i, j, k in combinations(range(16), 3):
        a, b = delta(x[j], x[i]), delta(x[k], x[i])
        c, d = delta(y[j], y[i]), delta(y[k], y[i])
        f = tuple(a[r] * d[h] - b[r] * c[h] for r, h in product(range(3), repeat=2))
        forms.setdefault(max(f, tuple(-v for v in f)), f"{i:x}{j:x}{k:x}")
    return sorted(forms.items(), key=lambda z: sum(map(abs, z[0])))


def refs():
    for a, b, c, d, p, q in ((2, 8, 10, 2, 31, 33), (10, 2, 2, 8, 33, 31)):
        yield a, b, c, d, p, q
        yield b, a, d, c, p, q


def run(neg):
    fs = candidates(*coords(neg))
    tree = []

    def dfs(u, v, s, t, h):
        if u + v > D or s + t > D:
            tree.append("X")
            return
        for f, tri in fs:
            if bound(f, u, v, s, t, h):
                tree.append(tri)
                return
        if neg:
            for i, (a, b, c, d, p, q) in enumerate(refs()):
                if all(
                    256 * max(abs(z * r - D * n), abs((z + h) * r - D * n)) <= D * r
                    for z, r, n in [(u, p, a), (v, p, b), (s, q, c), (t, q, d)]
                ):
                    tree.append("L" + str(i))
                    return
        if h == 1:
            raise RuntimeError((neg, u, v, s, t))
        tree.append("+")
        for a, b, c, d in product((0, h // 2), repeat=4):
            dfs(u + a, v + b, s + c, t + d, h // 2)

    dfs(0, 0, 0, 0, D)
    return tree


if __name__ == "__main__":
    data = run(0) + run(1)
    Path(__file__).with_name("tree.txt").write_text(
        "\n".join(" ".join(data[i : i + 24]) for i in range(0, len(data), 24)) + "\n"
    )
