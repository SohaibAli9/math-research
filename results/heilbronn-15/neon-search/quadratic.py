"""Integer arithmetic for the 16-point projection over Q(sqrt(53))."""

from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
D = 308
Z = (0, 0)
ONE = (D, 0)
AREA = (181, -24)
SCALE = 10**11


def add(p, q):
    return p[0] + q[0], p[1] + q[1]


def mul(p, q):
    a, b = p
    c, d = q
    return a * c + 53 * b * d, a * d + b * c


def times(n, p):
    return n * p[0], n * p[1]


def sub(p, q):
    return add(p, times(-1, q))


def sign(p):
    a, b = p
    if not b or (a and a * a > 53 * b * b):
        return (a > 0) - (a < 0)
    return (b > 0) - (b < 0)


def absolute(p):
    return times(sign(p), p)


def points():
    # Coordinates are pairs representing (a + b sqrt(53))/308.
    x = (224, -28)
    y = (-143, 33)
    u = (714, -70)
    v = (352, -22)
    generators = [(u, Z), (Z, v), (x, y), (sub(sub(ONE, u), x), sub(sub(ONE, v), y))]
    return [
        tuple(
            tuple(
                sum(bit * g[j][r] for bit, g in zip(bits, generators)) for r in range(2)
            )
            for j in range(2)
        )
        for bits in product([0, 1], repeat=4)
    ]


def contacts():
    p = points()
    assert len(set(p)) == 16
    for pt in p:
        for x in pt:
            assert sign(x) >= 0 and sign(sub(ONE, x)) >= 0
    candidate = json.loads(
        (HERE / "n16_best_distinct_verified.json").read_text(), parse_float=Q
    )["points"]
    assert len(candidate) == 16
    matched = set()
    for a, b in candidate:
        for i, pt in enumerate(p):
            if all(
                sign(sub(absolute(sub(z, (D * t, 0))), (Q(D, 10**38), 0))) <= 0
                for z, t in zip(pt, (a, b))
            ):
                assert i not in matched
                matched.add(i)
                break
    assert len(matched) == 16
    target = times(2 * D, AREA)
    rows = []
    for i, j, k in combinations(range(16), 3):
        x, y = p[i]
        u, v = p[j]
        a, b = p[k]
        det = sub(mul(sub(u, x), sub(b, y)), mul(sub(v, y), sub(a, x)))
        gap = sign(sub(absolute(det), target))
        assert gap >= 0
        if gap == 0:
            row = [Z] * 32
            for r, s, t in [(i, j, k), (j, k, i), (k, i, j)]:
                row[2 * r] = times(sign(det), sub(p[s][1], p[t][1]))
                row[2 * r + 1] = times(sign(det), sub(p[t][0], p[s][0]))
            rows.append(row)
    assert len(rows) == 62
    for j, x in enumerate(z for pt in p for z in pt):
        if x in (Z, ONE):
            row = [Z] * 32
            row[j] = (2 * D if x == Z else -2 * D, 0)
            rows.append(row)
    print("560 determinants, 62 contacts, walls", len(rows) - 62)
    return rows


def check(rows, weights):
    assert len(weights) == 64
    mass = 0
    for i, w in enumerate(weights):
        assert len(w) == len(rows) and all(type(t) == int and t >= 0 for t in w)
        mass = max(mass, Q(sum(w[:62]), SCALE))
        err = Z
        for j, col in enumerate(zip(*rows)):
            z = Z
            for t, p in zip(w, col):
                z = add(z, times(t, p))
            if j == i // 2:
                z = sub(z, ((1 if i % 2 == 0 else -1) * 2 * D * SCALE, 0))
            err = add(err, absolute(z))
        assert sign(sub(times(1000, err), (2 * D * SCALE, 0))) <= 0
    print("mass", float(mass))
    return mass


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    rows = contacts()
    path = HERE / "quadratic-weights.json"
    if "--generate" in sys.argv:
        import numpy as np
        from scipy.optimize import linprog

        a = np.array([[(x + y * 53**0.5) / (2 * D) for x, y in row] for row in rows])
        weights = []
        for i in range(64):
            res = linprog(
                [int(j < 62) for j in range(len(rows))],
                A_eq=a.T,
                b_eq=np.eye(32)[i // 2] * (-1 if i % 2 else 1),
            )
            if not res.success:
                raise RuntimeError((i, res.message))
            weights.append(np.rint(res.x * SCALE).astype(int).tolist())
        check(rows, weights)
        path.write_text(json.dumps(weights) + "\n")
    mass = check(rows, json.loads(path.read_text()))
    radius = Q(1, 250)
    assert mass == Q("124.38093405889")
    assert 2 * mass * radius < Q(999, 1000)
    assert sign(sub(AREA, (D * (2 * radius + 2 * radius**2), 0))) > 0
    assert sign(sub((D * Q(7, 341), 0), AREA)) > 0
    print("Strict maximum within coordinate radius", radius)
