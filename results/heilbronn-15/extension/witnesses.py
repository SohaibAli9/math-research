"""Reconstruct the two benchmark sets and compare them up to square symmetries."""

import json
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
TARGET = {15: Q(31, 1485), 16: Q(7, 341)}


def grid(n):
    if n == 15:
        d = json.loads((BASE / "evolution/rational.json").read_text())
        return [(Q(x, 45), Q(y, 33)) for x, y in d["points"]]
    d = json.loads((BASE / "inputs/config_n16.json").read_text(), parse_float=Q)
    return [(Q(round(31 * x), 31), Q(round(33 * y), 33)) for x, y in d["points"]]


def sym(p):
    for flip, a, b in product((0, 1), repeat=3):
        yield {
            (abs(x - a), abs(y - b)) if not flip else (abs(y - b), abs(x - a))
            for x, y in p
        }


def determinants(p):
    return [
        abs((u - x) * (j - y) - (v - y) * (i - x))
        for (x, y), (u, v), (i, j) in combinations(p, 3)
    ]


def cube(n):
    p = [
        (2 * a + c + 5 * d, 1 + 2 * b + 4 * c - d)
        for a, b, c, d in product((0, 1), repeat=4)
    ]
    if n == 15:
        p.remove((0, 3))
    ds = determinants(p)
    assert min(ds) == 2 and gcd(*ds) == 1

    def projection(u, v):
        t = [u * y - v * x for x, y in p]
        return [Q(z - min(t), max(t) - min(t)) for z in t]

    return list(zip(projection(5, -1), projection(*((1, 4) if n == 16 else (-1, -6)))))


def check():
    for n in (15, 16):
        p = grid(n)
        d = determinants(p)
        assert len(set(p)) == n and min(d) / 2 == TARGET[n]
        assert set(cube(n)) in sym(p)
        print(n, min(d) / 2, d.count(min(d)))


if __name__ == "__main__":
    check()
