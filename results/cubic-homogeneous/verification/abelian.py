#!/usr/bin/env python3
"""Check the colour templates and finite witnesses for ABELIAN.md.

With --generate, print the finite certificate file on stdout instead.
"""

import sys
from fractions import Fraction
from itertools import product
from math import gcd
from pathlib import Path

from reductions import exceptions, isomorphic, realizes
from verify import check, edges_of, graph, palette, valid

A = (0, 0, 1, 1, 2, 2, 3, 3)
B = (1, 3, 2, 0, 3, 1, 0, 2)


def good(x, y, n):
    """Integer comparison for velocities 8*x/n and 8*y/n."""
    x = min(x % n, (-x) % n)
    y = min(y % n, (-y) % n)
    return (
        n <= 4 * x
        and 2 * x < n
        and 3 * n <= 16 * y <= 4 * n
        and not (4 * x == n == 4 * y)
        and not (8 * x == 3 * n == 16 * y)
    )


def has_character(p, d, m):
    # Relation d*t = m*s, with ord(s) = p. All p*d characters occur.
    for i, j in product(range(p), range(d)):
        x, y = d * i, m * i + p * j
        if good(x, y, p * d) or good(y, x, p * d):
            return True
    return False


def remaining():
    for n in range(5, 160):
        for k in range(2, (n - 1) // 2 + 1):
            if not has_character(n, 1, k):
                yield n, 1, k
    for p in range(3, 48):
        for d in range(2, p + 1):
            for m in range(p):
                order_t = d * p // gcd(p, m)
                if 3 <= order_t <= p and order_t < d * p and not has_character(p, d, m):
                    yield p, d, m


def build(p, d, m):
    """Group elements i*s+j*t, index i+p*j. B labels follow A labels."""
    n = p * d
    first, second = [], []
    for j in range(d):
        for i in range(p):
            x = i + p * j
            first.append((x, (i + 1) % p + p * j))
            y = x + p if j + 1 < d else (i + m) % p
            second.append((x + n, y + n))
    spokes = [(i, i + n) for i in range(n)]
    return graph(2 * n, first + second + spokes), (first, second, spokes)


def allowed(g, c, u, v):
    x, y = [c[w] for w in g[u] if w != v]
    if x == y:
        return {0, 1, 2, 3} - {c[u], x}
    return {x, y}


def flexible(g, c, groups):
    return [
        any(allowed(g, c, u, v) & allowed(g, c, v, u) for u, v in es) for es in groups
    ]


def generate():
    for key in remaining():
        g, groups = build(*key)
        if key in {(7, 1, 2), (7, 1, 3)}:
            print(*key, "-")
            continue
        n = len(g)
        for shift in range(n):
            h = graph(n, [((u - shift) % n, (v - shift) % n) for u, v in edges_of(g)])
            w = palette(h, 4)
            check(w is not None, key)
            c = tuple(w[(i - shift) % n] for i in range(n))
            if all(flexible(g, c, groups)):
                print(*key, "".join(map(str, c)))
                break
        else:
            raise AssertionError(key)


def verify_file():
    rows = Path(__file__).with_name("abelian-witnesses.txt").read_text().splitlines()
    pending = set(remaining())
    cyclic = sum(d == 1 for p, d, m in pending)
    jgraph = exceptions()["J"]
    for row in rows:
        p, d, m, word = row.split()
        key = (int(p), int(d), int(m))
        pending.remove(key)
        g, groups = build(*key)
        if word == "-":
            check(key in {(7, 1, 2), (7, 1, 3)} and isomorphic(g, jgraph), key)
            for es in groups:
                check(realizes(g, tuple(sorted(es[0])), "I"), (key, "subdivision"))
        else:
            c = tuple(map(int, word))
            check(valid(g, c, 4), (key, "invalid witness"))
            check(all(flexible(g, c, groups)), (key, "inflexible edge class"))
    check(not pending, pending)
    print(
        f"PASS finite cases: {cyclic} cyclic parameters and {len(rows) - cyclic} other "
        "presentations, including the two presentations of J"
    )


def check_flex_table():
    # Phases 0, 1/2, 1^- and 2^- are represented by (value, left_limit).
    # All queried cell indices are floors of h+c*x or h+c*y, |c| <= 2.
    # Thus breakpoints in x and y belong to the quarter grid. Test every
    # breakpoint and one point in each open interval between them.
    def colour(word, t, left):
        i = t.numerator // t.denominator
        if left and t.denominator == 1:
            i -= 1
        return word[i % 8]

    def at(w, v, t, step, left, spoke=False):
        c = colour(w, t, left)
        u = colour(w, t - step, left)
        z = colour(w, t + step, left) if spoke else colour(v, t, left)
        return {u, z} if u != z else {0, 1, 2, 3} - {c, u}

    for i, j in product(range(16, 32), range(12, 17)):
        x, y = Fraction(i, 8), Fraction(j, 8)
        if (x, y) in {(2, 2), (3, Fraction(3, 2))}:
            continue
        t, left, z = (0, False, 3) if x == 2 else (2, True, 1)
        check(z in at(A, B, t, x, left) & at(A, B, t + x, -x, left), ("a", x))
        z = 2 if y < 2 else 3
        check(z in at(B, A, 0, y, False) & at(B, A, y, -y, False), ("b", y))
        if y == 2:
            t, left, z = 0, False, 2
        elif x != 3:
            t, left, z = 1, True, 3
        else:
            t, left, z = Fraction(1, 2), False, 2
        check(
            z in at(A, B, t, x, left, True) & at(B, A, t, y, left, True),
            ("spoke", x, y),
        )


def check_columns():
    walks = [
        ("001 220 001 220", "33", 0),
        ("001 220 112 001 220", "102", 0),
        ("001 220 303 010 202", "322", 1),
        ("001 220 001 233 010 202", "3313", 1),
        ("001 223 010 232", "13", 1),
    ]
    for cols, labels, rotation in walks:
        w = cols.split()
        check(len(w) == len(labels) + 2, "column length")
        check(w[-2:] == [u[rotation:] + u[:rotation] for u in w[:2]], "wrap")
        for p, q, r, b in zip(w, w[1:], w[2:], labels):
            check(len(set(q)) == 2 and b not in q, ("column", q, b))
            for x, y, z in zip(p, q, r):
                check(y != x and y != z and len({x, z, b}) == 2, (x, y, z, b))
    print("PASS five column walks, including the rotated wrap")


def check_templates():
    # A shift h and its reverse may cross different cell boundaries.
    for w, v, steps in [
        (A, B, set(product((2, 3), repeat=2)) | set(product((3, 4), repeat=2))),
        (B, A, {(1, 2), (2, 1), (2, 2)}),
    ]:
        for i in range(8):
            for l, r in steps:
                neighbours = {w[(i - l) % 8], w[(i + r) % 8], v[i]}
                check(len(neighbours) == 2 and w[i] not in neighbours, (i, l, r))
    for n in range(3, 17):
        g, groups = build(n, 1, 1)
        if n == 3:
            u, v = "012", "120"
        elif n == 4:
            u, v = "3010", "2123"
        elif n % 2:
            r = (n - 3) // 2
            u, v = "01" * r + "032", "1" + "23" * r + "20"
        else:
            r = (n - 2) // 2
            u, v = "01" * r + "23", "1" + "23" * (r - 1) + "010"
        c = tuple(map(int, u + v))
        check(valid(g, c, 4), ("prism", n))
        check(flexible(g, c, groups) == [n != 3, n != 3, True], ("marks", n))
        if n >= 5:
            indices = (0, 0, 0) if n % 2 else (n - 1, 0, 1)
            for es, i in zip(groups, indices):
                v0, v1 = es[i]
                check(allowed(g, c, v0, v1) & allowed(g, c, v1, v0), (n, es[i]))
    for n in range(4, 20, 2):
        rim = [(i, (i + 1) % (2 * n)) for i in range(2 * n)]
        g = graph(2 * n, rim + [(i, i + n) for i in range(n)])
        r = (n - 2) // 2
        w = "01231032" if n == 4 else "01" * r + "20" + "1" + "23" * (r - 1) + "012"
        check(valid(g, tuple(map(int, w)), 4), ("ladder", n))
    print("PASS eight-cell transitions, prism seams, and twisted ladder seams")


if __name__ == "__main__":
    if sys.argv[1:] == ["--generate"]:
        generate()
    else:
        check_columns()
        check_flex_table()
        check_templates()
        verify_file()
