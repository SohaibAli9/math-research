#!/usr/bin/env python3
"""Exact tests for Lillo and Rosas, arXiv:2612.18870v1, Conjecture 6.9.

A tree is a sorted tuple of its child trees. The leaf is (). No packages needed.
Every check runs also under python -O.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import comb, factorial
from typing import TypeAlias

Tree: TypeAlias = tuple["Tree", ...]
Vector: TypeAlias = tuple[Fraction, ...]


def check(condition: bool, message: object) -> None:
    if not condition:
        raise AssertionError(message)


def node(*children: Tree) -> Tree:
    return tuple(sorted(children))


def path(n: int) -> Tree:
    if n < 1:
        raise ValueError(n)
    t = ()
    for _ in range(n - 1):
        t = (t,)
    return t


@cache
def order(t: Tree) -> int:
    return 1 + sum(map(order, t))


def trees_up_to(limit: int):
    """Generate unordered rooted trees by multisets of smaller tree shapes."""
    pool = []

    def forests(n, first):
        if not n:
            yield ()
        else:
            for i in range(first, len(pool)):
                k, t = pool[i]
                if k > n:
                    break
                for rest in forests(n - k, i):
                    yield (t,) + rest

    for n in range(1, limit + 1):
        shapes = [node(*f) for f in forests(n - 1, 0)]
        pool.extend((n, t) for t in shapes)
        yield n, shapes


@cache
def clusters(t: Tree) -> dict[tuple[int, int], int]:
    """Counts of open root clusters by (order, number of excluded children).

    The singleton state (0,1) means that even the root is excluded.
    """
    poly = {(1, 0): 1}
    for child in t:
        new = Counter()
        for (i, j), a in poly.items():
            for (k, l), b in clusters(child).items():
                new[i + k, j + l] += a * b
        poly = new
    poly[0, 1] = 1
    return dict(poly)


@cache
def root_law(t: Tree, d: int) -> Vector:
    """P(root is record at paper depth d and has a bonsai of order m), m>=1."""
    if d < 1:
        raise ValueError(d)
    f = [Fraction()] * order(t)
    for (m, b), count in clusters(t).items():
        if m:
            a = d + m - 1
            # Integral on [0,1] of p**(a-1) (1-p)**b.
            f[m - 1] += Fraction(count, a * comb(a + b, b))
    check(sum(f) == Fraction(1, d), ("record probability", d, f))
    return tuple(f)


def add_vectors(vectors, length: int) -> Vector:
    result = [Fraction()] * length
    for v in vectors:
        for i, x in enumerate(v):
            result[i] += x
    return tuple(result)


@cache
def expected(t: Tree, d: int = 1) -> Vector:
    return add_vectors([root_law(t, d)] + [expected(c, d + 1) for c in t], order(t))


def parents(t: Tree) -> list[int]:
    """Use preorder solely for numbering vertices, with parent < child."""
    out = []

    def visit(s, parent):
        v = len(out)
        out.append(parent)
        for c in s:
            visit(c, v)

    visit(t, -1)
    return out


def brute(t: Tree) -> tuple[Vector, Vector]:
    """Use each bijection. Test strict ancestors literally and delete record edges."""
    par = parents(t)
    n = len(par)
    totals, at_root = [0] * n, [0] * n
    for labels in permutations(range(1, n + 1)):
        sizes = [1] * n
        for v in range(n - 1, -1, -1):
            u = par[v]
            while u != -1 and labels[u] < labels[v]:
                u = par[u]
            if u == -1:  # no larger ancestor, so the component ends here
                totals[sizes[v] - 1] += 1
            else:
                sizes[par[v]] += sizes[v]
        at_root[sizes[0] - 1] += 1
    return (tuple(Fraction(x, factorial(n)) for x in totals),
            tuple(Fraction(x, factorial(n)) for x in at_root))


def small_tests() -> None:
    total_trees = total_labelings = 0
    known_counts = [0, 1, 1, 2, 4, 9, 20, 48]
    for n, shapes in trees_up_to(7):
        check(len(shapes) == len(set(shapes)) == known_counts[n], ("trees", n))
        vectors = set()
        for t in shapes:
            e, r = brute(t)
            check(e == expected(t), ("total", t, e, expected(t)))
            check(r == root_law(t, 1), ("root", t, r, root_law(t, 1)))
            check(sum(m * x for m, x in enumerate(e, 1)) == n, ("mass", t))
            check(e[-1] == Fraction(1, n), ("maximum", t))
            vectors.add(e)
        check(len(vectors) == len(shapes), ("unexpected collision", n))
        total_trees += len(shapes)
        total_labelings += len(shapes) * factorial(n)
        check(expected(path(n)) == tuple(Fraction(1, i) for i in range(1, n + 1)),
              ("path", n))
        check(root_law(((),) * (n - 1), 1) == (Fraction(1, n),) * n, ("star", n))
    print(f"PASS all {total_trees} rooted trees through n=7, {total_labelings} labelings")
    print("PASS root laws, total vectors, mass, paths, stars, small-tree separation")

    # Remark 6.10. The two forests agree, but adjoining a root changes the result.
    f = node(path(1), path(1), path(4), path(4))
    g = node(path(2), node((), (), ()), node(node((), ())))
    for forest in (f, g):
        check(add_vectors(map(expected, forest), 4) == (4, 1, Fraction(2, 3), Fraction(1, 2)),
              ("forest control", forest))
    check(f != g and expected(f) != expected(g), "grafting control")
    print("PASS Remark 6.10 forest equality and inequality after adjoining a root")


def join_roots(t: Tree, u: Tree) -> tuple[Tree, Tree]:
    return node(*t, u), node(*u, t)


def depths(t: Tree) -> tuple[int, ...]:
    levels = []
    for parent in parents(t):
        levels.append(1 if parent < 0 else levels[parent] + 1)
    return tuple(sorted(levels))


def forest_pair(steps: int, grafts: int) -> tuple[Tree, Tree]:
    # The outer tuple represents a forest, so (r,) is the tree B(r) alone.
    r, s = ((),), ()
    for _ in range(steps):
        r, s = node(*r, s), node(*s, r)
    for _ in range(grafts):
        r, s = (r,), (s,)
    return r, s


def three_coordinates(d: int) -> tuple[Tree, Tree]:
    a, b = forest_pair(d, d - 1)
    c, e = forest_pair(1, 0)
    return join_roots(node(node(*a, *c), node(*b, *e)),
                      node(node(*a, *e), node(*b, *c)))


def near_tests() -> None:
    for d in range(1, 5):
        t, u = three_coordinates(d)
        n = order(t)
        check(t != u and n == order(u) and depths(t) == depths(u), ("shapes", d))
        c = Fraction(factorial(d + 2)**2, factorial(2*d + 5))
        diff = tuple(a - b for a, b in zip(expected(t), expected(u)))
        want = (0,) * (d - 1) + (c, -2*c, c) + (0,) * (n - d - 2)
        check(diff == want, ("three-coordinate gap", d, diff))
        print(f"PASS n={n}, equal depth profiles, E difference {c} z^{d} (z-1)^2")
    t, u = node((), ()), path(3)
    for k in range(5):
        c = Fraction(1, (k + 2)*(k + 3))
        diff = tuple(a - b for a, b in zip(expected(t), expected(u)))
        check(diff == (2*c, -c) + (0,) * (order(t) - 2), ("two-coordinate gap", k))
        t, u = join_roots(t, u)
    print("PASS two-coordinate family, k=0..4")


def build_pair(extra: Tree = (), second: Tree | None = None) -> tuple[Tree, Tree]:
    """The forests K and optionally J in the six-branch construction."""
    leaf = ()
    q = node(leaf)
    h = node(leaf, node(q, *extra))
    s = node(leaf, *h)
    t = node(q, node(leaf, leaf, *extra))
    inputs = ((node(*s),), node(leaf, node(*h)), (node(*t),))
    input_size = 6 + sum(map(order, extra))
    check(all(sum(map(order, f)) == input_size for f in inputs), "input size")
    # Each entry is a forest. In particular, inputs[1] has TWO components.
    if second is None:
        row2, row3 = (leaf,), ()
    else:
        row2 = (node(leaf, node(*second)),)
        row3 = (node(node(leaf, *second)),)
    grid = (inputs,
            tuple((node(*row2, *f),) for f in inputs),
            tuple((node(*row3, *f),) for f in inputs))
    branches = [[], []]
    for sigma in permutations(range(3)):
        parity = sum(sigma[i] > sigma[j] for i in range(3) for j in range(i+1, 3)) % 2
        branches[parity].append(node(*(v for i in range(3) for v in grid[i][sigma[i]])))
    return node(*branches[0]), node(*branches[1])


def difference(t: Tree, u: Tree) -> dict[tuple[int, int], int]:
    return {ij: v for ij in clusters(t).keys() | clusters(u).keys()
            if (v := clusters(t).get(ij, 0) - clusters(u).get(ij, 0))}


def predicted_gap() -> dict[tuple[int, int], int]:
    """Expand x^5 y^8 (x+y-1)^4 (1+xy) without the tree recurrence."""
    result = Counter()
    for i in range(5):
        for j in range(5-i):
            for shift in range(2):
                result[5+i+shift, 8+j+shift] += (
                    comb(4, i)*comb(4-i, j)*(-1)**(4-i-j))
    return {ij: v for ij, v in result.items() if v}


def certificate() -> tuple[list[int], int, Vector]:
    t, u = build_pair()
    gap = predicted_gap()
    check(order(t) == order(u) == 67 and t != u, "seed size and nonisomorphism")
    check(difference(t, u) == gap, "polynomial gap (4)")
    check(expected(t) != expected(u), "seed negative control")
    a, b = join_roots(t, u)
    n = order(a)
    check(n == order(b) == 134, "witness size")
    check(a != b, "canonical rooted tree equality")
    check(depths(a) == depths(b), "level sizes")
    check(difference(a, b) == {(i, j+1): c for (i, j), c in gap.items()}, "final P gap")
    e, f = expected(a), expected(b)
    check(len(e) == len(f) == n and e == f, "exact equality of all coordinates")
    check(all(x > 0 for x in e), "strict positivity")
    check(sum(i*x for i, x in enumerate(e, 1)) == n, "total size")
    check(sum(e) == sum(Fraction(1, d) for d in depths(a)), "record count")
    check(e[-1] == Fraction(1, n), "whole-tree component")
    check(all((x*factorial(n)).denominator == 1 for x in e), "integer labeling totals")
    par = parents(a)
    size = [1]*n
    for v in range(n-1, 0, -1):
        size[par[v]] += size[v]
    [other_root] = [v for v in range(1, n) if size[v]*2 == n]
    check(par[other_root] == 0, "central edge")
    return par, other_root, e


def verify_files() -> None:
    import json
    from pathlib import Path
    directory = Path(__file__).resolve().parent
    par, other, values = certificate()
    raw = json.loads((directory / "witness.json").read_text(encoding="utf-8"))
    check(raw == {"parent": par, "roots": [0, other]}, "witness file")
    table = "order\texpected_count\n" + "".join(
        f"{i}\t{x}\n" for i, x in enumerate(values, 1))
    check(table == (directory / "expectations.tsv").read_text(encoding="utf-8"),
          "expectation table")
    print("PASS seed polynomial identity (4) and unequal seed expectations")
    print(f"PASS n={len(par)}, adjacent roots 0 and {other}, distinct rooted shapes")
    print(f"PASS all {len(values)} Fraction coordinates agree, total mass = {len(par)}")
    print("PASS witness.json and expectations.tsv")
    # Further family checks with different numbers and shapes of components in K.
    for extra in (((),), (path(2),), ((), ()), (node((), ()),), ((), path(2))):
        t, u = build_pair(extra)
        check(difference(t, u) == predicted_gap(), ("independence of K", extra))
        n = order(t) + order(u)
        check(n == 134 + 18*sum(map(order, extra)), ("order formula", extra))
    print("PASS polynomial gap for five nonempty choices of K, n=152,170,188")
    shifted = {(i+1, j+1): c for (i, j), c in predicted_gap().items()}
    for extra, second in (((), ()), ((), ((),)), (((),), ((), ()))):
        t, u = build_pair(extra, second)
        check(difference(t, u) == shifted, ("second construction", extra, second))
        n = 164 + 18*sum(map(order, extra)) + 12*sum(map(order, second))
        check(order(t) + order(u) == n, "second order formula")
        if n == 164:
            a, b = join_roots(t, u)
            check(a != b and expected(a) == expected(b), "164-vertex counterexample")
    print("PASS second family, polynomial gaps at n=164,176,206 and all means at n=164")


if __name__ == "__main__":
    small_tests()
    verify_files()
    near_tests()
