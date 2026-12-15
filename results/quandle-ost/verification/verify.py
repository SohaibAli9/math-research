#!/usr/bin/env python3
"""Exact finite quandle and rooted orbit tree verifier, Python 3.10+, no dependencies.

Indices start at zero. By default table[a][b] = L_a(b), as in Li et al.
Use --right for an input table with table[b][a] = b * a = L_a(b).
No probabilistic hashes, graph packages, or assumptions on nilpotence.
"""

import argparse
import json
from collections import Counter
from itertools import product
from math import gcd
from pathlib import Path


def check(ok, *info):
    if not ok:
        raise AssertionError(info)


def transpose(table):
    return tuple(zip(*table, strict=True))


def validate(table, *, right=False):
    """Check all three identities, returning a normalized left-action table."""
    n = len(table)
    if n == 0 or any(len(row) != n for row in table):
        raise ValueError("expected a nonempty square table")
    if any(type(x) is not int or not 0 <= x < n for row in table for x in row):
        raise ValueError("entries must be integer labels in range(n)")
    q = tuple(map(tuple, table))
    if any(q[i][i] != i for i in range(n)):
        raise ValueError("idempotence")
    if right:
        if any(len({row[x] for row in q}) != n for x in range(n)):
            raise ValueError("right translation not bijective")
        for a, b, c in product(range(n), repeat=3):
            if q[q[a][b]][c] != q[q[a][c]][q[b][c]]:
                raise ValueError(("right self-distributivity", a, b, c))
        return transpose(q)
    if any(len(set(row)) != n for row in q):
        raise ValueError("left translation not bijective")
    for a, row in enumerate(q):
        for b, other in enumerate(q):
            image = q[row[b]]
            for c, bc in enumerate(other):
                if row[bc] != image[row[c]]:
                    raise ValueError(("left self-distributivity", a, b, c))
    return q


def orbits(q, subset=None):
    """On a subquandle, finite permutation inverses are positive powers."""
    subset = tuple(range(len(q))) if subset is None else tuple(sorted(subset))
    unseen = set(subset)
    parts = []
    while unseen:
        todo = [min(unseen)]
        unseen.remove(todo[0])
        for b in todo:
            for a in subset:
                y = q[a][b]
                if y in unseen:
                    todo.append(y)
                    unseen.remove(y)
        parts.append(tuple(sorted(todo)))
    return tuple(parts)


def node(children):
    return tuple(sorted(children))


def regular(*arities):
    tree = ()
    for arity in reversed(arities):
        tree = (tree,) * arity
    return tree


def star(n):
    return () if n == 1 else regular(n)


def height(tree):
    return 0 if not tree else 1 + max(map(height, tree))


def leaves(tree):
    return sum(map(leaves, tree)) if tree else 1


def analyze(q, subset=None):
    """Return (canonical rooted tree, tOS), assuming q is validated."""
    parts = orbits(q, subset)
    if len(parts) == 1:
        return (), len(parts[0]) == 1
    children = [analyze(q, p) for p in parts]
    return node(t for t, _ in children), all(ok for _, ok in children)


def verify(table, *, right=False):
    return analyze(validate(table, right=right))


def cycles(p, part=None):
    remaining = set(range(len(p)) if part is None else part)
    result = []
    while remaining:
        x = min(remaining)
        size = 0
        while x in remaining:
            remaining.remove(x)
            size += 1
            x = p[x]
        result.append(size)
    return tuple(sorted(result))


def signatures(q):
    """Isomorphisms preserve these point colors, including the point's orbit."""
    parts = orbits(q)
    counts = Counter(q)
    branch = {x: analyze(q, s)[0] for s in parts for x in s}
    return tuple((branch[x], counts[row],
                  tuple(sorted((x in s, len(s), cycles(row, s),
                                sum(q[a][x] == x for a in s)) for s in parts)))
                 for x, row in enumerate(q))


def isomorphism(q, r):
    """Return an exact isomorphism or None. Force products of assigned pairs."""
    if len(q) != len(r):
        return None
    n = len(q)
    cq, cr = signatures(q), signatures(r)
    if Counter(cq) != Counter(cr):
        return None
    choices = [tuple(j for j in range(n) if cr[j] == c) for c in cq]
    order = sorted(range(n), key=lambda i: len(choices[i]))

    def extend(f, used, pending):
        while pending:
            x, y = pending.pop()
            if x in f:
                if f[x] != y:
                    return None
                continue
            if y in used or cq[x] != cr[y]:
                return None
            for a, b in f.items():
                pending.append((q[a][x], r[b][y]))
                pending.append((q[x][a], r[y][b]))
            f[x] = y
            used.add(y)
        if len(f) == n:
            check(all(f[q[x][y]] == r[f[x]][f[y]] for x, y in product(range(n), repeat=2)))
            return tuple(map(f.get, range(n)))
        x = next(i for i in order if i not in f)
        for y in choices[x]:
            if y not in used:
                answer = extend(f.copy(), used.copy(), [(x, y)])
                if answer is not None:
                    return answer
        return None

    return extend({}, set(), [])


def make(points, op):
    pts = tuple(points)
    labels = {p: i for i, p in enumerate(pts)}
    check(len(labels) == len(pts))
    return tuple(tuple(labels[op(x, y)] for y in pts) for x in pts)


def trivial(n):
    return (tuple(range(n)),) * n


def shifts(sizes, *, sparse=False):
    """Dense and cyclic actions in the height-two construction of Section 6."""
    def op(x, y):
        i, j = x[0], y[0]
        move = i == (j + 1) % len(sizes) if sparse else i != j
        return (j, (y[1] + move) % sizes[j])
    return make(((i, j) for i, s in enumerate(sizes) for j in range(s)), op)


def tmn(m, n):
    return shifts((m, n))


def union(q, r):
    blocks = (q, r)
    return make(((i, j) for i, b in enumerate(blocks) for j in range(len(b))),
                lambda x, y: (x[0], blocks[x[0]][x[1]][y[1]]) if x[0] == y[0] else y)


def direct(q, r):
    return make(product(range(len(q)), range(len(r))),
                lambda x, y: (q[x[0]][y[0]], r[x[1]][y[1]]))


def affine(n, unit):
    check(gcd(unit, n) == 1)
    return make(range(n), lambda a, b: (unit * b + (1 - unit) * a) % n)


def triangular(branches):
    """Section 4 with the n first coordinates indexed by 0,...,n-1."""
    pts = ((i,) + a for i, sizes in enumerate(branches)
           for a in product(*(range(s) for s in sizes)))
    return make(pts, lambda a, b: (b[0],) + tuple(
        (b[k + 1] + a[k] - b[k]) % s for k, s in enumerate(branches[b[0]])))


def examples():
    # Examples 1, 2, 5, 8 and 13. Include m = n = 1 and both orientations.
    for n in range(1, 17):
        check(verify(trivial(n)) == (star(n), True))
        check(height(star(n)) <= 1)
        for m in range(1, 17):
            q = tmn(m, n)
            tree = node([star(m), star(n)])
            check(verify(q) == verify(transpose(q), right=True) == (tree, True))
            check(orbits(q) == (tuple(range(m)), tuple(range(m, n + m))))
            check(height(tree) <= 2 and leaves(tree) == m + n)
            check(isomorphism(q, tmn(n, m)) is not None)
    check(tmn(1, 1) == trivial(2))
    check(verify(tmn(2, 3)) != verify(tmn(4, 1)))
    # Examples 3, 4, 6, 7. Check entire orbit sets, not just sizes.
    for q, r in product([trivial(1), tmn(1, 3), tmn(2, 2), affine(3, -1), affine(8, -1)], repeat=2):
        u, d = union(q, r), direct(q, r)
        validate(u)
        validate(d)
        check(orbits(u) == orbits(q) + tuple(tuple(i + len(q) for i in p) for p in orbits(r)))
        check(set(orbits(d)) == {tuple(i * len(r) + j for i in s for j in t)
                                 for s in orbits(q) for t in orbits(r)})
        if len(orbits(r)) == 1:
            check(analyze(d)[0] == analyze(q)[0])
        if len(orbits(q)) > 1 and len(orbits(r)) > 1:
            check(analyze(u)[0] == node(analyze(q)[0] + analyze(r)[0]))
    # Examples 9 to 12, figured abstract rooted trees, including a unary vertex.
    first = node([regular(1), regular(2)])
    second = node([regular(3), node([regular(3), regular(2)])])
    glued, joined = node(first + second), node([first, second])
    check(list(map(height, (first, second, glued, joined))) == [2, 3, 3, 4])
    check(list(map(leaves, (first, second, glued, joined))) == [3, 8, 11, 11])
    check(regular(2, 2, 3) == ((regular(3), regular(3)),) * 2)
    # Section 4, with unequal branch arities, and Section 6's two constructions.
    for bs in [[(), ()], [(3,), (2,), (5,)], [(4, 2), (6, 2)],
               [(2, 2, 2), (4, 2, 2)], [(3, 3), (3, 3), (3, 3)]]:
        check(verify(triangular(bs)) == (node(regular(*b) for b in bs), True))
    for sizes in [(2, 1, 1), (2, 2, 2), (4, 3, 1, 1), (5, 4, 3, 2)]:
        q, r = shifts(sizes), shifts(sizes, sparse=True)
        check(verify(q) == verify(r) == (node(map(star, sizes)), True))
        check(isomorphism(q, r) is None)
    # Negative controls for shape, range, labels, axioms and membership.
    for bad in [(), ((0,), (1,)), ((1,),), ((False,),), ((1, 0), (0, 1)),
                ((0, 0), (0, 1)), ((0, 2, 1), (2, 1, 0), (0, 1, 2))]:
        for right in [False, True]:
            try:
                validate(transpose(bad) if right and bad and len(bad) == len(bad[0]) else bad,
                         right=right)
            except ValueError:
                continue
            raise AssertionError(bad)
    check(verify(affine(3, -1)) == ((), False))
    check(verify(union(trivial(1), affine(3, -1))) == (star(2), False))
    check(verify(affine(8, -1)) == (regular(2, 2, 2), True))
    check(verify(affine(12, -1)) == (regular(2, 2), False))
    print("PASS Examples 1 to 13, T_n and T_m,n (1 <= m,n <= 16), constructions and controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path, help="JSON square array")
    parser.add_argument("--right", action="store_true")
    parser.add_argument("--compare", type=Path, help="second table in the same convention")
    args = parser.parse_args()
    if args.table is None:
        if args.right or args.compare:
            parser.error("supply a table")
        examples()
        return
    q = validate(json.loads(args.table.read_text()), right=args.right)
    tree, tos = analyze(q)
    output = dict(order=len(q), tree=tree, tOS=tos, height=height(tree), leaves=leaves(tree))
    if args.compare:
        r = validate(json.loads(args.compare.read_text()), right=args.right)
        rt, rok = analyze(r)
        output.update(other_tOS=rok, same_tree=rt == tree, isomorphism=isomorphism(q, r))
    print(json.dumps(output))


if __name__ == "__main__":
    main()
