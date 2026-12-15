#!/usr/bin/env python3
"""Small, direct controls against two proposed ways to construct solutions."""

from itertools import product

from verify import check, edges_of, graph6, palette, properties, valid


def all_proper(g, k):
    # Fix the colours of one edge to 0 and 1 by symmetry.
    a, b = edges_of(g)[0]
    rest = [v for v in range(len(g)) if v not in (a, b)]
    edges = edges_of(g)
    c = [-1] * len(g)
    c[a], c[b] = 0, 1
    for word in product(range(k), repeat=len(rest)):
        for v, x in zip(rest, word):
            c[v] = x
        if all(c[x] != c[y] for x, y in edges):
            yield tuple(c)


def obstruction(g):
    best = len(g) + 1
    choices = []
    for c in all_proper(g, 3):
        m = sum(len({c[t] for t in row}) == 1 for row in g)
        if m < best:
            best = m
            choices = []
        if m == best:
            choices.append(c)
    check(choices and best > 0 and palette(g, 4) is not None, "nonvacuity")
    for p in choices:
        for c in product(*[(x, 3) for x in p]):
            check(not valid(g, c, 4), "one-step repair")
    return best, len(choices)


def projections(g):
    # Every bipartition of the four palette names into two pairs.
    possible = set()
    for c in all_proper(g, 4):
        if not valid(g, c, 4):
            continue
        for b in (1, 2, 3):
            bits = [x in (0, b) for x in c]
            crossing = [sum(bits[u] != bits[v] for u in row) for v, row in enumerate(g)]
            check(min(crossing) >= 1, "monochrome closed neighbourhood")
            possible.add((min(crossing), max(crossing)))
    return possible


def run():
    for s, k in [("G?zTb_", 2), ("K?ABApok?[P_", 1)]:
        g = graph6(s)
        p = properties(g)
        check(p["connected"] and p["bridgeless"] and p["cubic"], p)
        minimum, number = obstruction(g)
        check(minimum == k, "minimum")
        print(
            f"PASS one-step repair obstruction, order {len(g)}, minimum defects {minimum}, {number} optimal colourings after fixing one edge"
        )
    g = graph6("ICOf@pSb?")
    p = properties(g)
    check(p["connected"] and p["bridgeless"] and p["cubic"], p)
    check(projections(g) == {(1, 3)}, "binary projections")
    print(
        "PASS order-10 obstruction to uniform crossing bounds on binary palette projections"
    )


if __name__ == "__main__":
    run()
