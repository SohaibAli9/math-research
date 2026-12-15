#!/usr/bin/env python3
"""The two-colour switch obstruction in RECOLOURING.md."""

from collections import defaultdict
from itertools import combinations

from verify import check, graph, properties, valid


def crown(d):
    # For d=6 use an 11-fold lift with voltage left_label * right_label.
    mod = {3: 1, 6: 11}[d]
    edges = [
        ((a, z), (b, (z + a * b) % mod))
        for a in range(d + 2)
        for b in range(d + 2)
        if a != b
        for z in range(mod)
    ]
    left, right = defaultdict(list), defaultdict(list)
    for i, (l, r) in enumerate(edges):
        left[l].append(i)
        right[r].append(i)
    for side in (left, right):
        check(all(len(x) == d + 1 for x in side.values()), "base degree")
    # No repeated pair of left vertices in neighbourhoods rules out a 4-cycle.
    if d == 6:
        pairs = [
            tuple(sorted((edges[i][0], edges[j][0])))
            for row in right.values()
            for i, j in combinations(row, 2)
        ]
        check(len(set(pairs)) == len(pairs), "base girth")
    return edges, left, right


def position(d, i, j):
    if d == 3:
        return ((-1, 0, 1, 2), (1, -1, 2, 0), (2, 0, -1, 1), (0, 1, 2, -1))[i][j]
    delta = (j - i) % (d + 1)
    if delta <= d // 2:
        return delta - 1
    return d // 2 + (d + 1 - delta) % (d // 2)


def construct(d):
    rings, left, right = crown(d)
    n = 2 * d * len(rings)

    def idx(i, j, side):
        return 2 * d * i + 2 * j + side

    c, small, edges = [], [], []
    for i, (l, r) in enumerate(rings):
        for j in range(d):
            c.extend((r[0], l[0]))
            small.extend((j % 3, (j + 2) % 3))
            edges.append((idx(i, j, 0), idx(i, j, 1)))
            edges.append((idx(i, j, 1), idx(i, (j + 1) % d, 0)))
    mate = [-1] * n
    for side, cliques in enumerate((left, right)):
        for row in cliques.values():
            for i, j in combinations(range(d + 1), 2):
                u = idx(row[i], position(d, i, j), side)
                v = idx(row[j], position(d, j, i), side)
                check(mate[u] == mate[v] == -1, "repeated port")
                mate[u], mate[v] = v, u
                edges.append((u, v))
    g = graph(n, edges)
    check(all(len(row) == 3 for row in g), "degree")
    check(all(x >= 0 for x in mate), "unmatched")
    queue = [0]
    dist = {0: 0}
    odd = False
    for v in queue:
        for u in g[v]:
            if u not in dist:
                dist[u] = 1 + dist[v]
                queue.append(u)
            elif dist[u] == dist[v]:
                odd = True
    check(odd and len(queue) == n, "nonbipartite and connected")
    check(
        valid(g, c, d + 2) and len(set(c)) == d + 2 and valid(g, small, 3),
        "two solutions",
    )
    for i in range(len(rings)):
        for side in range(2):
            fibre = [idx(i, j, side) for j in range(d)]
            signals = [c[mate[x]] for x in fibre]
            check(
                len(set(signals)) == d and c[fibre[0]] not in signals,
                "distinct signals",
            )
            for x in fibre:
                check(sum(c[v] == c[mate[x]] for v in g[x]) == 1, "singleton")
    return g, c, small


def run():
    for d in (3, 6):
        g, c, small = construct(d)
        if d == 3:
            check(properties(g)["bridgeless"], "bridge")
        print(
            f"PASS d={d} order={len(g)} initial={len(set(c))} alternative={len(set(small))}"
        )


if __name__ == "__main__":
    run()
