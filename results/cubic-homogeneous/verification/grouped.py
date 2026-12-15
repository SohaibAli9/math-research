#!/usr/bin/env python3
"""Construct four-colourings for the independent-set family in MATCHING.md.

The input to colour_from_set is the adjacency tuple used by verify.py and
an independent set whose deletion leaves edges and claws. The connected
case is handled directly. No SAT package or exhaustive palette search.
"""

from itertools import product
from random import Random

from verify import check, graph, valid


def path(adj, start, end, *, avoid=None, used=()):
    """One augmenting path. Edges in used are available only in reverse."""
    blocked = {(v, e) for v, e, _ in used}
    pred = {start: None}
    queue = [start]
    for v in queue:
        if v == end:
            break
        for e, w in adj[v]:
            if (v, e) in blocked or w == avoid or w in pred:
                continue
            pred[w] = (v, e)
            queue.append(w)
    check(end in pred, "no augmenting path")
    arcs = []
    v = end
    while v != start:
        u, e = pred[v]
        arcs.append((u, e, v))
        v = u
    return arcs[::-1]


def through(adj, start, end):
    """Cycle through two vertices of a bridgeless cubic multigraph."""
    p = path(adj, start, end)
    q = path(adj, start, end, used=p)
    # Cancel reversals. The remaining flow has value two. A cubic internal
    # vertex of this flow has at most one incoming and one outgoing edge.
    arcs = {}
    for u, e, v in p + q:
        if e in arcs:
            check(arcs.pop(e) == (v, u), "wrong cancellation")
        else:
            arcs[e] = (u, v)
    both = [[] for _ in adj]
    for e, (u, v) in arcs.items():
        both[u].append((e, v))
        both[v].append((e, u))
    route = []
    prev, u = None, start
    while True:
        check(len(both[u]) == 2, "wrong flow degree")
        e, v = next((e, w) for e, w in both[u] if e != prev)
        route.append((u, e, v))
        if v == start:
            break
        prev, u = e, v
    check(any(w == end for u, e, w in route), "missing vertex")
    return route


def first_bad_cycle(adj, edge_group):
    """Fundamental cycles suffice to test bipartiteness and group parity."""
    # The low bit records length parity, the others group parities.
    potentials = [None] * len(adj)
    signs = [0] * len(adj)
    tree = [[] for _ in adj]
    for r in range(len(adj)):
        if potentials[r] is not None:
            continue
        queue = [r]
        potentials[r] = 0
        signs[r] = 1
        for v in queue:
            for e, w in adj[v]:
                target = potentials[v] ^ 1 ^ (2 << edge_group[e])
                if potentials[w] is None:
                    potentials[w] = target
                    signs[w] = -signs[v]
                    tree[v].append((e, w))
                    tree[w].append((e, v))
                    queue.append(w)
                elif potentials[w] != target:
                    cycle = [(v, e, w)] + path(tree, w, v)
                    if len(cycle) % 2 == 0:
                        bad_group = ((potentials[w] ^ target) >> 1).bit_length() - 1
                        i = next(
                            i
                            for i, (_, f, _) in enumerate(cycle)
                            if edge_group[f] == bad_group
                        )
                        cycle = cycle[i:] + cycle[:i]
                    return cycle, None
    return None, signs


def solve_grouped(n, edges, groups):
    """Solve the connected incidence system on edges and groups."""
    adj = [[] for _ in range(n)]
    eq = [{} for _ in range(n)]
    edge_group = [-1] * len(edges)
    at = [[] for _ in edges]
    for e, (u, v) in enumerate(edges):
        check(0 <= u < n and 0 <= v < n and u != v, "bad edge")
        for a, b in ((u, v), (v, u)):
            adj[a].append((e, b))
            eq[a][e] = 1
            at[e].append(a)
    check(all(len(row) == 3 for row in adj), "D must be cubic")
    for j, group in enumerate(groups):
        check(len(group) in (2, 3), "bad group size")
        row = {}
        for i, e in enumerate(group):
            check(0 <= e < len(edges) and edge_group[e] == -1, "bad partition")
            row[e] = -1 if len(group) == 2 and i else 1
            edge_group[e] = j
            at[e].append(n + j)
        eq.append(row)
    check(-1 not in edge_group, "missing group")

    def values(x):
        return [sum(c * x[e] for e, c in row.items()) % 3 for row in eq]

    if n <= 4:
        return next(x for x in product(range(3), repeat=len(edges)) if all(values(x)))

    cycle, signs = first_bad_cycle(adj, edge_group)
    if cycle:
        root = cycle[0][0]
    else:
        e, f = next(
            (a, b)
            for group in groups
            for a in group
            for b in group
            if set(edges[a]) != set(edges[b])
        )
        root = edges[e][0]

    # Delete one row, then peel every variable incident to a deleted row.
    removed = {root}
    queue = [root]
    seen = set()
    order = []
    for row in queue:
        for i in eq[row]:
            if i in seen:
                continue
            seen.add(i)
            fresh = [j for j in at[i] if j not in removed]
            check(len(fresh) <= 2, "peeling")
            order.append((i, fresh))
            queue.extend(fresh)
            removed.update(fresh)
    check(len(order) == len(edges), "incidence system must be connected")
    x = [0] * len(edges)
    for i, fresh in reversed(order):
        bans = {
            (-eq[j][i] * sum(c * x[t] for t, c in eq[j].items())) % 3 for j in fresh
        }
        x[i] = min({0, 1, 2} - bans)
    y = values(x)
    check(all(y[j] for j in range(len(eq)) if j != root), "initial solution")
    if y[root]:
        return x

    def move(i, target):
        """Return True on repair. Otherwise send the failure to target."""
        check(target in at[i] and y[target] != 0, "invalid target")
        delta = (-eq[target][i] * y[target]) % 3
        # The alternative change may satisfy all three rows.
        if all((y[j] - eq[j][i] * delta) % 3 for j in at[i]):
            delta = -delta
        x[i] = (x[i] + delta) % 3
        for j in at[i]:
            y[j] = (y[j] + eq[j][i] * delta) % 3
        check(all(y[j] for j in at[i] if j != target), "defect transfer")
        return bool(y[target])

    def tour(route):
        # The last pass tests the normalised relation upon return.
        for _ in route:
            for u, i, v in route:
                check(y[u] == 0, "lost defect")
                if move(i, v):
                    check(all(values(x)), "tour repair")
                    return x
        raise AssertionError("cycle contradiction")

    def mixed_cycle(r):
        first_edge, a = adj[r][0]
        s = signs[a] * y[a] % 3
        for other, b in adj[r]:
            if signs[b] * y[b] % 3 != s:
                return [(r, first_edge, a)] + path(adj, a, b, avoid=r) + [(b, other, r)]
        b = next((i for i in range(n) if i != r and signs[i] * y[i] % 3 != s), None)
        return None if b is None else through(adj, r, b)

    if cycle:
        return tour(cycle)
    bad = mixed_cycle(root)
    if bad:
        return tour(bad)
    if move(e, n + edge_group[e]) or move(f, edges[f][0]):
        check(all(values(x)), "group repair")
        return x
    return tour(mixed_cycle(edges[f][0]))


def colour_from_set(g, independent):
    """Return a literal 0..3 colouring of a connected graph of the stated form."""
    s = set(independent)
    idx = {v: i for i, v in enumerate(sorted(s))}
    check(
        all(len(row) == 3 for row in g) and all(s.isdisjoint(g[v]) for v in s),
        "cubic graph and independent set required",
    )
    outside = {v: set(row) - s for v, row in enumerate(g) if v not in s}
    leaves = {v: i for i, v in enumerate(v for v in outside if len(outside[v]) == 1)}
    edges = [tuple(idx[t] for t in g[v] if t in s) for v in leaves]
    groups = []
    for v, ns in outside.items():
        if len(ns) == 3:
            check(ns <= leaves.keys(), "centres must be independent")
            groups.append(tuple(leaves[t] for t in sorted(ns)))
        else:
            check(len(ns) == 1, "bad residual degree")
            w = next(iter(ns))
            if w in leaves and v < w:
                groups.append((leaves[v], leaves[w]))
    x = solve_grouped(len(s), edges, groups)
    c = [3] * len(g)
    for v, e in leaves.items():
        c[v] = x[e]
    for v, ns in outside.items():
        if len(ns) == 3:
            c[v] = min({0, 1, 2} - {c[w] for w in ns})
    check(valid(g, c, 4), "constructed colouring")
    return c


def example(n, rng):
    # A cycle plus opposite chords is a connected cubic multigraph,
    # including three parallel edges for n = 2.
    edges = [(i, (i + 1) % n) for i in range(n)] + [
        (i, i + n // 2) for i in range(n // 2)
    ]
    links = [(v, i + n) for i, e in enumerate(edges) for v in e]
    left = list(range(n, n + len(edges)))
    rng.shuffle(left)
    size = n + len(edges)
    while left:
        k = rng.choice([i for i in (2, 3) if len(left) >= i and len(left) - i != 1])
        block, left = left[-k:], left[:-k]
        if k == 2:
            links.append(tuple(block))
        else:
            links.extend((v, size) for v in block)
            size += 1
    return graph(size, links)


def run():
    rng = Random(230107)
    for n in list(range(2, 82, 2)) + [1000]:
        g = example(n, rng)
        colour_from_set(g, range(n))
    print(f"PASS constructive grouped-edge solver: 41 examples, last order {len(g)}")


if __name__ == "__main__":
    run()
