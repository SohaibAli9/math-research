#!/usr/bin/env python3
"""The actual bicoloured paths and their endpoint pairing in TRAILS.md."""

from collections import Counter, defaultdict
from itertools import pairwise

from verify import check, edges_of, graph, graph6, palette, valid


def decompose(g, c):
    if not valid(g, c) or any(len(row) != 3 for row in g):
        raise ValueError("the input must be a cubic graph and a valid colouring")
    groups = defaultdict(lambda: defaultdict(list))
    for u, v in edges_of(g):
        adj = groups[tuple(sorted((c[u], c[v])))]
        adj[u].append(v)
        adj[v].append(u)
    paths = []
    cycles = []
    for adj in groups.values():
        seen = set()
        for v in sorted(adj, key=lambda v: len(adj[v])):
            if v in seen:
                continue
            valence = len(adj[v])
            branch = [v]
            seen.add(v)
            while True:
                u = next((x for x in adj[branch[-1]] if x not in seen), None)
                if u is None:
                    break
                seen.add(u)
                branch.append(u)
            if valence == 1:
                check(len(adj[branch[-1]]) == 1, "path terminal")
                paths.append(tuple(branch))
            else:
                check(branch[-1] in adj[v] and len(branch) % 2 == 0, "even cycle")
                cycles.append(tuple(branch))
    return paths, cycles


def verify_matching(g, c):
    paths, cycles = decompose(g, c)
    endpoints = Counter()
    interior = Counter()
    used = Counter()
    for path in paths:
        x, y = path[0], path[-1]
        endpoints.update((x, y))
        interior.update(path[1:-1])
        check((c[x] == c[y]) == (len(path) % 2 == 1), "endpoint parity")
        for a, b in pairwise(path):
            used[tuple(sorted((a, b)))] += 1
    for ring in cycles:
        interior.update(ring)
        for i, v in enumerate(ring):
            used[tuple(sorted((v, ring[i - 1])))] += 1
    check(endpoints == interior == Counter(range(len(g))), "vertex roles")
    check(used == Counter(edges_of(g)), "edge partition")
    check(3 * len(set(c)) <= 2 * len(g), "palette bound")


def rings(size):
    edges = []
    colours = []
    small = []
    for i in range(size):
        a, b, c, d, e, f = range(6 * i, 6 * i + 6)
        edges.extend(
            [
                (a, b),
                (b, c),
                (c, d),
                (d, a),
                (a, e),
                (c, e),
                (b, f),
                (d, f),
                (f, (e + 6) % (6 * size)),
            ]
        )
        colours.extend([4 * i, 4 * i + 1, 4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3])
        small.extend([0, 1, 0, 1, 2, 3])
    return graph(6 * size, edges), colours, small


def run():
    for k in (1, 2, 3, 7, 30):
        g, c, d = rings(k)
        verify_matching(g, c)
        verify_matching(g, d)
        check(3 * len(set(c)) == 2 * len(g), "sharpness")
    g = graph(
        12,
        [(i, (i + 1) % 8) for i in range(8)]
        + [(j, 8 + j % 4) for j in range(8)]
        + [(8, 10), (9, 11)],
    )
    for c in ([0, 1] * 4 + [2, 3, 4, 5], [0, 1] * 4 + [2, 2, 3, 3]):
        verify_matching(g, c)
    for s in ("EFz_", "EUxo", "G?zTb_", "ICOf@pSb?"):
        g = graph6(s)
        verify_matching(g, palette(g, 4))
    print("PASS trail decomposition, endpoint matching and palette examples")


if __name__ == "__main__":
    run()
