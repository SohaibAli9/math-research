#!/usr/bin/env python3
"""Check marked small poles, exceptional closures and the three-cut inputs."""

from itertools import combinations, permutations, product

from reductions import delete_vertex, partial
from verify import check, edges_of, graph, graph6, properties


def subdivide(g, selected):
    edges = [e for e in edges_of(g) if e not in selected]
    n = len(g)
    for i, (x, y) in enumerate(sorted(selected), n):
        edges.extend([(x, i), (i, y)])
    return graph(n + len(selected), edges)


def pair_positions(g):
    edges = edges_of(g)
    for size in range(1, len(g) // 2 + 1):
        for chosen in combinations(edges, size):
            if len({v for e in chosen for v in e}) == 2 * size:
                yield chosen


def local():
    # Use all common-colour menus. Up to renaming and permuting positions,
    # exterior labels are 0,0,1. The singleton position is varied explicitly.
    count = 0
    for s in ("C~", "EFz_", "EUxo"):
        g = graph6(s)
        for z in range(len(g)):
            h = delete_vertex(g, z)
            ports = [v for v in range(len(h)) if len(h[v]) == 2]
            check(len(ports) == 3, "ports")
            for matching in pair_positions(h):
                a = subdivide(h, matching)
                for outside in set(permutations((0, 0, 1))):
                    alt = [(3, 1 - x) for x in outside]
                    for others in product(*alt):
                        lists = [(2, x) for x in others]
                        for p in product(*lists):
                            c = partial(
                                a, dict(zip(ports, p)), dict(zip(ports, outside))
                            )
                            if c is not None:
                                break
                        else:
                            raise AssertionError(
                                ("small marked pole", s, z, matching, outside, lists)
                            )
                        count += 1
    print(f"PASS {count} small internally marked three-port requests")

    prism = graph6("EUxo")
    triangles = [
        p
        for p in combinations(range(6), 3)
        if all(x in prism[y] for x, y in combinations(p, 2))
    ]
    tested = 0
    for tri in triangles:
        for edge in combinations(tri, 2):
            h = subdivide(prism, (edge,))
            check(properties(h)["bridgeless"], "marked prism")
            for v in range(6):
                check(
                    partial(delete_vertex(h, v)) is not None,
                    ("marked prism minus vertex", edge, v),
                )
                tested += 1
    check(tested == 36, "prism count")
    print("PASS 36 partial solutions after vertex deletion in a marked prism")


if __name__ == "__main__":
    local()
