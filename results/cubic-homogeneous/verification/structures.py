#!/usr/bin/env python3
"""Independent small-catalogue tests of the sufficient vertex partitions."""

from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path

from grouped import colour_from_set
from reductions import cut_edge
from triangles import colour_from_triangles
from verify import check, edges_of, graph6, palette, properties, valid


def kernels(g):
    # For such a set S the adjacency matrix annihilates its indicator mod 2.
    pivots = {}
    for row in g:
        z = sum(1 << x for x in row)
        while z:
            p = z.bit_length() - 1
            if p not in pivots:
                pivots[p] = z
                break
            z ^= pivots[p]
    free = sorted(set(range(len(g))) - pivots.keys())
    for i in range(1, 1 << len(free)):
        mask = sum(1 << v for j, v in enumerate(free) if i >> j & 1)
        for v in sorted(pivots):
            if (mask & pivots[v]).bit_count() % 2:
                mask |= 1 << v
        s = {v for v in range(len(g)) if mask >> v & 1}
        if any(s.intersection(g[v]) for v in s):
            continue
        centers = {v for v in range(len(g)) if v not in s and s.isdisjoint(g[v])}
        if all(centers.isdisjoint(g[v]) for v in centers):
            yield s


def triangle_choices(g):
    triangles = [
        {a, b, c}
        for a, row in enumerate(g)
        for b, c in combinations(row, 2)
        if a < b and c in g[b]
    ]
    for size in range(1, len(triangles) + 1):
        for selected in combinations(triangles, size):
            taken = set().union(*selected)
            if len(taken) != 3 * size:
                continue
            left = set(range(len(g))) - taken
            maximum = 0
            while left:
                queue = [left.pop()]
                for x in queue:
                    for v in g[x]:
                        if v in left:
                            queue.append(v)
                            left.remove(v)
                    if len(queue) > 5:
                        break
                deg = [len(set(queue).intersection(g[v])) for v in queue]
                if len(queue) > 5 or max(deg) > 2 or sum(deg) != 2 * (len(queue) - 1):
                    break
                maximum = max(maximum, len(queue))
            else:
                yield [tuple(sorted(t)) for t in selected], maximum


def run(data, limit):
    grouped = short = extended = total = 0
    for n in range(6, limit + 1, 2):
        for line in (data / f"c{n}.g6").read_text().splitlines():
            g = graph6(line)
            total += 1
            for s in kernels(g):
                check(valid(g, colour_from_set(g, s), 4), ("grouped", line, s))
                grouped += 1
            core = None
            for triangles, k in triangle_choices(g):
                if k <= 3:
                    check(
                        valid(g, colour_from_triangles(g, triangles), 3),
                        ("short", line, triangles),
                    )
                    short += 1
                else:
                    if core is None:
                        core = properties(g)["bridgeless"] and all(
                            properties(cut_edge(g, e))["bridgeless"]
                            for e in edges_of(g)
                        )
                    if core:
                        c = palette(g, 3)
                        check(
                            c is not None and valid(g, c, 3), ("long", line, triangles)
                        )
                        extended += 1
    print(
        f"PASS {total} graphs, {grouped} grouped partitions, "
        f"{short} short-path and {extended} longer-path partitions"
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("--through", type=int, choices=range(6, 19, 2), default=16)
    args = parser.parse_args()
    run(args.data, args.through)
