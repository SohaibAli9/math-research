#!/usr/bin/env python3
"""The relative cap check for a three-element subgroup, with no bound on hit count."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product


def supports(graph, labels, x, y):
    result = set()
    todo = [(x, labels[x], {x})]
    while todo:
        here, value, used = todo.pop()
        if here == y:
            result.add(value % 3)
            continue
        for z, cost in graph[here].items():
            if z not in used:
                todo.append((z, value + cost + labels[z], used | {z}))
    return result


def edge(graph, x, y, cost):
    graph[x][y] = graph[y][x] = cost % 3


def visit(graph, labels, positions, caps, depth, stats):
    if depth > 12:
        raise RuntimeError("depth limit")
    stats["visits"] += 1
    ids = range(len(positions))
    path_sets = {}
    for i, j in combinations(ids, 2):
        paths = supports(graph, labels, positions[i], positions[j])
        if not paths:
            raise RuntimeError("disconnected")
        if len(paths) == 3:
            return
        path_sets[i, j] = paths

    if len(positions) < 3 or caps.count(min(caps)) < 2:
        raise RuntimeError("need a third mark and a minimum-cap tie")
    stats["expanded"] += 1
    stats["depth"] = max(stats["depth"], depth)
    stats["width"] = max(stats["width"], len(positions))
    for size in range(2, len(positions) + 1):
        for hits in combinations(ids, size):
            updated = [d + int(i in hits) for i, d in enumerate(caps)]
            h = min(updated)
            if updated.count(2) >= 2:
                stats["restarts"] += 1
                continue
            stats["hit_sets"] += 1
            keep = [i for i in ids if updated[i] <= 3]
            retained = [i for i in keep if i in hits]
            for g, *tail in product(range(3), repeat=size):
                gain = dict(zip(hits, [0, *tail]))
                if any(
                    (g - gain[i] - gain[j]) % 3 in path_sets[i, j]
                    for i, j in combinations(hits, 2)
                ):
                    continue
                stats["stars"] += 1
                if h > 3:
                    raise RuntimeError("all positions lost")
                for values in product(range(3), repeat=len(retained)):
                    b = dict(zip(retained, values))
                    extended = [row.copy() for row in graph] + [{}]
                    v = len(labels)
                    w = [*labels, g]
                    marks = list(positions)
                    for i in hits:
                        if i in b and b[i] != labels[positions[i]]:
                            marks[i] = len(w)
                            w.append(b[i])
                            extended.append({})
                            edge(extended, positions[i], marks[i], -b[i])
                        edge(extended, marks[i], v, gain[i] - g)
                    visit(
                        extended,
                        w,
                        [marks[i] for i in keep] + [v],
                        [updated[i] for i in keep] + [h],
                        depth + 1,
                        stats,
                    )


def main():
    stats = Counter()
    for r in combinations_with_replacement(range(3), 3):
        if sum(r) % 3 == 0:
            continue
        graph = [{}, {}, {}]
        for x, y in combinations(range(3), 2):
            edge(graph, x, y, r[x] + r[y])
        visit(graph, [(-a) % 3 for a in r], [0, 1, 2], [2, 2, 2], 0, stats)
    print("PASS subgroup of order three without a hit-count bound", dict(stats))


if __name__ == "__main__":
    main()
