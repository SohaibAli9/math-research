#!/usr/bin/env python3
"""Compare the partial-colouring theorems with generated subcubic graphs."""

import subprocess
from argparse import ArgumentParser

from bipartite import proper_partial
from cactus_colour import colour_from_cactus
from reductions import partial
from verify import check, graph6


def low_width(g):
    # Repeatedly eliminate a vertex of degree at most two and make
    # its two neighbours adjacent. This is the treewidth-two test.
    high = {v for v, row in enumerate(g) if len(row) == 3}
    adj = {v: set(g[v]) & high for v in high}
    while adj:
        v = next((v for v, row in adj.items() if len(row) <= 2), None)
        if v is None:
            return False
        row = adj.pop(v)
        for w in row:
            adj[w].discard(v)
            adj[w].update(row - {w})
    return True


def cactus(g):
    # Independently detect the cactus condition. At a cubic vertex
    # of the induced graph, three mutually reachable neighbours after
    # removal would give two cycles sharing an edge.
    high = {v for v, row in enumerate(g) if len(row) == 3}
    for v in high:
        if not set(g[v]) <= high:
            continue
        queue = [g[v][0]]
        seen = {v, *queue}
        for u in queue:
            for w in g[u]:
                if w in high and w not in seen:
                    queue.append(w)
                    seen.add(w)
        if set(g[v]) <= seen:
            return False
    return True


def run(geng, limit):
    total = ordinary = series = 0
    for n in range(1, limit + 1):
        output = subprocess.run(
            [geng, "-cq", "-D3", str(n)], check=True, text=True, capture_output=True
        ).stdout
        for line in output.splitlines():
            total += 1
            g = graph6(line)
            easy = low_width(g)
            if cactus(g):
                check(easy, "cactus with high width")
                check(proper_partial(g, colour_from_cactus(g)), ("construction", line))
                ordinary += 1
            if easy:
                w = partial(g)
                check(w is not None and proper_partial(g, w), ("partial", line))
                series += 1
    print(
        f"PASS connected subcubic graphs through {limit}: {total} inputs, {ordinary} cactus, {series} without K4 minor on degree-three vertices"
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, choices=range(3, 14), default=10)
    parser.add_argument("--geng", default="nauty-geng")
    args = parser.parse_args()
    run(args.geng, args.through)
