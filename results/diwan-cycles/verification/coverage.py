#!/usr/bin/env python3
"""Check census coverage by a labelled count and an explicit isomorphism search."""

import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations
import json
from math import comb, factorial
from pathlib import Path
import subprocess
from campaign import connected_order, pairs
from verify import check


@cache
def completions(low, cap, targets):
    """Count labelled completions. Active low-degree vertices already form a clique."""
    if not low:
        if not targets:
            return 1
        if sum(targets) % 2 or targets[-1] >= len(targets):
            return 0
        sizes = (targets[-1],)
        left = targets[:-1]
    else:
        sizes = range(cap + 1)
        left = targets
    total = 0
    for size in sizes:
        for indices in combinations([i for i, t in enumerate(left) if t], size):
            rest = list(left)
            for i in indices:
                rest[i] -= 1
            total += completions(max(low - 1, 0), cap, tuple(sorted(rest)))
    return total


def labelled(n, d):
    return sum(comb(n, u) * completions(u, d - u, (d,) * (n - u)) for u in range(d + 1))


def unpack(code, n):
    """Read graph6 directly into neighbour masks."""
    check(ord(code[0]) - 63 == n and len(code) == 1 + (n * (n - 1) // 2 + 5) // 6, code)
    graph = [0] * n
    j = 0
    for y in range(n):
        for x in range(y):
            bit = (ord(code[1 + j // 6]) - 63) >> (5 - j % 6) & 1
            if bit:
                graph[x] |= 1 << y
                graph[y] |= 1 << x
            j += 1
    return tuple(graph)


def colors(g):
    degree = [v.bit_count() for v in g]
    return tuple(
        (
            degree[i],
            tuple(sorted(degree[j] for j in range(len(g)) if a >> j & 1)),
            sum((g[j] & a).bit_count() for j in range(len(g)) if a >> j & 1),
        )
        for i, a in enumerate(g)
    )


def iso(g, h, first=False):
    """Number of isomorphisms from g to h, or stop at the first one."""
    n = len(g)
    cg, ch = colors(g), colors(h)
    domains = [sum(1 << j for j in range(n) if cg[i] == ch[j]) for i in range(n)]

    def step(todo, dom):
        if not todo:
            return 1
        x = min(todo, key=lambda i: dom[i].bit_count())
        rest = todo - {x}
        candidates = dom[x]
        total = 0
        while candidates:
            right = candidates & -candidates
            candidates -= right
            y = right.bit_length() - 1
            new = dom.copy()
            for i in rest:
                new[i] &= ~right & (h[y] if g[x] >> i & 1 else ~h[y])
                if not new[i]:
                    break
            else:
                total += step(rest, new)
                if first and total:
                    break
        return total

    if g == h and (not any(g) or all(d.bit_count() == n - 1 for d in g)):
        return factorial(n)
    return step(set(range(n)), domains)


def audit(k, n, file, checkexe=None):
    seen = defaultdict(list)
    d = n - k - 2
    mass = 0
    count = 0
    for row in map(json.loads, file.read_text().splitlines()):
        check(row["status"] == "UNSAT" and row["k"] == k and row["n"] == n, row)
        g = unpack(row["name"], n)
        check(max(x.bit_count() for x in g) <= d, row)
        low = [i for i, x in enumerate(g) if x.bit_count() < d]
        check(all((g[i] >> j) & 1 for i, j in combinations(low, 2)), row)
        pool = seen[tuple(sorted(colors(g)))]
        check(all(not iso(g, h, True) for h in pool), ("duplicate graph", row))
        pool.append(g)
        num = iso(g, g)
        check(num and factorial(n) % num == 0, ("bad automorphism group", row))
        mass += factorial(n) // num
        count += 1
        edges = {(x, y) for x, y in pairs(n) if not g[x] >> y & 1}
        check(
            row["m"] == len(edges)
            and row["delta"] == n - 1 - max(a.bit_count() for a in g),
            row,
        )
        if checkexe:
            # Independently solve the host as a weighted graph.
            edges = connected_order(n, edges)
            arg = f"{k} {n} {len(edges)}\n" + "".join(
                f"{u} {v}\n" for u, v in sorted(edges)
            )
            verdict = subprocess.check_output([checkexe], input=arg, text=True).split()
            check(verdict[0] == "UNSAT", ("independent disagreement", row, verdict))
    expected = labelled(n, d)
    check(mass == expected, (k, n, count, mass, expected))
    print(
        f"PASS k={k} n={n} classes={count} labelled={mass}"
        + (" independently UNSAT" if checkexe else ""),
        flush=True,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", type=Path)
    parser.add_argument("--check", type=Path, help="path to compiled independent.cpp")
    args = parser.parse_args()
    for file in args.inputs:
        family, k, n = file.stem.split("-")
        check(family == "minimal", file)
        audit(int(k), int(n), file, args.check.resolve() if args.check else None)


if __name__ == "__main__":
    main()
