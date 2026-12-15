#!/usr/bin/env python3
"""Check one Diwan weighted graph, or run the built-in tests. Standard library only.

Input: {"k": 3, "vertices": [0,1,1], "edges": [[0,1,0],[1,2,0],[2,0,0]]}.
The vertex list defines V = range(n). Each unordered edge occurs once.
No input file means self-test. A default file run returns 0 only for an
admissible counterexample, 1 for a refuted candidate, 2 for invalid input.
"""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations, permutations
import json
from math import factorial
from pathlib import Path
import random


@dataclass
class Graph:
    k: int
    vertex: tuple
    adj: tuple

    @property
    def n(self):
        return len(self.vertex)

    @property
    def delta(self):
        return min(map(len, self.adj), default=0)


def integer(x):
    if type(x) is not int:
        raise ValueError(f"expected integer, got {x!r}")
    return x


def parse(obj):
    if type(obj) is not dict or set(obj) != {"k", "vertices", "edges"}:
        raise ValueError("need exactly k, vertices and edges")
    k = integer(obj["k"])
    if k < 2:
        raise ValueError("k must be at least two")
    if type(obj["vertices"]) is not list or type(obj["edges"]) is not list:
        raise ValueError("vertices and edges must be arrays")
    vertex = tuple(map(integer, obj["vertices"]))
    adj = tuple({} for _ in vertex)
    for row in obj["edges"]:
        if type(row) is not list or len(row) != 3:
            raise ValueError("edge must be [u,v,w]")
        u, v, w = map(integer, row)
        if not (0 <= u < len(adj) and 0 <= v < len(adj)):
            raise ValueError("endpoint outside vertex list")
        if u == v or v in adj[u]:
            raise ValueError("loop or repeated undirected edge")
        adj[u][v] = adj[v][u] = w
    return Graph(k, vertex, adj)


def distinct_keys(pairs):
    out = {}
    for key, value in pairs:
        if key in out:
            raise ValueError(f"duplicate JSON key {key!r}")
        out[key] = value
    return out


def weight(g, c):
    """Integer total, including the closing edge, without repeating a vertex."""
    if len(c) < 3 or len(c) != len(set(c)) or any(not 0 <= x < g.n for x in c):
        raise ValueError("not a simple cycle")
    try:
        return sum(g.vertex[x] + g.adj[x][c[i - 1]] for i, x in enumerate(c))
    except KeyError as e:
        raise ValueError("cycle edge missing") from e


def cycles(g):
    """Unique representative under rotations and reversal, iterative DFS."""
    for start in range(g.n):
        path = [start]
        seen = {start}
        stack = [iter(sorted(g.adj[start]))]
        while stack:
            w = next(stack[-1], None)
            if w is None:
                seen.remove(path.pop())
                stack.pop()
            elif w == start:
                if len(path) >= 3 and path[1] < path[-1]:
                    yield tuple(path)
            elif w > start and w not in seen:
                path.append(w)
                seen.add(w)
                stack.append(iter(sorted(g.adj[w])))


def dfs_hist(g):
    return Counter(weight(g, c) % g.k for c in cycles(g))


def dp_hist(g):
    """Count both orientations by (least vertex, subset, endpoint, residue)."""
    oriented = Counter()
    for s in range(g.n):
        level = {(1 << s, s, g.vertex[s] % g.k): 1}
        for size in range(1, g.n - s + 1):
            nxt = defaultdict(int)
            for (mask, x, r), num in level.items():
                if size >= 3 and s in g.adj[x]:
                    oriented[(r + g.adj[x][s]) % g.k] += num
                for y, a in g.adj[x].items():
                    bit = 1 << y
                    if y > s and not mask & bit:
                        nxt[mask | bit, y, (r + a + g.vertex[y]) % g.k] += num
            level = nxt
            if not level:
                break
    if any(n % 2 for n in oriented.values()):
        raise ArithmeticError("odd oriented count")
    return Counter({r: n // 2 for r, n in oriented.items()})


def report(g, method="both"):
    if method not in ("dfs", "dp", "both", "first"):
        raise ValueError("unknown verification method")
    info = {
        "k": g.k,
        "n": g.n,
        "edges": sum(map(len, g.adj)) // 2,
        "delta": g.delta,
        "admissible": g.delta >= g.k + 1,
    }
    if method == "first":
        c = next((p for p in cycles(g) if weight(g, p) % g.k == 0), None)
        zero = c is not None
    else:
        hist = dfs_hist(g) if method == "dfs" else dp_hist(g)
        if method == "both" and hist != dfs_hist(g):
            raise ArithmeticError("DP and DFS disagree")
        info.update(
            cycles=sum(hist.values()),
            histogram=dict(sorted(hist.items())),
            zero_cycles=hist[0],
        )
        zero = bool(hist[0])
        c = (
            next((p for p in cycles(g) if weight(g, p) % g.k == 0), None)
            if zero
            else None
        )
        if zero and c is None:
            raise ArithmeticError("missing witness")
    if c is not None:
        info.update(witness=list(c), weight=weight(g, c))
    info.update(counterexample=bool(info["admissible"] and not zero))
    return info


def sharp(k, t, star=False):
    """Diwan's K_(k-1) joined to a tree of order t >= 2."""
    if t < 2:
        raise ValueError("nontrivial tree required")
    n = k - 1 + t
    edges = [
        [u, v, 0]
        for u, v in combinations(range(n), 2)
        if u < k - 1 or (u == k - 1 if star else u + 1 == v)
    ]
    return {"k": k, "vertices": [1] * (k - 1) + [0] * t, "edges": edges}


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def reference(g):
    counted = Counter()
    for length in range(3, g.n + 1):
        ordered = Counter()
        for p in permutations(range(g.n), length):
            pairs = list(zip(p, p[1:] + p[:1]))
            if all(y in g.adj[x] for x, y in pairs):
                a = sum(g.vertex[x] for x in p) + sum(g.adj[x][y] for x, y in pairs)
                ordered[a % g.k] += 1
        for r, num in ordered.items():
            check(num % (2 * length) == 0, (length, r))
            counted[r] += num // (2 * length)
    return counted


def selftest():
    bad = [
        {"k": 1, "vertices": [], "edges": []},
        {"k": True, "vertices": [], "edges": []},
        {"k": 4, "vertices": [1.0], "edges": []},
        {"k": 4, "vertices": [], "edges": [], "n": 0},
    ]
    bad.extend(
        {"k": 4, "vertices": [1, 0], "edges": rows}
        for rows in [
            [[0, 0, 1]],
            [[0, 1, 0], [1, 0, 2]],
            [[-1, 1, 0]],
            [[0, 2, 0]],
            [[0, 1, True]],
            [[0, 1]],
        ]
    )
    for obj in bad:
        try:
            parse(obj)
        except ValueError:
            continue
        raise AssertionError(obj)
    try:
        json.loads('{"k":3,"k":4}', object_pairs_hook=distinct_keys)
    except ValueError:
        pass
    else:
        raise AssertionError("repeated object key")
    check(parse({"k": 2, "vertices": [], "edges": []}).delta == 0, "empty")
    check(
        not dp_hist(parse({"k": 2, "vertices": [0, 0], "edges": [[0, 1, 0]]})),
        "backtrack",
    )
    tri = parse(
        {"k": 4, "vertices": [1, 1, 1], "edges": [[0, 1, -3], [1, 2, 0], [2, 0, 0]]}
    )
    check(report(tri)["histogram"] == {0: 1}, "odd vertices counted once")
    print("PASS parser, empty graph, backtrack exclusion, signed odd-vertex triangle")
    rng = random.Random(240701198)
    for i in range(84):
        n = i % 7 + 1
        g = parse(
            {
                "k": rng.randint(2, 10),
                "vertices": [rng.randint(-35, 35) for _ in range(n)],
                "edges": [
                    [u, v, rng.randint(-40, 40)]
                    for u, v in combinations(range(n), 2)
                    if rng.randrange(3)
                ],
            }
        )
        check(reference(g) == dfs_hist(g) == dp_hist(g), ("random", i))
        check(
            report(g, "first")["counterexample"] == report(g, "dp")["counterexample"], i
        )
    print("PASS 84 random graphs, seed 240701198, permutations = DFS = subset DP")
    for k in range(2, 10):
        g = parse(sharp(k, 2))
        info = report(g, "both" if k <= 8 else "dp")
        n = k + 1
        expected = sum(
            factorial(n) // (factorial(n - i) * 2 * i) for i in range(3, n + 1)
        )
        check(
            info["cycles"] == expected
            and not info["zero_cycles"]
            and g.delta == k
            and not info["counterexample"]
            and not info["admissible"],
            ("sharp", k),
        )
        print(f"PASS k={k} K{n} delta={g.delta} cycles={expected} zero=0 inadmissible")
    for k in range(2, 8):
        for star in (True, False):
            g = parse(sharp(k, 5, star))
            check(g.delta == k and dp_hist(g)[0] == 0, ("join", k, star))
            if g.n <= 9:
                check(dp_hist(g) == dfs_hist(g), ("join-dfs", k, star))
    print("PASS 12 joins with path/star of order 5, delta=k, zero=0")
    for k in range(2, 8):
        obj = sharp(k + 1, 2)
        obj["k"] = k
        g = parse(obj)
        info = report(g, "both")
        check(
            info["admissible"]
            and g.delta == k + 1
            and info["zero_cycles"] > 0
            and not info["counterexample"]
            and info["weight"] == k,
            ("threshold", k),
        )
    print("PASS 6 threshold cliques, delta=k+1, integer witness weight k")
    for k in (3, 4):
        t = k + 1
        g = parse(
            {
                "k": k,
                "vertices": [0] * (2 * t),
                "edges": [[x, y, 0] for x in range(t) for y in range(t, 2 * t)],
            }
        )
        total = sum(
            (factorial(t) // factorial(t - r)) ** 2 // (2 * r) for r in range(2, t + 1)
        )
        check(report(g)["zero_cycles"] == total, ("bipartite", t))
        print(f"PASS all-zero K{t},{t} cycles={total} zero={total}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?")
    parser.add_argument(
        "--method", choices=("both", "dfs", "dp", "first"), default="both"
    )
    args = parser.parse_args()
    if args.file is None:
        selftest()
        return 0
    try:
        obj = json.loads(args.file.read_text(), object_pairs_hook=distinct_keys)
        result = report(parse(obj), args.method)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, sort_keys=True))
    return 0 if result["counterexample"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
