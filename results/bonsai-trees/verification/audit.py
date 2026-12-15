#!/usr/bin/env python3
"""Independent witness audit using path unions, not the conditional cluster DP.

The sole tree input is witness.json. This script neither imports the construction
nor uses its polynomials. It derives the means from the cumulant hooks in
Lillo and Rosas, Corollary 7.7 and section 8(a), using integer arithmetic.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def adjacency(parent):
    n = len(parent)
    require(n >= 1 and parent[0] == -1, "bad parent list")
    graph = [[] for _ in parent]
    for v in range(1, n):
        u = parent[v]
        require(type(u) is int and 0 <= u < v, "bad parent index")
        graph[u].append(v)
        graph[v].append(u)
    # Strictly decreasing parent indices give a unique path to 0.
    return graph


def orient(graph, root):
    n = len(graph)
    parent = [-2] * n
    parent[root] = -1
    walk = [root]
    depth = [1] * n
    children = [[] for _ in graph]
    for u in walk:
        for v in graph[u]:
            if v == parent[u]:
                continue
            require(parent[v] == -2, "cycle")
            parent[v] = u
            depth[v] = depth[u] + 1
            children[u].append(v)
            walk.append(v)
    require(len(walk) == n, "disconnected")
    return walk, children, depth


def structure(data):
    walk, children, depth = data
    code = [""] * len(walk)
    size = [1] * len(walk)
    for u in reversed(walk):
        code[u] = "(" + "".join(sorted(code[v] for v in children[u])) + ")"
        size[u] += sum(size[v] for v in children[u])
    root = walk[0]
    # Select a short path by isomorphism-invariant tests alone.
    require(sorted(size[v] for v in children[root]) == [22, 22, 22, 67], "branch sizes")
    [w] = [v for v in children[root] if size[v] == 22 and len(children[v]) == 4]
    require(sorted(size[v] for v in children[w]) == [1, 5, 7, 8], "four-child branch")
    [u] = [v for v in children[w] if size[v] == 7]
    [b] = children[u]
    require(size[b] == 6, "distinguishing vertex")
    return code[root], sorted(depth), len(children[b])


def hooks(data):
    """Return all binomial moments multiplied by lcm(1,...,n).

    For each v, count subsets S in the descendant subtree of v with specified
    size and number of vertices on the union of paths from v to S. Summing
    over v counts each common ancestor of S once. Each contributes the
    reciprocal of the union size of the FULL paths from the global root.
    """
    walk, children, depth = data
    n = len(walk)
    scale = lcm(*range(1, n+1))
    result = [0] * (n+1)
    result[0] = sum(scale // d for d in depth)
    tables = {}
    for u in reversed(walk):
        # The first factor chooses the current vertex or leaves it out.
        ways = {(0, 0): 1, (1, 0): 1}
        for v in children[u]:
            factors = tables.pop(v)
            new = defaultdict(int)
            for (i, j), a in ways.items():
                for (k, h), b in factors.items():
                    new[i+k, j+h] += a*b
            ways = new
        table = {(0, 0): 1}
        for (k, h), count in ways.items():
            if k:
                table[k, h+1] = count
                result[k] += count * (scale // (depth[u] + h))
        tables[u] = table
    # The root table must account for every subset exactly once.
    counts = [0] * (n+1)
    for (k, _), v in tables[walk[0]].items():
        counts[k] += v
    require(counts == [comb(n, k) for k in range(n+1)], "missing subsets")
    return scale, result


def invert(scale, totals):
    n = len(totals)-1
    counts = [0] * (n+1)
    for k in range(n, 0, -1):
        counts[k] = totals[k] - sum(comb(j, k)*counts[j] for j in range(k+1, n+1))
    require(sum(counts) == totals[0], "record count mismatch")
    require(sum(m*x for m, x in enumerate(counts)) == n*scale, "mass mismatch")
    require(all(x > 0 for x in counts[1:]), "nonpositive coordinate")
    return tuple(Fraction(x, scale) for x in counts[1:])


def literal_hooks(data):
    """A small-case check of the aggregation using explicit ancestor sets."""
    walk, children, _ = data
    paths = {walk[0]: {walk[0]}}
    for u in walk:
        for v in children[u]:
            paths[v] = paths[u] | {v}
    scale = lcm(*range(1, len(walk)+1))
    values = [sum(scale // len(a) for a in paths.values())]
    for k in range(1, len(walk)+1):
        s = 0
        for subset in combinations(paths.values(), k):
            s += len(set.intersection(*subset)) * (scale // len(set.union(*subset)))
        values.append(s)
    return scale, values


def record_moments(data):
    """E[binom(number of records, k)] for k=1,2,3 by explicit subsets.

    If all chosen vertices are records, the maximum label in their union of
    root paths lies at a chosen vertex with no other chosen descendant. After
    fixing that maximum the other chosen paths have uniform relative order.
    Use bit masks for paths and an integer common denominator for each k.
    """
    walk, children, depth = data
    n = len(walk)
    paths = [0]*n
    bits = [1 << i for i in range(n)]
    paths[walk[0]] = bits[walk[0]]
    for u in walk:
        for v in children[u]:
            paths[v] = paths[u] | bits[v]
    scale = lcm(*range(1, n+1))
    w = [0] + [scale // i for i in range(1, n+1)]
    single = [w[d] for d in depth]
    pairs = [[0]*n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        numerator = 0
        if not (bits[i] & paths[j]):
            numerator += single[j]
        if not (bits[j] & paths[i]):
            numerator += single[i]
        pairs[i][j] = numerator * w[(paths[i] | paths[j]).bit_count()]
    triple = 0
    for i, j, k in combinations(range(n), 3):
        numerator = 0
        if not (bits[i] & (paths[j] | paths[k])):
            numerator += pairs[j][k]
        if not (bits[j] & (paths[i] | paths[k])):
            numerator += pairs[i][k]
        if not (bits[k] & (paths[i] | paths[j])):
            numerator += pairs[i][j]
        triple += numerator * w[(paths[i] | paths[j] | paths[k]).bit_count()]
    return (Fraction(sum(single), scale), Fraction(sum(map(sum, pairs)), scale**2),
            Fraction(triple, scale**3))


def main():
    for parent in ([-1], [-1, 0, 0, 2, 1, 4, 4], [-1, 0, 1, 1, 3, 3, 3, 4]):
        graph = adjacency(parent)
        for root in range(len(graph)):
            data = orient(graph, root)
            require(hooks(data) == literal_hooks(data), "literal subset check")
    print("PASS literal subset checks on 16 small rootings")

    raw = json.loads((HERE / "witness.json").read_text(encoding="utf-8"))
    graph = adjacency(raw["parent"])
    r, s = raw["roots"]
    require(len(graph) == 134 and r == 0 and s == 67 and s in graph[r], "witness")
    first, second = orient(graph, r), orient(graph, s)
    a, la, da = structure(first)
    b, lb, db = structure(second)
    require(a != b and la == lb and {da, db} == {2, 3}, "isomorphism test")
    print(f"PASS one 134-vertex tree, adjacent roots {r} and {s}, different canonical codes")
    print(f"PASS distinguishing vertex has {da} versus {db} children")

    sf, hf = hooks(first)
    sg, hg = hooks(second)
    require(sf == sg and hf == hg, "unequal hooks")
    print("PASS all 134 nonempty-subset hook sums and expected record counts agree")
    values = invert(sf, hf)
    # Only use the reference table after the independent equality check.
    lines = (HERE / "expectations.tsv").read_text(encoding="utf-8").splitlines()
    require(len(lines) == len(values)+1, "table length")
    for m, (line, value) in enumerate(zip(lines[1:], values), 1):
        index, ratio = line.split("\t")
        require(int(index) == m and Fraction(ratio) == value, f"table entry {m}")
    print("PASS independent inversion agrees with all 134 reference fractions")
    print(f"E_1 = {values[0]}, E_134 = {values[-1]}, sum E_m = {sum(values)}")

    ma, mb = record_moments(first), record_moments(second)
    require(ma[0] == mb[0] == sum(values), "record mean")
    require(ma[1] == mb[1] and ma[2]-mb[2] == Fraction(-1, 360360), "record moments")
    print(f"PASS record-count control, difference of E[binom(R,3)] = {ma[2]-mb[2]}")


if __name__ == "__main__":
    main()
