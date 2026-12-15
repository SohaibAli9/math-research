#!/usr/bin/env python3
"""Build a connected k-sheeted cover with a homogeneous colouring."""

import argparse
import json
from itertools import permutations, product

from verify import EXAMPLES, check, edges_of, graph, graph6, palette, properties, valid


def proper_three(g):
    c = [-1] * len(g)

    def search(used, left):
        if not left:
            return tuple(c)
        i = max(
            (j for j, x in enumerate(c) if x < 0),
            key=lambda j: len({c[v] for v in g[j] if c[v] >= 0}),
        )
        for t in range(min(used + 1, 3)):
            if all(c[v] != t for v in g[i]):
                c[i] = t
                result = search(max(used, t + 1), left - 1)
                if result is not None:
                    return result
                c[i] = -1
        return None

    h = search(0, len(g))
    check(h is not None, "expected a proper three-colouring")
    return h


def orient(g, h=None):
    n = len(g)
    low, high = [1] * n, [2] * n
    if h is not None:
        for i, row in enumerate(g):
            p = sum((h[v] - h[i]) % 3 == 1 for v in row)
            if p == 0:
                low[i] = 2
            if p == 3:
                high[i] = 1
    # The outgoing ends are initially at the smaller indices.
    out = [{v for v in row if v > i} for i, row in enumerate(g)]

    def fix(i, forward):
        parent = {i: None}
        todo = [i]
        for x in todo:
            for y in g[x]:
                if y in parent or (y in out[x]) != forward:
                    continue
                parent[y] = x
                if len(out[y]) < high[y] if forward else len(out[y]) > low[y]:
                    end = y
                    while end != i:
                        start = parent[end]
                        a, b = (start, end) if forward else (end, start)
                        out[a].remove(b)
                        out[b].add(a)
                        end = start
                    return
                todo.append(y)
        raise AssertionError("no reversing path")

    while True:
        bad = next((i for i in range(n) if not low[i] <= len(out[i]) <= high[i]), None)
        if bad is None:
            return out
        fix(bad, len(out[bad]) > high[bad])


def table(k, p, q, r):
    # Rows and columns use the local order p,p+1,p+2 modulo three.
    check(p != q and k in (4, 5), "table data")
    d = int((q - p) % 3 == 1)
    t = d + r
    a = (
        ((0, t, 2 - t), (1 - r, 0, r), (r, 1 - r, 0))
        if k == 4
        else ((0, r, 1 - r), (2 - t, 0, t), (t, 2 - t, 0))
    )
    return {(i, j): a[(i - p) % 3][(j - p) % 3] for i, j in product(range(3), repeat=2)}


def piece(g, k):
    n = len(g)
    edges = []
    colours = []
    if k == 2 and n == 4:
        # Distinct pairs in the fibres of K4. The omitted labels dominate.
        for a in (0, 0, 1, 2):
            colours.extend(t for t in range(3) if t != a)
        for u, v in edges_of(g):
            flip = int(
                colours[2 * u] == colours[2 * v]
                or colours[2 * u + 1] == colours[2 * v + 1]
            )
            edges.extend((2 * u + i, 2 * v + (i ^ flip)) for i in range(2))
    elif k == 2:
        for u, v in edges_of(g):
            edges.extend([(2 * u, 2 * v + 1), (2 * u + 1, 2 * v)])
        colours = list(palette(graph(2 * n, edges), 4))
    elif k == 3:
        out = orient(g)
        colours = list(range(3)) * n
        for u, adj in enumerate(out):
            for v in adj:
                edges.extend((3 * u + i, 3 * v + (i + 1) % 3) for i in range(3))
    elif n == 4:
        # The four- and five-sheet cases of K4 are handled by addition.
        return combine(g, [piece(g, 2), piece(g, k - 2)])
    else:
        h = proper_three(g)
        out = orient(g, h)
        requests = {}
        for u, row in enumerate(g):
            cells = {i: [] for i in range(3)}
            for i in range(3):
                size = 1 + int((i == h[u]) == (k == 4))
                cells[i] = list(range(len(colours), len(colours) + size))
                colours.extend([i] * size)
            for i, copies in cells.items():
                step = 0
                for v in row:
                    m = table(k, h[u], h[v], int(v in out[u]))
                    amount = m[i, (i + 1) % 3]
                    p = copies[step % len(copies) :] + copies[: step % len(copies)]
                    requests[u, v, i, (i + 1) % 3] = p[:amount]
                    requests[u, v, i, (i + 2) % 3] = p[amount:]
                    step += amount
                check(len(copies) <= step <= 2 * len(copies), "incidence counts")
        for u, v in edges_of(g):
            for i, j in permutations(range(3), 2):
                edges.extend(
                    zip(requests[u, v, i, j], requests[v, u, j, i], strict=True)
                )
    return k, edges, colours


def combine(g, parts):
    k = sum(t for t, _, _ in parts)
    c = [-1] * (len(g) * k)
    edges = []
    offset = 0
    for degree, links, word in parts:
        new = [i // degree * k + offset + i % degree for i in range(len(word))]
        edges.extend((new[x], new[y]) for x, y in links)
        for i, x in enumerate(word):
            c[new[i]] = x
        offset += degree
    return k, edges, c


def cover(g, k):
    p = properties(g)
    if not p["cubic"] or not p["connected"] or type(k) is not int or k < 2:
        raise ValueError("use a connected simple cubic graph and k at least two")
    parts = []
    left = k
    while left > 5:
        parts.append(piece(g, 3))
        left -= 3
    parts.append(piece(g, left))
    _, edges, c = combine(g, parts)
    base = next(e for e in edges_of(g) if e not in p["bridges"])
    size = 4 if k == 2 else 3
    while True:
        h = graph(len(c), edges)
        check(valid(h, c, size), "colouring")
        for i, r in enumerate(h):
            check(sorted(j // k for j in r) == list(g[i // k]), "local covering")
        which = [-1] * len(h)
        count = 0
        for v in range(len(h)):
            if which[v] != -1:
                continue
            which[v] = count
            queue = [v]
            for a in queue:
                for b in h[a]:
                    if which[b] < 0:
                        which[b] = count
                        queue.append(b)
            count += 1
        if count == 1:
            return h, tuple(c)
        links = [
            (i, x, y) if x < y else (i, y, x)
            for i, (x, y) in enumerate(edges)
            if (min(x, y) // k, max(x, y) // k) == base
        ]
        i, x, y = next(t for t in links if which[t[1]] == 0)
        j, u, v = next(t for t in links if which[t[1]] == 1)
        rename = next(
            p for p in permutations(range(size)) if p[c[u]] == c[x] and p[c[v]] == c[y]
        )
        c = [label if which[t] != 1 else rename[label] for t, label in enumerate(c)]
        edges[i], edges[j] = (x, v), (u, y)


def run():
    for k in (4, 5):
        for p, q in permutations(range(3), 2):
            for r in (0, 1):
                m = table(k, p, q, r)
                t = table(k, q, p, 1 - r)
                for i, j in product(range(3), repeat=2):
                    check(
                        m[i, j] == t[j, i]
                        and m[i, j] >= 0
                        and (i != j or m[i, j] == 0),
                        "edge counts",
                    )
                for i in range(3):
                    check(
                        sum(m[i, j] for j in range(3)) == 1 + int((i == p) == (k == 4)),
                        "row sum",
                    )
    n = 0
    for name in EXAMPLES:
        g = graph6(EXAMPLES[name])
        for k in (2, 3, 4, 5, 6, 7, 8, 11):
            h, c = cover(g, k)
            check(len(h) == len(g) * k and valid(h, c, 4 if k == 2 else 3), "cover")
            n += 1
    print(f"PASS {n} connected coloured covers and the ordered pair tables")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", choices=EXAMPLES)
    parser.add_argument("--sheets", type=int, default=3)
    args = parser.parse_args()
    if args.example:
        h, c = cover(graph6(EXAMPLES[args.example]), args.sheets)
        print(json.dumps({"n": len(h), "edges": edges_of(h), "witness": c}))
    else:
        run()
