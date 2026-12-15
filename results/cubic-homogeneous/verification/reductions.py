#!/usr/bin/env python3
"""Finite checks for the structural reduction in PROOF.md, using no packages."""

from itertools import combinations, product

from verify import check, edges_of, graph, palette, properties, unrestricted

# Two-port types, in order (port 1, outside 1, port 2, outside 2).
TYPES = {
    "I": (0, 1, 0, 1),
    "T": (0, 1, 0, 2),
    "X": (0, 1, 1, 0),
    "L": (0, 1, 2, 0),
    "R": (0, 1, 1, 2),
    "H": (0, 1, 2, 1),
    "Z": (0, 1, 2, 3),
}


def prism_replacements(r):
    """F_r, replacing r of the three edges around the base of a K4."""
    edges = list(combinations(range(4), 2))
    for j, (u, v) in enumerate([(0, 1), (1, 2), (0, 2)][:r]):
        edges.remove((u, v))
        a, b, c, x, y, z = range(4 + 6 * j, 10 + 6 * j)
        edges.extend(
            [
                (a, b),
                (a, c),
                (b, c),
                (a, x),
                (b, y),
                (c, z),
                (x, z),
                (y, z),
                (u, x),
                (v, y),
            ]
        )
    return graph(4 + 6 * r, edges)


def exceptions():
    gs = {f"F{i}": prism_replacements(i) for i in range(4)}
    # Square vertices 0,1,2,3. Opposite pairs attach to the same triangle.
    gs["A"] = graph(
        10,
        [(i, (i + 1) % 4) for i in range(4)]
        + [(0, 4), (2, 5), (1, 7), (3, 8), (6, 9)]
        + list(combinations((4, 5, 6), 2))
        + list(combinations((7, 8, 9), 2)),
    )
    # Cube with one vertex expanded to a triangle.
    gs["B"] = graph(
        10,
        [(0, 1), (1, 2), (0, 2)]
        + [(i, i + 3) for i in range(3)]
        + [(i + 3, j + 6) for i in range(3) for j in range(3) if i != j]
        + [(i + 6, 9) for i in range(3)],
    )
    gs["J"] = graph(
        14,
        [(i, (i + 1) % 7) for i in range(7)]
        + [(i, i + 7) for i in range(7)]
        + [(i + 7, (i + 2) % 7 + 7) for i in range(7)],
    )
    return gs


def weak_edges(name):
    """The distinguished edges in the proof. Other edges must pass I,T,H,Z."""
    if name == "F0":
        return set(combinations(range(4), 2))
    if name == "F1":
        return {(0, 2), (0, 3), (1, 2), (1, 3)}
    if name == "F2":
        return {(0, 2)}
    return set()


def partial(h, fixed=None, outside=None, *, k=4):
    """Find a k-colouring with neighbourhood constraints at degree-three centres.

    A prescribed outside colour counts as an additional neighbour of its port.
    This routine is used for positive checks only. It tests full tuples literally.
    """
    extras = dict(outside or {})
    check(
        all(0 <= colour < k for colour in [*(fixed or {}).values(), *extras.values()]),
        "invalid prescribed colour",
    )
    n = len(h)
    rows = [list(row) for row in h]
    c = [-1] * n
    for v, colour in (fixed or {}).items():
        c[v] = colour
    for v, colour in extras.items():
        rows[v].append(len(c))
        c.append(colour)
    triples = [row for row in rows if len(row) == 3]
    incident = [
        [tuple(x for x in t if x != v) for t in triples if v in t] for v in range(n)
    ]

    def rec():
        best = None
        for v in range(n):
            if c[v] != -1:
                continue
            possible = set(range(k)) - {c[w] for w in rows[v]}
            for i, j in incident[v]:
                x, y = c[i], c[j]
                if -1 not in (x, y):
                    if x == y:
                        possible.discard(x)
                    else:
                        possible.intersection_update((x, y))
            if not possible:
                return None
            if best is None or len(possible) < len(best[1]):
                best = (v, possible)
        if best is None:
            if all(
                c[v] not in {c[w] for w in row} for v, row in enumerate(rows)
            ) and all(len({c[w] for w in row}) == 2 for row in triples):
                return tuple(c[:n])
            return None
        v, options = best
        for colour in sorted(options):
            c[v] = colour
            w = rec()
            if w is not None:
                return w
            c[v] = -1
        return None

    return rec()


def cut_edge(g, e):
    return graph(len(g), [f for f in edges_of(g) if f != e])


def delete_vertex(g, x):
    return graph(
        len(g) - 1,
        [(u - (u > x), v - (v > x)) for u, v in edges_of(g) if x not in (u, v)],
    )


def realizes(g, e, kind):
    u, v = e
    a, b, c, d = TYPES[kind]
    return partial(cut_edge(g, e), {u: a, v: c}, {u: b, v: d}) is not None


def normalize(values):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in values)


def cap(profile):
    """Append adjacent ports u,v to the two old ports x,y."""
    result = set()
    for x, u, y, v, s, t in product(range(4), repeat=6):
        if x == u or y == v or u == v or u == s or v == t:
            continue
        if not any(TYPES[k] == normalize((x, u, y, v)) for k in profile):
            continue
        if len({x, v, s}) == len({y, u, t}) == 2:
            result.add(normalize((u, s, v, t)))
    return {k for k, pat in TYPES.items() if pat in result}


def isomorphic(g, h):
    """Deterministic exact bijection search for the few small certificates."""
    if len(g) != len(h):
        return False
    mapping = {}

    def rec():
        if len(mapping) == len(g):
            return True
        v = max(
            (x for x in range(len(g)) if x not in mapping),
            key=lambda x: sum(w in mapping for w in g[x]),
        )
        for y in range(len(h)):
            if y in mapping.values() or len(h[y]) != len(g[v]):
                continue
            if all((x in g[v]) == (z in h[y]) for x, z in mapping.items()):
                mapping[v] = y
                if rec():
                    return True
                del mapping[v]
        return False

    return rec()


def run():
    gs = exceptions()
    check(
        all(not isomorphic(a, b) for a, b in combinations(gs.values(), 2)),
        "isomorphism",
    )
    for name, g in gs.items():
        info = properties(g)
        check(
            all(info[k] for k in ("cubic", "connected", "simple", "bridgeless")), name
        )
        check(not info["bipartite"], name)
        for k in (4, 5, 6):
            check(palette(g, k) is None, (name, k))
        check(unrestricted(g) is None, (name, "unrestricted"))
        weak = weak_edges(name)
        check(weak.issubset(edges_of(g)), "invalid edge list")
        for e in edges_of(g):
            for kind in "IT" if e in weak else "ITHZ":
                check(realizes(g, e, kind), (name, e, kind))
        if name in {"F0", "A", "B", "J"}:
            for e in edges_of(g):
                info2 = properties(cut_edge(g, e))
                check(info2["connected"] and info2["bridgeless"], (name, e))
            for x in range(len(g)):
                check(partial(delete_vertex(g, x)) is not None, (name, x))
        print(
            f"{name:2}  n={len(g):2}  UNSAT 4,5,6,any  "
            f"edges checked for IT={len(weak)}, ITHZ={len(edges_of(g)) - len(weak)}"
        )
    for s, t in [
        ("IT", "XHLR"),
        ("XLR", "HLRZ"),
        ("XHLR", "HLRZ"),
        ("HLRZ", "XHLRZ"),
        ("XHLRZ", "XHLRZ"),
    ]:
        check(cap(s) == set(t), ("cap", s, t))
    print(
        "PASS seven distinct bridgeless exceptions, edge and vertex deletions, cap table"
    )


if __name__ == "__main__":
    run()
