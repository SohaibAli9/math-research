#!/usr/bin/env python3
"""Independent finite tests for BIPARTITE.md and EXPANSION.md."""

from reductions import TYPES, cut_edge, delete_vertex, normalize, partial
from verify import check, edges_of, graph, graph6, properties

HEAWOOD = "M???FAW`agD_K_Q_?"
# This graph has both signs, but deleting one particular edge kills the variation.
NEAR = "U?????????[?e?T?CW@@_?i?@W?WOAS??P_?`C??"


def parts(g):
    side = {0: 0}
    queue = [0]
    for v in queue:
        for u in g[v]:
            if u not in side:
                queue.append(u)
                side[u] = 1 - side[v]
            check(side[u] != side[v], "not bipartite")
    check(len(queue) == len(g), "not connected")
    return [sorted(v for v in side if side[v] == k) for k in (0, 1)]


def matchings(g, X, Y):
    """Matchings represented by permutations X to Y and their inversion parity."""
    rank = {v: i for i, v in enumerate(Y)}

    def rec(p, mask, s):
        if len(p) == len(X):
            yield dict(zip(X, p)), s
            return
        for u in g[X[len(p)]]:
            b = 1 << rank[u]
            if not mask & b:
                yield from rec(p + (u,), mask | b, s ^ ((mask // b).bit_count() % 2))

    yield from rec((), 0, 0)


def binary_patterns(g, V, W):
    """Possible colour relationships on rows W with all other rows nonconstant."""
    indices = {v: i for i, v in enumerate(V)}
    rows = {w: sum(1 << indices[x] for x in g[w]) for w in W}
    data = {(x, w): {} for w in W for x in g[w]}
    for p in range(1 << (len(V) - 1)):
        failed = [w for w, s in rows.items() if p & s in (0, s)]
        if len(failed) > 1:
            continue
        for w in failed or W:
            for x in g[w]:
                bit = 1 << indices[x]
                mask = rows[w] ^ bit
                key = (
                    "mono"
                    if failed
                    else ("single" if p & mask in (0, mask) else "split")
                )
                data[x, w].setdefault(key, {v: (p >> indices[v]) & 1 for v in V})
    return data


def marked(g, x, y):
    p = len(g)
    return graph(p + 1, [e for e in edges_of(g) if set(e) != {x, y}] + [(x, p), (y, p)])


def proper_partial(h, c):
    return (
        len(h) == len(c)
        and set(c) <= set(range(4))
        and all(
            c[v] not in {c[u] for u in row}
            and (len(row) < 3 or len({c[u] for u in row}) == 2)
            for v, row in enumerate(h)
        )
    )


def direct_witness(g, x, y, A, B):
    """Build the split or monochrome witness over disjoint palettes from Section 3."""
    for u, v, D, F in [(x, y, A, B), (y, x, B, A)]:
        split = F.get("split")
        c = D.get("mono", D.get("single"))
        if c is None:
            continue
        if split is not None:
            t = 3 - split[v]
        elif "mono" in D:
            split = F.get("mono", F.get("single"))
            if split is None:
                continue
            t = 1 - c[u]
        else:
            continue
        labels = c | {a: b + 2 for a, b in split.items()}
        return [labels[i] for i in range(len(g))] + [t]


def test_one(g):
    check(all(properties(cut_edge(g, e))["bridgeless"] for e in edges_of(g)), "3-edge")
    X, Y = parts(g)
    m = list(matchings(g, X, Y))
    A = binary_patterns(g, X, Y)
    B = binary_patterns(g, Y, X)
    total = rare = 0
    varying = len({p for _, p in m}) == 2
    for x in X:
        for y in g[x]:
            a, b = A[x, y], B[y, x]
            avoiding = [(d, p) for d, p in m if d[x] != y]
            # Inverse image of y in a matching choosing any edge other than xy.
            rows = [(d[x], next(u for u in X if d[u] == y), p) for d, p in avoiding]
            check(len({(v, u) for v, u, _ in rows}) == 4, "simultaneous choices")
            mixed = len({p for _, _, p in rows}) == 2
            check(("split" in a) == mixed == ("split" in b), "unsigned criterion")
            u0 = next(u for u in g[y] if u != x)
            v0 = next(v for v in g[x] if v != y)
            for db, z in (
                (a, {p ^ (u == u0) for v, u, p in rows}),
                (b, {p ^ (v == v0) for v, u, p in rows}),
            ):
                check(
                    bool(db.keys() & {"mono", "single"}) == (len(z) == 2),
                    "signed criterion",
                )
            h = marked(g, x, y)
            if varying and not mixed:
                rare += 1
            witness = direct_witness(g, x, y, a, b)
            if not witness:
                check(not mixed, "Case 1")
                witness = partial(h)
            check(witness is not None and proper_partial(h, witness), (x, y))
            total += 1
    return total, rare


def check_heawood_port():
    g = graph6(HEAWOOD)
    x, y = 0, 7
    z = len(g)
    ports = [v for v in g[y] if v != x]
    h = marked(g, x, y)
    c = partial(h, {x: 0, y: 0, z: 1, ports[0]: 2, ports[1]: 2}, k=3)
    check(c is not None and proper_partial(h, c), "Heawood boundary")
    # Also test the local two-cut prescriptions under relabelling.

    for p in [(0, 2, 1, 0), (1, 2, 0, 1), (0, 3, 1, 0)]:
        check(normalize(p) == TYPES["L"], "marked rails or rung")
    check(all(len(set(row)) == 2 for row in ((0, 0, 2), (1, 1, 2))), "marked rung")
    # Representative prescriptions for a marked Heawood pole with a third externally fixed colour.
    for a, b in [(1, 1), (1, 2)]:
        for p in (1, 2):
            pole = delete_vertex(g, y)
            check(
                partial(
                    pole,
                    {ports[0]: 0, ports[1]: 0, x: p},
                    {ports[0]: a, ports[1]: b, x: 0},
                    k=3,
                )
                is not None,
                "pole",
            )


def run():
    check_heawood_port()
    cube = "G?zTb_"
    counts = [test_one(graph6(h)) for h in ["EFz_", cube, HEAWOOD, NEAR]]
    check(sum(n for n, k in counts) == 75 and sum(k for n, k in counts) == 1, counts)
    # A single sign change can make the edge-deleted matrix sign-nonsingular.
    # This is the regression example for the four-vertex piece of ADJACENT.md.
    small = graph6("O????B_eCKIGL?R?CW?U?")
    check(test_one(small) == (24, 0), "order 16 test")
    x, y = parts(small)
    ms = [(d, p) for d, p in matchings(small, x, y) if d[2] != 14]
    check(
        {s for d, s in ms} == {0, 1} and len({s ^ (d[6] == 14) for d, s in ms}) == 1,
        "one flip",
    )
    print(
        "PASS signed tests and 99 single subdivisions, including exceptional cases at orders 16 and 22"
    )


if __name__ == "__main__":
    run()
