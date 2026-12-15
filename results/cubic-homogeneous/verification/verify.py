#!/usr/bin/env python3
"""Exact 2-homogeneous colouring checks. Python 3.10+, standard library only."""

import argparse
import json
from itertools import combinations, product
from pathlib import Path

EXAMPLES = {
    "F0": "C~",
    "F1": "I^?G[PC?w",
    "F2": "OV?G[PC?w??@?BOAC?_?F",
    "F3": "UF?G[PC?w??@?BOAC?_?F?????G??[??O_?C???w",
    "A": "Il_gY?P?w",
    "B": "I{O_WgW?w",
    "J": "MhCKK@?GO`@A@Q?h?",
    "K33": "EFz_",
    "prism": "EUxo",
}


def graph(n, edges):
    """Undirected graph on 0,...,n-1. Reject invalid input before set conversion."""
    if type(n) is not int or n < 0:
        raise ValueError("invalid order")
    adj = [set() for _ in range(n)]
    for x, y in edges:
        if any(type(i) is not int or not 0 <= i < n for i in (x, y)):
            raise ValueError("invalid vertex")
        if x == y or x in adj[y]:
            raise ValueError("loop or repeated edge")
        adj[x].add(y)
        adj[y].add(x)
    return tuple(tuple(sorted(row)) for row in adj)


def graph6(s):
    """Decode small graph6 (order at most 62), including its padding check."""
    codes = [ord(c) - 63 for c in s.strip().removeprefix(">>graph6<<")]
    if not codes or any(not 0 <= c <= 63 for c in codes) or codes[0] == 63:
        raise ValueError("expected small graph6")
    n = codes[0]
    m = n * (n - 1) // 2
    bits = [(c >> j) & 1 for c in codes[1:] for j in reversed(range(6))]
    if len(bits) != 6 * ((m + 5) // 6) or any(bits[m:]):
        raise ValueError("incorrect graph6 length or padding")
    pairs = ((u, v) for v in range(n) for u in range(v))
    return graph(n, (e for e, bit in zip(pairs, bits) if bit))


def edges_of(g):
    return [(v, w) for v, row in enumerate(g) for w in row if v < w]


def properties(g):
    """Use literal edge deletion to detect bridges, even for disconnected graphs."""
    if graph(len(g), edges_of(g)) != g:
        raise ValueError("invalid adjacency list")

    def reach(start, omit=None):
        queue = [start]
        seen = {start}
        for v in queue:
            for w in g[v]:
                if w not in seen and (min(v, w), max(v, w)) != omit:
                    seen.add(w)
                    queue.append(w)
        return seen

    bridges = [(v, w) for v, w in edges_of(g) if w not in reach(v, (v, w))]
    side = {}
    bipartite = True
    for start in range(len(g)):
        if start in side:
            continue
        queue = [start]
        side[start] = 0
        for v in queue:
            for w in g[v]:
                if w not in side:
                    side[w] = 1 - side[v]
                    queue.append(w)
                elif side[w] == side[v]:
                    bipartite = False
    return {
        "order": len(g),
        "size": len(edges_of(g)),
        "simple": True,
        "cubic": all(len(row) == 3 for row in g),
        "connected": bool(g) and len(reach(0)) == len(g),
        "bridgeless": not bridges,
        "bridges": bridges,
        "bipartite": bipartite,
    }


def valid(g, c, k=None):
    """Check a concrete witness literally against the two defining conditions."""
    return (
        len(c) == len(g)
        and all(type(x) is int and x >= 0 and (k is None or x < k) for x in c)
        and all(
            c[v] not in {c[u] for u in row} and len({c[u] for u in row}) == 2
            for v, row in enumerate(g)
        )
    )


def require_cubic(g):
    if any(len(row) != 3 for row in g):
        raise ValueError("the solvers require a cubic graph")


def palette(g, k, *, surjective=False):
    """Return a colouring with at most k colours, or None after exhaustive search."""
    require_cubic(g)
    if type(k) is not int or k < 0:
        raise ValueError("invalid palette size")
    n = len(g)
    if surjective and k > n:
        return None
    k = min(n, k)
    c = [-1] * n
    pairs = [[tuple(x for x in g[w] if x != v) for w in g[v]] for v in range(n)]

    def search(used, remaining):
        if surjective and used + remaining < k:
            return None
        if not remaining:
            return tuple(c) if valid(g, c, k) else None
        # Unused colours are interchangeable. Allow one new name.
        available = (1 << min(k, used + 1)) - 1
        best = None
        for v, row in enumerate(g):
            if c[v] != -1:
                continue
            mask, seen = available, 0
            for w in row:
                if c[w] != -1:
                    mask &= ~(1 << c[w])
                    seen += 1
            for x, y in pairs[v]:
                a, b = c[x], c[y]
                if a != -1 and b != -1:
                    seen += 2
                    if a == b:
                        mask &= ~(1 << a)
                    else:
                        mask &= (1 << a) | (1 << b)
            if not mask:
                return None
            option = (mask.bit_count(), -seen, v, mask)
            if best is None or option < best:
                best = option
        _, _, v, mask = best
        while mask:
            bit = mask & -mask
            mask -= bit
            c[v] = bit.bit_length() - 1
            witness = search(max(used, c[v] + 1), remaining - 1)
            if witness is not None:
                return witness
            c[v] = -1
        return None

    return search(0, n)


def unrestricted(g):
    """Return a witness for an arbitrary palette, or exhaust all necessary merges."""
    require_cubic(g)
    edges = edges_of(g)

    def visit(labels):
        forbidden = set()
        for u, v in edges:
            a, b = labels[u], labels[v]
            if a == b:
                return None
            forbidden.add((min(a, b), max(a, b)))
        pending = []
        for row in g:
            colours = sorted({labels[v] for v in row})
            if len(colours) == 1:
                return None
            if len(colours) == 2:
                forbidden.add(tuple(colours))  # do not collapse to monochrome
            else:
                pending.append(colours)
        if not pending:
            names = {x: i for i, x in enumerate(sorted(set(labels)))}
            result = tuple(names[x] for x in labels)
            if not valid(g, result):
                raise AssertionError("invalid equality-search output")
            return result
        # A completion must merge one of these pairs. Merges are permanent.
        choices = min(
            ([p for p in combinations(t, 2) if p not in forbidden] for t in pending),
            key=len,
        )
        for a, b in choices:
            sol = visit(tuple(a if x == b else x for x in labels))
            if sol is not None:
                return sol
        return None

    return visit(tuple(range(len(g))))


def check(ok, msg):
    if not ok:
        raise AssertionError(msg)


def self_test():
    k4 = graph(4, combinations(range(4), 2))
    k33 = graph(6, product(range(3), range(3, 6)))
    prism = graph(
        6,
        [
            *combinations(range(3), 2),
            *combinations(range(3, 6), 2),
            (0, 3),
            (1, 4),
            (2, 5),
        ],
    )
    check(graph6("C~") == k4, "graph6")
    check(
        properties(k33)["bipartite"] and not properties(prism)["bipartite"],
        "bipartiteness",
    )
    for g, minimum in [(k4, None), (k33, 4), (prism, 3), ((), 0)]:
        check(properties(g)["bridgeless"], "unexpected bridge")
        check(properties(g)["connected"] == bool(g), "connectivity")
        for k in range(len(g) + 1):
            exists = any(valid(g, c, k) for c in product(range(k), repeat=len(g)))
            witness = palette(g, k)
            check(exists == (minimum is not None and k >= minimum), "brute force")
            check((witness is not None) == exists, "palette decision")
            check(witness is None or valid(g, witness, k), "palette witness")
        witness = unrestricted(g)
        check((witness is not None) == (minimum is not None), "unrestricted decision")
        check(witness is None or valid(g, witness), "unrestricted witness")
    # Two prisms, each subdivided on one triangle edge, joined at the subdivisions.
    block = [e for e in edges_of(prism) if e != (0, 1)] + [(0, 6), (1, 6)]
    both = block + [(x + 7, y + 7) for x, y in block]
    check(not properties(graph(14, both))["connected"], "two components")
    joined = graph(14, both + [(6, 13)])
    check(properties(joined)["bridges"] == [(6, 13)], "bridge control")
    check(
        unrestricted(joined) is None and palette(joined, 14) is None,
        "prism obstruction",
    )
    for edges in [[(0, 0)], [(0, 1), (1, 0)], [(0, 2)], [(-1, 1)]]:
        try:
            graph(2, edges)
        except ValueError:
            continue
        raise AssertionError("accepted malformed graph")
    check(palette(k33, 5) is not None, "optional fifth label")
    check(palette(k33, 5, surjective=True) is None, "K3,3 cannot use a fifth label")
    check(palette(k33, 4, surjective=True) is not None, "K3,3 uses four labels")
    print("PASS controls: empty, K4, K3,3, prism, subdivided prisms, invalid inputs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument(
        "--json", type=Path, help="file with n, edges, optional witness"
    )
    source.add_argument("--graph6", help="one small graph6 string")
    source.add_argument("--example", choices=sorted(EXAMPLES), help="one named example")
    source.add_argument(
        "--suite", action="store_true", help="run the bundled small proof checks"
    )
    parser.add_argument(
        "--surjective", action="store_true", help="require every palette label to occur"
    )
    parser.add_argument("--colours", type=int, nargs="+", default=[3, 4, 5, 6])
    args = parser.parse_args()
    if args.json is None and args.graph6 is None and args.example is None:
        self_test()
        if args.suite:
            import abelian
            import bipartite
            import branches
            import cactus
            import cactus_colour
            import certify
            import covers
            import cyclic
            import double
            import expansion
            import fall_lifts
            import grouped
            import lemmas
            import lifts
            import limitations
            import links
            import moments
            import petersen
            import prism_lifts
            import recolouring
            import reductions
            import replacement
            import trails
            import triangles

            for name, g in reductions.exceptions().items():
                check(g == graph6(EXAMPLES[name]), (name, "example mismatch"))
            reductions.run()
            petersen.run()
            prism_lifts.run()
            abelian.check_columns()
            abelian.check_flex_table()
            abelian.check_templates()
            abelian.verify_file()
            lemmas.triangle_checks()
            lemmas.longer_paths()
            lemmas.graph_checks()
            triangles.run()
            grouped.run()
            recolouring.run()
            bipartite.run()
            branches.run()
            covers.run()
            cyclic.run()
            expansion.run()
            double.run()
            replacement.run()
            cactus.run()
            cactus_colour.run()
            lifts.run()
            fall_lifts.run()
            limitations.run()
            links.local()
            moments.run()
            trails.run()
            certify.run()
        return
    if args.json is not None:
        obj = json.loads(args.json.read_text())
        g = graph(obj["n"], obj["edges"])
        if "witness" in obj:
            check(valid(g, obj["witness"]), "invalid supplied witness")
            print("supplied witness validated, colours =", len(set(obj["witness"])))
    else:
        g = graph6(EXAMPLES[args.example] if args.example else args.graph6)
    print(json.dumps(properties(g)))
    for k in args.colours:
        c = palette(g, k, surjective=args.surjective)
        mode = "exactly" if args.surjective else "at most"
        print(f"{mode} {k}:", "UNSAT" if c is None else f"SAT {c}")
    c = unrestricted(g)
    print("unrestricted:", "UNSAT" if c is None else f"SAT {c}")


if __name__ == "__main__":
    main()
