#!/usr/bin/env python3
"""Independent local checks for TRIANGLES.md and MATCHING.md.

Uses literal exhaustive tests of the finite rules. The arguments for
arbitrary sizes are in the proofs and do not rely on samples.
"""

from itertools import combinations, pairwise, permutations, product

from reductions import exceptions
from verify import check, edges_of, graph6

V = (0, 1, 2)


def triangle_checks():
    for bans in product(V, repeat=3):
        avoiding = [w for w in permutations(V) if all(x != y for x, y in zip(w, bans))]
        check(bool(avoiding) == (len(set(bans)) > 1), ("Hall", bans))
    for fixed, f, g in product(V, repeat=3):
        free = [x for x in V if x != fixed]
        ok = any(a != f and b != g for a, b in permutations(free))
        check(ok == (f != g or f == fixed), ("leaf", fixed, f, g))
    count = 0
    for a, b, d in product(V, repeat=3):
        if b == d:
            continue
        check(
            any(
                y not in {a, b}
                and z not in {a, d}
                and len({a, b, z}) == len({a, d, y}) == 2
                for y, z in permutations(V, 2)
            ),
            ("pair", a, b, d),
        )
        count += 1
    print(f"PASS permutation and leaf rules, {count} residual edge patterns")
    count = 0
    for a, b, c, d in product(V, repeat=4):
        if len({b, c, d}) != 2:
            continue
        mu = (-c - d) % 3
        z = b if a != b else min(set(V) - {a, mu})
        y = min(set(V) - {a, z})
        w = mu if c != d else min(set(V) - {c, z})
        for colour, row in [(y, (a, b, z)), (z, (a, y, w)), (w, (c, d, z))]:
            check(colour not in row and len(set(row)) == 2, ("path", a, b, c, d))
        count += 1
    print(f"PASS all {count} residual three-vertex path patterns")


def longer_paths():
    # Build the set of extendible attachment words directly, independently
    # of the formulas in PATHS.md. Entries 0,1 attach to the first vertex,
    # then one at each internal vertex, and the last two at the final vertex.
    for n in (4, 5):
        allowed = set()
        for inner in product(V, repeat=n):
            if any(a == b for a, b in pairwise(inner)):
                continue
            local = []
            for i, z in enumerate(inner):
                seats = inner[max(i - 1, 0) : i] + inner[i + 1 : i + 2]
                local.append(
                    [
                        w
                        for w in product(V, repeat=3 - len(seats))
                        if z not in w and len(set(w + seats)) == 2
                    ]
                )
            for w in product(*local):
                allowed.add(sum(w, ()))
        hypotheses = []
        for word in product(V, repeat=n + 2):
            a, b, c = word[:3]
            d, e, f = word[-3:]
            if n == 4:
                default = a == c and e == d and b != f
                alternate = c == d and (a + b - e - f) % 3 != 0
            else:
                m = word[3]
                default = a == c and e == d and (b + m + f) % 3 != 0
                alternate = c == m and e == d and (a + b + f) % 3 != 0
            if default or alternate:
                hypotheses.append(word)
                check(word in allowed, ("path rule", n, word))
        check(len(allowed) < 3 ** (n + 2), "nonvacuous extension test")
        print(
            f"PASS P{n}: {len(hypotheses)} patterns under the two rules, "
            f"{len(allowed)} extendible patterns in total"
        )


def groups(items):
    if not items:
        yield ()
        return
    x, *rest = items
    for k in (1, 2):
        for choices in combinations(rest, k):
            for more in groups([y for y in rest if y not in choices]):
                yield ((x, *choices),) + more


def graph_checks():
    for x, y in product((-1, 1), repeat=2):
        impossible = not any(all((v + d) % 3 for v in (0, x, y)) for d in (-1, 1))
        check(impossible == (x == -y), "critical local signs")
    for k in range(2, 13):
        for init in product((-1, 1), repeat=k - 1):
            t = init
            for _ in range(k - 1):
                t = tuple(-x for x in t[1:]) + t[:1]
            check(t == tuple((-1) ** (k - 2) * x for x in init), ("rotation", k))
    print("PASS defect signs and full-tour identity through cycle length 12")
    # Include parallel edges, a disconnected multigraph, a nonbipartite
    # prism, and the bipartite K3,3. Groupings may mix components.
    types = [
        [(0, 1)] * 3,
        [(0, 1), (2, 3)] * 3,
        [(0, 1), (2, 3)] * 2 + [(1, 2), (3, 0)],
        edges_of(graph6("C~")),
        edges_of(graph6("EFz_")),
        edges_of(graph6("EUxo")),
    ]
    tested = 0
    for es in types:
        rows = [
            tuple(i for i, e in enumerate(es) if v in e)
            for v in range(max(max(e) for e in es) + 1)
        ]
        check(all(len(row) == 3 for row in rows), "test degree")
        pool = [
            c
            for c in product(V, repeat=len(es))
            if all(len({c[i] for i in row}) == 2 for row in rows)
        ]
        for grouping in groups(list(range(len(es)))):
            check(
                any(all(len({c[i] for i in g}) == 2 for g in grouping) for c in pool),
                (es, grouping),
            )
            tested += 1
    print(f"PASS {tested} pair/triple groupings across six multigraphs")
    for i in (2, 3):
        g = exceptions()[f"F{i}"]
        s = {3} | {6 * j + v for j in range(i) for v in (6, 7, 8)}
        check(all(s.isdisjoint(g[v]) for v in s), "independence")
        ds = {len(set(row) - s) for v, row in enumerate(g) if v not in s}
        check(ds == {0, 1}, "relaxation")
    print("PASS negative controls F2 and F3 for the isolated-vertex relaxation")


if __name__ == "__main__":
    triangle_checks()
    longer_paths()
    graph_checks()
