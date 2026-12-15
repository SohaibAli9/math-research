#!/usr/bin/env python3
"""Independent checks for the tree response rules and cube substitutions."""

from itertools import combinations, product

from cactus import C, X, legal, menu, node
from reductions import partial
from verify import check, edges_of, graph, graph6, palette, properties, valid


def branch_rules():
    # Keep the actual menu as a bit set of (child colour, parent colour).
    todo = [(X[i], False) for i in range(3)]
    known = set(todo)
    for a, ta in todo:
        for b, tb in list(todo):
            state = node(a, b), not (ta or tb)
            if state not in known:
                known.add(state)
                todo.append(state)
    for m, loose in todo:
        if loose:
            check(all(len(legal(m, b)) != 1 for b in C), "free choice")
        else:
            labels = {c for b in C for c in legal(m, b)}
            check(
                labels and m == menu(lambda i, b, allowed=labels: i in allowed),
                "fixed nonempty list",
            )
        check(sum(not legal(m, b) for b in range(3)) <= 1, "field parent bound")
    check(len(known) == 60, "closure size")
    print("PASS 60 rooted branch menus with their types")


def exceptional_sets():
    for key in ("C~", "GCY^B_"):
        g = graph6(key)
        n = len(g)
        edges = edges_of(g)

        def pseudoforest(mask, n=n, g=g, edges=edges):
            left = {v for v in range(n) if mask >> v & 1}
            while left:
                component = [left.pop()]
                for v in component:
                    for w in g[v]:
                        if w in left:
                            left.remove(w)
                            component.append(w)
                if sum(x in component and y in component for x, y in edges) > len(
                    component
                ):
                    return False
            return True

        pending = {s for s in range(1 << n) if pseudoforest(s)}
        for c in product(range(4), repeat=n):
            if any(c[x] == c[y] for x, y in edges):
                continue
            fail = sum(1 << v for v in range(n) if len({c[t] for t in g[v]}) != 2)
            fourth = sum(1 << v for v in range(n) if c[v] == 3)
            pending = {s for s in pending if fourth & ~s or s & fail}
        expected = set(range(15)) if n == 4 else {208, 210, 212}
        check(pending == expected, ("exceptional subsets", key, pending))
        if n == 8:
            check(valid(g, (0, 3, 3, 1, 0, 2, 1, 0), 4), "expanded K3,3 full witness")
    print("PASS exact exceptional pseudoforests in K4 and expanded K3,3")


def cube(count):
    # Replace the first count vertices of K4 by copies of a vertex-deleted cube.
    slots = {}
    edges = []
    n = 0
    for v in range(4):
        others = [u for u in range(4) if u != v]
        if v >= count:
            for u in others:
                slots[v, u] = n
            n += 1
            continue
        ports = range(n, n + 3)
        inner = range(n + 3, n + 6)
        for i, u in enumerate(others):
            slots[v, u] = ports[i]
            edges.extend((ports[i], inner[j]) for j in range(3) if j != i)
            edges.append((inner[i], n + 6))
        n += 7
    edges.extend((slots[v, w], slots[w, v]) for v, w in combinations(range(4), 2))
    return graph(n, edges)


def cube_checks():
    pole = graph(
        7,
        [(i, 3 + j) for i in range(3) for j in range(3) if i != j]
        + [(3 + j, 6) for j in range(3)],
    )
    for external in product(range(1, 4), repeat=3):
        c = partial(pole, dict.fromkeys(range(3), 0), dict(enumerate(external)))
        check(c is not None, ("cube exterior", external))
    for k in (2, 3, 4):
        g = cube(k)
        stats = properties(g)
        check(stats["cubic"] and stats["connected"] and stats["bridgeless"], stats)
        c = palette(g, 4)
        check(c is not None and valid(g, c, 4), ("cube count", k))
        print(f"PASS K4 with {k} cube substitutions, witness {''.join(map(str, c))}")


def run():
    branch_rules()
    exceptional_sets()
    cube_checks()


if __name__ == "__main__":
    run()
