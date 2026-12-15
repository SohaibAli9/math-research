#!/usr/bin/env python3
"""Constructive checks of the permutation lemma in TRIANGLES.md.

Slots are distinct nonnegative integers. Each node is a triple of slots.
Each condition is a dictionary from slot to nonzero coefficient modulo 3.
"""

from itertools import combinations, pairwise, permutations, product
from random import Random

from verify import check, edges_of, graph, valid

PERMS = tuple(permutations(range(3)))


def holds(row, c):
    return sum(a * c[v] for v, a in row.items()) % 3 != 0


def solve(nodes, pairs, rows):
    """Implement the reductions from the proof, with exhaustive local choices."""
    if not nodes:
        check(not pairs and not rows, "empty residual system")
        return {}
    node_of = {x: i for i, t in enumerate(nodes) for x in t}
    loc = {x: i for i, row in enumerate(rows) for x in row}
    check(len(loc) == sum(map(len, rows)), "overlap")
    check(
        all(
            r and sum(r.values()) % 3 == 0 and all(a % 3 for a in r.values())
            for r in rows
        ),
        "invalid condition",
    )
    mate = {x: y for a, b in pairs for x, y in ((a, b), (b, a))}
    check(len(mate) == 2 * len(pairs) and not mate.keys() & loc.keys(), "not disjoint")
    if pairs:
        i = next(i for i, t in enumerate(nodes) if sum(x in mate for x in t) == 1)
    else:
        i = next(
            (
                i
                for i, t in enumerate(nodes)
                if len({loc[x] for x in t if x in loc}) < 3
            ),
            None,
        )
        if i is None:
            return solve_cycles(nodes, rows, loc, node_of)
    t = nodes[i]
    less = nodes[:i] + nodes[i + 1 :]
    links = [(x, y) for x, y in pairs if x not in t and y not in t]
    incident = sorted({loc[x] for x in t if x in loc})
    rest = [r for j, r in enumerate(rows) if j not in incident]
    hard = next((x for x in t if x in mate), None)
    if hard is not None and len(incident) == 2:
        f, g = (v for v in t if v != hard)
        merged = {}
        for v, sign in ((f, -1), (g, 1)):
            row = rows[loc[v]]
            for x, a in row.items():
                if x != v:
                    merged[x] = sign * a * row[v] % 3
        # Discover all components touched by the proposed replacement.
        touched = {node_of[x] for x in merged}
        prev = -1
        while len(touched) != prev:
            prev = len(touched)
            for x, y in links:
                if node_of[x] in touched or node_of[y] in touched:
                    touched.update((node_of[x], node_of[y]))
        ports = {x for j in touched for x in nodes[j]}
        if set(merged) == ports - {p for link in links for p in link}:
            inner = [u for j, u in enumerate(nodes) if j in touched]
            outer = [u for j, u in enumerate(nodes) if j not in touched and j != i]
            z = solve(inner, [e for e in links if e[0] in ports], [])
            c = solve(outer, [e for e in links if e[0] not in ports], rest)
            for d in range(3):
                c.update({x: (v + d) % 3 for x, v in z.items()})
                if insert(t, rows, incident, c, hard, mate):
                    return c
            raise AssertionError("closed merge")
        rest.append(merged)
    elif len(incident) == 1:
        row = rows[incident[0]]
        hits = [v for v in t if v in row]
        if (len(hits) == 3 or (len(hits) == 2 and hard is not None)) and len(
            {row[x] % 3 for x in hits}
        ) == 1:
            new = {x: a for x, a in row.items() if x not in t}
            if hard is not None:
                new[mate[hard]] = -row[hits[0]] % 3
            rest.append(new)
    c = solve(less, links, rest)
    check(insert(t, rows, incident, c, hard, mate), "leaf extension")
    return c


def insert(t, rows, incident, c, hard=None, mate=None):
    for p in PERMS:
        c.update(zip(t, p))
        if hard is not None and c[hard] != c[mate[hard]]:
            continue
        if all(holds(rows[j], c) for j in incident):
            return True
    return False


def solve_cycles(nodes, rows, loc, node_of):
    # Find a simple incidence cycle by stopping at the first repeated vertex.
    adj = [[~loc[x] for x in t] for t in nodes]
    walk, v = [], 0
    while v not in walk:
        opts = adj[v] if v >= 0 else [node_of[x] for x in rows[~v]]
        prev = walk[-1] if walk else None
        walk.append(v)
        v = next(w for w in opts if w != prev)
    cycle = walk[walk.index(v) :]
    if cycle[0] < 0:
        cycle = cycle[1:] + cycle[:1]
    vs, es = cycle[::2], [~j for j in cycle[1::2]]
    root = es[-1]
    base = solve(nodes, [], rows[:root] + rows[root + 1 :])
    if holds(rows[root], base):
        return base

    def repair(c, j):
        t = nodes[vs[j]]
        test = c.copy()
        return test if insert(t, rows, [loc[x] for x in t], test) else None

    def swap(c, j, skip):
        t = nodes[vs[j]]
        x, y = [x for x in t if loc[x] != skip]
        c[x], c[y] = c[y], c[x]

    fixed = repair(base, 0)
    if fixed:
        return fixed
    for change in (False, True):
        c = base.copy()
        if change:
            swap(c, 0, root)
        for j in reversed(range(1, len(vs))):
            fixed = repair(c, j)
            if fixed:
                return fixed
            if j > 1:
                other = next(
                    r
                    for r in {loc[x] for x in nodes[vs[j]]}
                    if r not in (es[j], es[j - 1])
                )
                swap(c, j, other)
    raise AssertionError("cycle contradiction")


def test(nodes, pairs, rows):
    c = solve(nodes, pairs, rows)
    check(all({c[v] for v in t} == {0, 1, 2} for t in nodes), "permutation")
    check(all(c[x] == c[y] for x, y in pairs), "pair")
    check(all(holds(row, c) for row in rows), "linear condition")


def choose_forest(options, node_of):
    """Shortest augmenting paths for the graphic transversal in TRIANGLES.md."""
    chosen = []
    for new in range(len(options)):
        adj = {v: [] for v in node_of.values()}
        for j, (x, y) in enumerate(chosen):
            a, b = node_of[x], node_of[y]
            adj[a].append((b, j))
            adj[b].append((a, j))
        queue, pred = [new], {new: None}
        found = None
        for i in queue:
            for x, y in options[i]:
                a, b = node_of[x], node_of[y]
                walk, back = [a], {a: None}
                for u in walk:
                    for w, j in adj[u]:
                        if w not in back:
                            walk.append(w)
                            back[w] = (u, j)
                if b not in back:
                    found = (i, (x, y))
                    break
                while b != a:
                    b, j = back[b]
                    if j not in pred:
                        pred[j] = (i, (x, y))
                        queue.append(j)
            if found:
                break
        check(found is not None, "no forest transversal")
        chosen.append(None)
        while found:
            i, e = found
            chosen[i] = e
            found = pred[i]
        # Check acyclicity independently of the exchange implementation.
        labels = {v: v for v in node_of.values()}
        for x, y in chosen:
            a, b = labels[node_of[x]], labels[node_of[y]]
            check(a != b, "forest cycle")
            labels = {v: (a if w == b else w) for v, w in labels.items()}
    return chosen


def colour_from_triangles(g, selected):
    """Given the disjoint triangles in the theorem, return the actual colours."""
    nodes = [tuple(t) for t in selected]
    node_of = {v: i for i, t in enumerate(nodes) for v in t}
    check(
        all(
            len(t) == 3 and all(x in g[y] for x, y in combinations(t, 2)) for t in nodes
        ),
        "not triangles",
    )
    check(
        len(node_of) == 3 * len(nodes) and all(len(row) == 3 for row in g), "partition"
    )
    rows = [
        {x: 1, y: 2}
        for x, y in edges_of(g)
        if x in node_of and y in node_of and node_of[x] != node_of[y]
    ]
    leftover = set(range(len(g))) - set(node_of)
    pieces, groups, options = [], [], []
    while leftover:
        root = min(leftover)
        order = [root]
        leftover.remove(root)
        for v in order:
            for w in g[v]:
                if w in leftover:
                    order.append(w)
                    leftover.remove(w)
        check(len(order) <= 3, "component too large")
        parts = {v: [w for w in g[v] if w in node_of] for v in order}
        pieces.append(order)
        all_ports = [x for t in parts.values() for x in t]
        if len(order) == 1:
            check(len({node_of[p] for p in all_ports}) >= 2, "K4 component")
            rows.append({x: 1 for x in all_ports})
            continue
        if len(order) == 2:
            opts = list(product(parts[order[0]], parts[order[1]]))
        else:
            check(len(all_ports) == 5, "expected three-vertex path")
            center = next(v for v in order if len(parts[v]) == 1)
            opts = [
                (parts[center][0], x) for v in order if v != center for x in parts[v]
            ]
        options.append(
            [
                (x, y)
                for x, y in opts
                if node_of[x] != node_of[y]
                and (
                    len(order) == 2
                    or len({node_of[t] for t in all_ports if t not in (x, y)}) > 1
                )
            ]
        )
        groups.append(all_ports)
    pairs = choose_forest(options, node_of)
    for (x, y), ports in zip(pairs, groups):
        remaining = [v for v in ports if v not in (x, y)]
        rows.append(dict(zip(remaining, (1, 2) if len(remaining) == 2 else (1, 1, 1))))
    c = solve(nodes, pairs, rows)
    for piece in pieces:
        for vals in product(range(3), repeat=len(piece)):
            c.update(zip(piece, vals))
            if all(
                len({c[w] for w in g[v]}) == 2 and all(c[v] != c[w] for w in g[v])
                for v in piece
            ):
                break
        else:
            raise AssertionError("cannot fill residual path")
    answer = tuple(c[i] for i in range(len(g)))
    check(valid(g, answer, 3), "constructed triangle colouring")
    return answer


def samples(rng):
    # Complete the free ports of disjoint triangles with paths of all
    # allowed orders. Every test is checked from the final adjacency list.
    for n in range(2, 42):
        selected = [(3 * i, 3 * i + 1, 3 * i + 2) for i in range(n)]
        es = [e for t in selected for e in combinations(t, 2)]
        size = 3 * n
        loose = list(range(size))
        while True:
            rng.shuffle(loose)
            parts = []
            at = 0
            while at < len(loose):
                left = len(loose) - at
                k = rng.choice([j for j in (2, 3, 4, 5) if j <= left and left - j != 1])
                part = loose[at : at + k]
                if k <= 3 and len({x // 3 for x in part}) == 1:
                    break
                parts.append(part)
                at += k
            if at == len(loose):
                break
        for t in parts:
            if len(t) == 2:
                es.append(tuple(t))
                continue
            path_nodes = list(range(size, size + len(t) - 2))
            size += len(path_nodes)
            es.extend(pairwise(path_nodes))
            es.extend(zip(t, [path_nodes[0]] + path_nodes + [path_nodes[-1]]))
        colour_from_triangles(graph(size, es), selected)
    print("PASS triangle construction: 40 fixed-seed cubic graphs")


def run():
    # A proposed merge would consume all slots of the third node.
    test(
        [(0, 1, 2), (3, 4, 5), (6, 7, 8)], [(0, 3)], [{1: 1, 6: 2}, {2: 1, 7: 1, 8: 1}]
    )
    # Small incidence cycles and repeated clauses on different slots.
    test([(0, 1, 2), (3, 4, 5)], [], [{i: 1, i + 3: 2} for i in range(3)])
    rng = Random(538722)
    accepted = 0
    for _ in range(1000):
        n = rng.randrange(2, 31)
        nodes = [tuple(range(3 * i, 3 * i + 3)) for i in range(n)]
        slots = [list(t) for t in nodes]
        pairs = []
        for i in range(1, n):
            js = [j for j in range(i) if slots[j]]
            if js and rng.randrange(2):
                pairs.append((slots[i].pop(), slots[rng.choice(js)].pop()))
        loose = [v for remaining in slots for v in remaining]
        rng.shuffle(loose)
        rows = []
        while len(loose) >= 2:
            k = rng.choice([size for size in (2, 3) if size <= len(loose)])
            t, loose = loose[-k:], loose[:-k]
            if k == 3 and len({x // 3 for x in t}) == 1:
                continue
            rows.append(dict(zip(t, (1, 1, 1) if k == 3 else (1, 2))))
        test(nodes, pairs, rows)
        accepted += 1
    print(
        f"PASS permutation solver: two controls and {accepted} fixed-seed forest systems"
    )
    samples(rng)


if __name__ == "__main__":
    run()
