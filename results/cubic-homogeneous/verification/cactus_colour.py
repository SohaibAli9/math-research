#!/usr/bin/env python3
"""Construct a partial 4-solution when the degree-three subgraph is a cactus.

The plan chooses binary terminal colours. A separate exact dynamic program
then fills in the cactus. It does not need to guess which of the local
promises in CACTUS.md will be used.
"""

from collections import defaultdict
from itertools import product
from random import Random

from cactus import IDENTITY, PAIRS, C, X, append, image, legal, node, parent, transition
from triangles import choose_forest
from verify import check, edges_of, graph


def components(adj):
    unseen = set(adj)
    while unseen:
        walk = [unseen.pop()]
        for v in walk:
            for w in adj[v]:
                if w in unseen:
                    unseen.remove(w)
                    walk.append(w)
        yield walk


def rings(adj):
    """Fundamental cycles of a spanning forest, rejecting any overlap."""
    up = {}
    depth = {}
    result = []
    taken = set()
    for comp in components(adj):
        root = comp[0]
        up[root] = None
        depth[root] = 0
        q = [root]
        for v in q:
            for w in adj[v]:
                if w not in up:
                    up[w] = v
                    depth[w] = depth[v] + 1
                    q.append(w)
                elif v < w and up[v] != w and up[w] != v:
                    a, b = [v], [w]
                    while a[-1] != b[-1]:
                        if depth[a[-1]] >= depth[b[-1]]:
                            a.append(up[a[-1]])
                        else:
                            b.append(up[b[-1]])
                    cycle = a + b[-2::-1] if len(b) > 1 else a
                    if taken.intersection(cycle):
                        raise ValueError("the degree-three subgraph is not a cactus")
                    taken.update(cycle)
                    result.append(cycle)
    return result


def layout(g):
    high = {v for v, row in enumerate(g) if len(row) == 3}
    adj = {v: [u for u in g[v] if u in high] for v in high}
    low = {
        v: [u for u in nbr if u not in high] for v, nbr in enumerate(g) if v not in high
    }
    chains = []
    for comp in components(low):
        links = [(v, w) for w in comp for v in g[w] if v in high]
        if links:
            chains.append((comp, links))
    cycles = rings(adj)
    ordinary = high - set().union(*cycles)
    groups = cycles + [[v] for v in sorted(ordinary)]
    block = {v: j for j, vs in enumerate(groups) for v in vs}
    exits = [
        [(v, w) for v in vs for w in g[v] if block.get(w) != j]
        for j, vs in enumerate(groups)
    ]
    neighbours = {
        j: [block[w] for v, w in links if w in high] for j, links in enumerate(exits)
    }
    order = []
    above = {}
    slots = {}
    for comp in components(neighbours):
        r = min(comp, key=lambda j: (len(groups[j]) == 1, len(neighbours[j])))
        above[r] = None
        todo = [r]
        for j in todo:
            order.append(j)
            if above[j] is not None and len(groups[j]) > 1:
                k = groups[j].index(above[j])
                groups[j] = groups[j][k:] + groups[j][:k]
                exits[j] = exits[j][k:] + exits[j][:k]
            slots[j] = []
            for v, w in exits[j]:
                k = block.get(w)
                if k is None:
                    slots[j].append((v, w))
                elif k not in above:
                    above[k] = w
                    todo.append(k)
                    slots[j].append(k)
    return chains, groups, order, above, slots


def assign(chains, groups, order, above, slots):
    """Construct the equality constraints and the signed nonconstant rows."""
    info = {}
    equal = set()
    rows = []
    for j in reversed(order):
        children = [info[t] if isinstance(t, int) else ("literal", t) for t in slots[j]]
        kinds = [a for a, _ in children]
        raw = [p for k, p in children if k == "literal"]
        single = [p for k, p in children if k == "single"]
        pairs = [p for k, p in children if k == "pair"]
        root = above[j] is None
        if len(groups[j]) == 1:
            if len(raw) == 3:
                check(root, "isolated node")
                rows.append([(p, 0) for p in raw])
            elif len(raw) == 2:
                pair = tuple(raw)
                equal.add(pair)
                info[j] = ("pair", pair)
            elif raw:
                info[j] = ("single", raw[0])
            else:
                info[j] = ("free", None)
        elif root:
            if len(groups[j]) % 2 and raw and "free" not in kinds:
                row = [(p, 0) for p in raw] + [(p, 1) for p in single]
                if pairs:
                    equal.remove(pairs[0])
                    row.extend((p, 0) for p in pairs[0])
                rows.append(row)
        elif raw:
            info[j] = ("literal", raw[0])
        elif "free" in kinds:
            info[j] = ("free", None)
        elif single:
            info[j] = ("single", single[0])
        else:
            info[j] = ("pair", pairs[0])
    # Each link identifies two bit occurrences. A row is allowed to use a
    # position only if it was not already used up in a planned equality.
    links = {p: [] for _, ends in chains for p in ends}
    for _, ends in chains:
        if len(ends) == 2:
            a, b = ends
            links[a].append(b)
            links[b].append(a)
    for a, b in equal:
        links[a].append(b)
        links[b].append(a)
    group = {p: q[0] for q in components(links) for p in q}
    identities = {(p, s): group[p] for row in rows for p, s in row}
    check(all(len(row) >= 3 for row in rows), "short row")
    check(len(identities) == sum(map(len, rows)), "repeated position")
    totals = defaultdict(int)
    for v in identities.values():
        totals[v] += 1
    check(all(k <= 2 for k in totals.values()), "incidence count")
    pairs = choose_forest(
        [
            [(row[0], x) for x in row[1:] if identities[x] != identities[row[0]]]
            for row in rows
        ],
        identities,
    )
    tree = defaultdict(list)
    for (a, x), (b, y) in pairs:
        u, v = group[a], group[b]
        tree[u].append((v, 1 ^ x ^ y))
        tree[v].append((u, 1 ^ x ^ y))
    values = {}
    for p in group.values():
        if p in values:
            continue
        values[p] = 0
        queue = [p]
        for u in queue:
            for v, x in tree[u]:
                if v not in values:
                    values[v] = values[u] ^ x
                    queue.append(v)
    labels = {a: values[b] for a, b in group.items()}
    for row in rows:
        check(len({labels[v] ^ s for v, s in row}) == 2, "constant row")
    return labels


def circle(menus, first):
    for start, (_, c) in enumerate(PAIRS):
        if first is not None and c != first:
            continue
        path = [1 << start]
        for m in menus:
            path.append(image(transition(m), path[-1]))
        if not path[-1] & path[0]:
            continue
        current = start
        word = []
        sides = []
        for i in reversed(range(len(menus))):
            j = next(
                j
                for j, k in enumerate(transition(menus[i]))
                if path[i] >> j & 1 and k >> current & 1
            )
            a, b = PAIRS[j]
            _, c = PAIRS[current]
            word.append(b)
            sides.append(next(x for x in legal(menus[i], b) if len({a, c, x}) == 2))
            current = j
        return word[::-1], sides[::-1]
    raise AssertionError("cycle extension")


def fill(g, labels, groups, order, above, slots):
    domains = {p: X[c] for p, c in labels.items()}
    child = {}
    for j in reversed(order):
        subj = child[j] = [domains[t] for t in slots[j]]
        if above[j] is None:
            continue
        if len(groups[j]) == 1:
            domains[j] = node(*subj)
        else:
            relation = IDENTITY
            for k in subj:
                relation = append(relation, k)
            domains[j] = parent(relation)
    c = [-1] * len(g)
    request = {}
    for j in order:
        prescribed, parent_colour = request.get(j, (None, None))
        menus = child[j]
        if len(groups[j]) == 1:
            x, sides = next(
                (x, L)
                for x in C
                if (prescribed is None or prescribed == x)
                for L in product(*(legal(k, x) for k in menus))
                if len(
                    set(L) | ({parent_colour} if parent_colour is not None else set())
                )
                == 2
            )
            c[groups[j][0]] = x
            parents = [x] * len(sides)
        else:
            attachment = 0 if parent_colour is None else 1
            if attachment:
                menus = [X[parent_colour], *menus]
            word, sides = circle(menus, prescribed)
            for v, x in zip(groups[j], word):
                c[v] = x
            sides = sides[attachment:]
            parents = word[attachment:]
        check(len(slots[j]) == len(sides), "slot count")
        for t, x, y in zip(slots[j], sides, parents):
            if isinstance(t, int):
                request[t] = (x, y)
            else:
                check(labels[t] == x, "terminal colour")
    return c


def colour_from_cactus(g):
    """Colour a finite simple subcubic graph satisfying the cactus hypothesis."""
    if any(len(row) > 3 for row in g) or graph(len(g), edges_of(g)) != g:
        raise ValueError("expected a simple subcubic adjacency tuple")
    chains, groups, order, above, slots = layout(g)
    labels = assign(chains, groups, order, above, slots)
    c = fill(g, labels, groups, order, above, slots)
    for p, x in labels.items():
        c[p[1]] = x
    for comp, ends in chains:
        if len(comp) == len(ends) == 2:
            v, w = ends[0]
            c[w] = next(
                x
                for x in C
                if x != c[w]
                and x != c[v]
                and len({c[u] for u in g[v] if u != w} | {x}) == 2
            )
    for v in range(len(g)):
        if c[v] < 0:
            c[v] = min(set(C) - {c[w] for w in g[v]})
    check(
        all(
            c[v] not in {c[w] for w in row}
            and (len(row) != 3 or len({c[w] for w in row}) == 2)
            for v, row in enumerate(g)
        ),
        "partial solution",
    )
    return tuple(c)


def samples(rng, k):
    # Grow a tree of vertex-disjoint cycles and isolated nodes.
    n = 0
    free = []
    edges = []
    for _ in range(k):
        size = rng.choice([1, 1, 1, 3, 4, 5, 7, 9])
        v = list(range(n, n + size))
        if size > 1:
            edges.extend((x, v[i - 1]) for i, x in enumerate(v))
            new = v
        else:
            new = v * 3
        if free:
            edges.append((free.pop(rng.randrange(len(free))), new.pop()))
        free.extend(new)
        n += size
    rng.shuffle(free)
    while free:
        v = free.pop()
        w = free.pop() if free else None
        num = rng.choice([1, 1, 1, 2, 3])
        if w == v:
            num = max(num, 2)
        edges.append((v, n))
        edges.extend((i, i + 1) for i in range(n, n + num - 1))
        n += num
        if w is not None:
            edges.append((n - 1, w))
    return graph(n, edges)


def run():
    rng = Random(170319)
    total = 0
    for k in [1, 2, 5, 10, 20, 50, 100]:
        for _ in range(10):
            g = samples(rng, k)
            colour_from_cactus(g)
            total += 1
    print(f"PASS constructive cactus algorithm: {total} samples, last order {len(g)}")


if __name__ == "__main__":
    run()
