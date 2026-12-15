#!/usr/bin/env python3
"""Adversarial small-model tests of the transfer rule in PROOF.md.

The theorem's main calculations do not use this script. It compares all
linkages of explicit graphs before and after updates, including pending legs.
"""

from functools import cache
from itertools import combinations, combinations_with_replacement, product
from random import Random

from verify import check, parse, cycles, weight


@cache
def requests(size):
    """Matching and forbidden set on an ordered terminal list."""
    if size == 0:
        return [((), frozenset())]
    v = size - 1
    result = []
    for pairs, avoid in requests(v):
        result.append((pairs, avoid))
        result.append((pairs, avoid | {v}))
        for x in sorted(avoid):
            result.append((pairs + ((x, v),), avoid - {x}))
    return result


def profile(graph, marks):
    """List actual simple paths, then combine only vertex-disjoint systems."""
    net = parse(graph)
    paths = {}
    for i, j in combinations(range(len(marks)), 2):
        paths[i, j] = []

        def expand(path, partial):
            x = path[-1]
            if x == marks[j]:
                paths[i, j].append((frozenset(path), partial % net.k))
                return
            for y, e in net.adj[x].items():
                if y not in path:
                    expand(path + [y], partial + e + net.vertex[y])

        expand([marks[i]], net.vertex[marks[i]])
    result = {}
    for match, avoid in requests(len(marks)):
        current = {(frozenset(marks[i] for i in avoid), 0)}
        for e in match:
            current = {
                (used | vertices, (s + t) % net.k)
                for used, s in current
                for vertices, t in paths[e]
                if used.isdisjoint(vertices)
            }
        result[match, avoid] = {t for _, t in current}
    return result


def verify_relation(model, marks, host, actual):
    have = profile(host, actual)
    need = profile(model, marks)
    free = {
        i
        for i, (x, y) in enumerate(zip(marks, actual))
        if (model["vertices"][x] - host["vertices"][y]) % host["k"]
    }
    for m, z in have:
        check(need[m, z - free] <= have[m, z], (model, marks, host, actual, m, z, free))
    return len(have)


def changed(g, u, h, t):
    return {
        "k": g["k"],
        "vertices": [u * a + h + 2 * t[i] for i, a in enumerate(g["vertices"])],
        "edges": [[x, y, u * w - h - t[x] - t[y]] for x, y, w in g["edges"]],
    }


def copy_graph(g):
    return {"k": g["k"], "vertices": g["vertices"].copy(), "edges": g["edges"].copy()}


def relation_test():
    rng = Random(240701198)
    total = updates = singles = 0
    for k in (3, 4):
        for r in combinations_with_replacement(range(k), 3):
            if sum(r) % k == 0:
                continue
            base = {
                "k": k,
                "vertices": [-x for x in r],
                "edges": [[i, j, r[i] + r[j]] for i, j in combinations(range(3), 2)],
            }
            old = range(3)
            for hit in ((0, 1), (0, 2), (1, 2), (0, 1, 2)):
                for params in product(range(k), repeat=len(hit)):
                    g = params[0]
                    f = dict(zip(hit, (0,) + params[1:]))
                    if any(
                        (f[i] + f[j] - g + w) % k == 0
                        for i, j in combinations(hit, 2)
                        for w in (0, r[3 - i - j])
                    ):
                        continue
                    host = copy_graph(base)
                    actual = list(old)
                    for i in old:
                        # Absorb a one- or two-edge leg of arbitrary signed labels.
                        for _ in range(rng.randrange(3)):
                            b = rng.randrange(-6, 7)
                            v = len(host["vertices"])
                            host["vertices"].append(b)
                            host["edges"].append([actual[i], v, -b])
                            actual[i] = v
                    total += verify_relation(base, old, host, actual)
                    b = [host["vertices"][i] % k for i in actual]
                    keep = {i for i in old if i not in hit or rng.randrange(3)}
                    host_v = len(host["vertices"])
                    host["vertices"].append(g)
                    host["edges"].extend([[actual[i], host_v, f[i] - g] for i in hit])
                    model = copy_graph(base)
                    model["vertices"].append(g)
                    positions = list(old)
                    for i in hit:
                        if i in keep and b[i] != base["vertices"][i] % k:
                            y = len(model["vertices"])
                            model["vertices"].append(b[i])
                            model["edges"].append([i, y, -b[i]])
                            positions[i] = y
                        model["edges"].append([3, positions[i], f[i] - g])
                    mi = [positions[i] for i in sorted(keep)] + [3]
                    hi = [actual[i] for i in sorted(keep)] + [host_v]
                    total += verify_relation(model, mi, host, hi)
                    for graph in (model, host):
                        net = parse(graph)
                        check(
                            all(weight(net, p) % k for p in cycles(net)),
                            "star introduced zero",
                        )
                    updates += 1
                    # One extra hit, then simultaneous changes of labels. Other
                    # terminals may still have the mismatches from previous legs.
                    idx = rng.randrange(len(mi))
                    b = rng.randrange(-6, 7)
                    new = len(host["vertices"])
                    host["vertices"].append(b)
                    host["edges"].append([hi[idx], new, -b])
                    hi[idx] = new
                    u = rng.choice((-1, 1))
                    c = rng.randrange(-10, 11)
                    mt = [rng.randrange(k) for _ in model["vertices"]]
                    ht = [rng.randrange(k) for _ in host["vertices"]]
                    for x, y in zip(mi, hi):
                        ht[y] = mt[x]
                    host = changed(host, u, c, ht)
                    model = changed(model, u, c, mt)
                    total += verify_relation(model, mi, host, hi)
                    singles += 1
    print(
        f"PASS transfer updates={updates} single_hits={singles} matching_tests={total} seed=240701198"
    )


if __name__ == "__main__":
    relation_test()
