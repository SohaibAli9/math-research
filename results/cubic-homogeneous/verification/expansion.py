#!/usr/bin/env python3
"""Finite substitution checks for EXPANSION.md.

At a vertex, a state gives the ordered (own, opposite) colours on
all three edge ends. Solve for a witness, then check it directly
without using the propagation code or the state masks.
"""

from functools import lru_cache
from itertools import permutations, product

from bipartite import HEAWOOD
from reductions import TYPES, normalize
from verify import check, graph, graph6

PAIRS = list(permutations(range(4), 2))
STATES = list(product(range(12), repeat=3))
INDEX = [[0] * 12 for _ in range(3)]
T = R = TRIANGLE = 0
U = [0] * 3
for index, w in enumerate(STATES):
    p, q = zip(*(PAIRS[i] for i in w))
    bit = 1 << index
    if len(set(p)) == 1 and len(set(q)) == 2:
        T |= bit
    if (
        len(set(p)) >= 2
        and len(set(p + q)) <= 3
        and not (len(set(p)) == len(set(q)) == 3)
    ):
        R |= bit
    if len(set(p)) == 2 and set(p).isdisjoint(q):
        U[next(i for i, c in enumerate(p) if p.count(c) == 1)] |= bit
    if p == (0, 1, 2) and 3 not in q:
        TRIANGLE |= bit
    for i, edge in enumerate(w):
        INDEX[i][edge] |= bit


@lru_cache(maxsize=25000)
def project(domain, a, b):
    """Union of states at slot b matching some surviving state at slot a."""
    z = 0
    for i, mask in enumerate(INDEX[a]):
        if domain & mask:
            z |= INDEX[b][PAIRS.index(PAIRS[i][::-1])]
    return z


class Engine:
    def __init__(self, g, y):
        self.g = g
        self.y = y
        self.rem = [v for v in range(len(g)) if v != y and v not in g[y]]
        self.rev = [
            [(v, i, g[v].index(u)) for i, v in enumerate(g[u])] for u in range(len(g))
        ]

    def solve(self, required):
        masks = {"T": T, "U": sum(U), "R": R, "triangle": TRIANGLE}
        for j in range(3):
            masks[j] = U[j]

        def dfs(d, queue):
            while queue:
                v = queue.pop()
                for u, a, b in self.rev[v]:
                    z = d[u] & project(d[v], a, b)
                    if z != d[u]:
                        if not z:
                            return None
                        d[u] = z
                        queue.append(u)
            count = len(STATES) + 1
            best = None
            for i, m in enumerate(d):
                w = m.bit_count()
                if 1 < w < count:
                    best = i
                    count = w
            if best is None:
                return d
            m = d[best]
            while m:
                t = m & -m
                m ^= t
                new = d.copy()
                new[best] = t
                out = dfs(new, [best])
                if out:
                    return out
            return None

        return dfs([masks[t] for t in required], list(range(len(self.g))))

    def validate(self, required, d):
        """Decode the labels and check the relations literally at both ends."""
        check(d is not None and all(m.bit_count() == 1 for m in d), required)
        ends = [[PAIRS[i] for i in STATES[m.bit_length() - 1]] for m in d]
        for v, kind in enumerate(required):
            for u, a, b in self.rev[v]:
                check(ends[v][a] == ends[u][b][::-1], "edge")
            own, other = zip(*ends[v])
            check(all(a != b for a, b in ends[v]), "proper")
            p, q = set(own), set(other)
            if kind == "triangle":
                check(len(p) == 3 and q <= p, "triangle")
            elif kind == "T":
                check(len(p) == 1 and len(q) == 2, "ordinary vertex")
            elif kind == "R":
                check(len(p | q) <= 3 and len(p) >= 2 and len(p) + len(q) < 6, "R")
            else:
                check(len(p) == 2 and not p & q, "U")
                if kind != "U":
                    check(own.count(own[kind]) == 1, "singleton")

    def assignments(self):
        for choices in product("TU", repeat=3):
            req = ["T"] * len(self.g)
            req[self.y] = "triangle"
            for v, kind in zip(self.g[self.y], choices):
                req[v] = kind
            for remote in product("TR", repeat=len(self.rem)):
                for v, kind in zip(self.rem, remote):
                    req[v] = kind
                if len(req) == 8 and set(req) == {"T", "triangle"}:
                    # The bare cube expands to B, independently proved impossible.
                    continue
                yield req
        if len(self.g) == 8:
            for v in self.g[self.y]:
                for j in range(3):
                    req = ["T"] * len(self.g)
                    req[self.y] = "triangle"
                    req[v] = j
                    yield req


def three_cubes():
    return graph(
        16,
        [(j, 4 + 4 * i + j) for i in range(3) for j in range(4)]
        + [
            (4 + 4 * i + j, 4 + 4 * i + (j + 1) % 4) for i in range(3) for j in range(4)
        ],
    )


def check_rung():
    # The upper rung vertex is expanded to a triangle of colours 0,1,2.
    for a, b, c, d, z, left in [(1, 1, 0, 2, 0, "I"), (1, 2, 0, 3, 0, "H")]:
        check(normalize((a, 0, b, z)) == TYPES[left], "left")
        check(normalize((c, 1, d, z)) == TYPES["L"], "right")
        check(a in (1, 2) and c in (0, 2) and z in (0, 1), "triangle")
        check(z not in (b, d, 2) and len({b, d, 2}) == 2, "ordinary rung")


def run():
    check_rung()
    for g, y, total in [
        (graph6("G?zTb_"), 4, 136),
        (graph6(HEAWOOD), 7, 8192),
        (three_cubes(), 0, 32768),
    ]:
        engine = Engine(g, y)
        n = 0
        for req in engine.assignments():
            engine.validate(req, engine.solve(req))
            n += 1
        check(n == total, (n, total))
        print(
            f"PASS triangle expansion, core order {len(g)}, {n} verified substitutions",
            flush=True,
        )


if __name__ == "__main__":
    run()
