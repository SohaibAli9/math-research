#!/usr/bin/env python3
"""Positive boundary checks and finite transfer in ADJACENT.md.

Every partial edge is an ordered pair of distinct colours, pointing
from the part already built to the part yet to be processed. Indices
of words of length two or four are their base-six values.
"""

from functools import cache, lru_cache, reduce
from itertools import permutations, product
from operator import and_, or_

from bipartite import HEAWOOD
from reductions import TYPES, normalize
from verify import check, graph6

COLOURS = range(3)
PAIRS = list(permutations(COLOURS, 2))
LETTERS = range(6)
REVERSE = [PAIRS.index((b, a)) for a, b in PAIRS]
TWO = list(product(LETTERS, repeat=2))
FOUR = list(product(LETTERS, repeat=4))


def positions(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def pack(word):
    s = 0
    for i in word:
        s = 6 * s + i
    return s


def local(w):
    """1 for T, 2 for R and zero for neither, using three colours."""
    p, q = zip(*(PAIRS[i] for i in w))
    if len(set(p)) == 1:
        return int(len(set(q)) == 2)
    return 2 * int(len(set(p)) != 3 or len(set(q)) != 3)


def relabel(p):
    return [PAIRS.index((p[x], p[y])) for x, y in PAIRS]


class Heawood:
    """The twelve-vertex block left by deleting an adjacent pair."""

    def __init__(self):
        g = graph6(HEAWOOD)
        self.project = lru_cache(maxsize=5000)(self.project)
        self.vertices = [i for i in range(14) if i not in (0, 7)]
        self.inside = [
            [(w, i, g[w].index(v)) for i, w in enumerate(g[v]) if w in self.vertices]
            for v in range(14)
        ]
        left = tuple(v for v in g[0] if v != 7)
        right = tuple(v for v in g[7] if v != 0)
        self.ports = [
            (v, next(j for j, u in enumerate(g[v]) if u not in self.vertices))
            for v in left + right
        ]
        self.domains = [0] * 3
        self.index = [[0] * 6 for _ in range(3)]
        self.states = list(product(LETTERS, repeat=3))
        for i, t in enumerate(self.states):
            self.domains[local(t)] |= 1 << i
            for j, u in enumerate(t):
                self.index[j][u] |= 1 << i

    def project(self, m, a, b):
        out = 0
        for i in LETTERS:
            if m & self.index[a][i]:
                out |= self.index[b][REVERSE[i]]
        return out

    def solve(self, dom, queue):
        while queue:
            v = queue.pop()
            for u, a, b in self.inside[v]:
                z = dom[u] & self.project(dom[v], a, b)
                if dom[u] != z:
                    if not z:
                        return None
                    dom[u] = z
                    queue.append(u)
        best = len(self.states) + 1
        for v in self.vertices:
            x = dom[v].bit_count()
            if 1 < x < best:
                best = x
                pos = v
        if best > len(self.states):
            return dom
        for i in positions(dom[pos]):
            d = dom.copy()
            d[pos] = 1 << i
            witness = self.solve(d, [pos])
            if witness is not None:
                return witness
        return None

    def validate(self, dom, active, ends):
        check(
            all(dom[i].bit_count() == 1 for i in self.vertices),
            "one label per incidence",
        )
        labels = {i: self.states[dom[i].bit_length() - 1] for i in self.vertices}
        for v, t in labels.items():
            own, opposite = zip(*(PAIRS[j] for j in t))
            p, q = len(set(own)), len(set(opposite))
            if v in active:
                check(p >= 2 and p + q < 6, "R")
            else:
                check(p == 1 and q == 2, "T")
            for u, a, b in self.inside[v]:
                check(PAIRS[t[a]] == PAIRS[labels[u][b]][::-1], "edge")
        for (v, j), z in zip(self.ports, ends):
            check(labels[v][j] == z, "port")

    def relation(self, active):
        init = [self.domains[2 if i in active else 1] for i in range(14)]
        out = [0] * 36
        # The first proper pair can be named 01. Undo the colour symmetry below.
        for a, b, c, d in FOUR[:216]:
            w = init.copy()
            ends = (REVERSE[a], REVERSE[b], c, d)
            for (v, j), z in zip(self.ports, ends):
                w[v] &= self.index[j][z]
            if not all(w):
                continue
            witness = self.solve(w, self.vertices.copy())
            if witness is None:
                continue
            self.validate(witness, active, ends)
            for p in permutations(COLOURS):
                q = relabel(p)
                out[6 * q[a] + q[b]] |= 1 << (6 * q[c] + q[d])
        return out

    def common(self):
        tables = []
        for mask in range(1 << len(self.vertices)):
            active = {v for j, v in enumerate(self.vertices) if mask >> j & 1}
            if all(w not in active for v in active for w, _, _ in self.inside[v]):
                tables.append(self.relation(active))
        common = [reduce(and_, col) for col in zip(*tables)]
        size = sum(z.bit_count() for z in common)
        check((len(tables), size) == (232, 384), (len(tables), size))
        print(
            f"PASS Heawood block, {len(tables)} independent sets and {size} common transitions",
            flush=True,
        )
        return common


def apply(table, s):
    return reduce(or_, (table[i] for i in positions(s)), 0)


def minimal(masks):
    basis = []
    for s in sorted(set(masks), key=int.bit_count):
        if not any((s | q) == s for q in basis):
            basis.append(s)
    return set(basis)


def fork(t, u):
    """Two incoming wires become four, two at each of the two new vertices."""
    return [
        sum(
            1 << j
            for j, (a, b, c, d) in enumerate(FOUR)
            if local((REVERSE[x], a, b)) == t and local((REVERSE[y], c, d)) == u
        )
        for x, y in TWO
    ]


def join(t, u):
    """The reverse fork."""
    return [
        sum(
            1 << j
            for j, (x, y) in enumerate(TWO)
            if local((REVERSE[a], REVERSE[b], x)) == t
            and local((REVERSE[c], REVERSE[d], y)) == u
        )
        for a, b, c, d in FOUR
    ]


def double_block(t, u):
    """Two free incoming wires enter the first vertex, two leave the second."""
    return [
        sum(
            1 << j
            for j, (a, b) in enumerate(TWO)
            if any(
                local((REVERSE[x], REVERSE[y], i)) == t
                and local((REVERSE[i], a, b)) == u
                for i in LETTERS
            )
        )
        for x, y in TWO
    ]


@cache
def cycle_tables():
    """Trace products of six-state Boolean transition matrices around C8.

    A bit mask represents the set of allowable output words. Fixing an input
    letter at the even vertex leaves one free output at the next odd vertex.
    """
    places = [
        [
            sum(1 << j for j, w in enumerate(FOUR) if w[i] == letter)
            for letter in LETTERS
        ]
        for i in range(4)
    ]

    @cache
    def step(slot, t, u, x):
        return [
            [
                sum(
                    places[slot][a]
                    for a in LETTERS
                    if any(
                        local((REVERSE[p], REVERSE[x], e)) == t
                        and local((REVERSE[e], a, q)) == u
                        for e in LETTERS
                    )
                )
                for q in LETTERS
            ]
            for p in LETTERS
        ]

    @cache
    def half(slot, flags, x, y):
        t, u, v, w = flags
        f, g = step(slot, t, u, x), step(slot + 1, v, w, y)
        return [
            [reduce(or_, (f[i][k] & g[k][j] for k in LETTERS)) for j in LETTERS]
            for i in LETTERS
        ]

    tables = []
    for flags in product((1, 2), repeat=8):
        if any(flags[i] == flags[i - 1] == 2 for i in range(8)):
            continue
        table = []
        for a, b, c, d in FOUR:
            f = half(0, flags[:4], a, b)
            g = half(2, flags[4:], c, d)
            table.append(reduce(or_, (f[i][j] & g[j][i] for i, j in TWO)))
        tables.append(table)
    size = sum(m.bit_count() for tab in tables for m in tab)
    check((len(tables), size) == (47, 16959798), (len(tables), size))
    print(
        f"PASS eight-cycle, {len(tables)} independent sets and {size} transitions",
        flush=True,
    )
    return tables


# A pair of live edges may still come directly from one vertex or from
# the same twelve-vertex block. A new small block cannot use both of a
# vertex's live edges. The twelve-vertex case may feed another of its kind.
FREE, VERTEX, POLE = 0, 1, 2


class Transfer:
    def __init__(self, common):
        self.open = [fork(t, u) for t, u in product((1, 2), repeat=2)]
        self.close = [join(t, u) for t, u in product((1, 2), repeat=2)]
        self.perm = {
            p: [1 << pack(w[i] for i in p) for w in FOUR]
            for p in permutations(range(4))
        }
        self.small = []
        for table in [common] + [
            double_block(t, u) for t, u in product((1, 2), repeat=2)
        ]:
            self.small.append([table[i % 36] << (i // 36 * 36) for i in range(1296)])
        self.cycles = cycle_tables()
        self.start = sum(
            1 << j
            for j, (a, b) in enumerate(TWO)
            if {PAIRS[a][0], PAIRS[b][0]} == {1, 2}
        )
        self.end = sum(
            1 << j
            for j, (a, b) in enumerate(TWO)
            if {PAIRS[a][1], PAIRS[b][1]} == {0, 2}
        )
        self.cycle_image = lru_cache(maxsize=16384)(self.cycle_image)
        self.extend = lru_cache(maxsize=4096)(self.extend)
        self.finish = lru_cache(maxsize=4096)(self.finish)
        self.piece = lru_cache(maxsize=256)(self.piece)

    def cycle_image(self, s):
        incoming = list(positions(s))
        values = (reduce(or_, (tab[i] for i in incoming), 0) for tab in self.cycles)
        return apply(self.perm[0, 2, 1, 3], reduce(and_, values))

    def extend(self, kind, s):
        # Edges 0,1 have the same sign, as do 2,3. The Boolean flag says
        # whether the signs of the two groups are opposite.
        _, _, split = kind
        results = set()
        inputs = set()
        for p, m in self.perm.items():
            together = p[0] // 2 == p[1] // 2
            if split and not together:
                if p[0] // 2 == p[2] // 2:
                    results.add(((FREE, FREE, True), self.cycle_image(apply(m, s))))
                continue
            through = kind[p[0] // 2] if together else FREE
            entered = kind[p[2] // 2] if together else FREE
            if entered != VERTEX:
                inputs.add((through, entered, apply(m, s)))
        for through, entered, v in inputs:
            results.add(((through, POLE, split), apply(self.small[0], v)))
            if entered == FREE:
                for tab in self.small[1:]:
                    results.add(((through, VERTEX, not split), apply(tab, v)))
        return results

    def finish(self, kind, s):
        a, b, split = kind
        before = set()
        for p, m in self.perm.items():
            together = p[0] // 2 == p[1] // 2
            if together and (a or b):
                continue
            if split and not together:
                continue
            before.add(apply(m, s))
        return {apply(cl, t) for t in before for cl in self.close}

    def piece(self, s, charge, first):
        # Keep the no-block case separate. The bare K3,3 is the only
        # failed terminal test, and it may still be followed by more pieces.
        outputs = [set(), set()]
        initial = (VERTEX, VERTEX, charge)
        frontier = {}
        for i, op in enumerate(self.open):
            opened = apply(op, s)
            if not charge:
                # The only simple connection of two pairs of forks is K2,2.
                across = apply(self.perm[0, 2, 1, 3], opened)
                for j, cl in enumerate(self.close):
                    out = apply(cl, across)
                    if first and i == j == 0:
                        check(not (out & self.end), "bare exception")
                    else:
                        check(out & self.end, ("direct", s, i, j))
                    outputs[0].add(out)
            for k, v in self.extend(initial, opened):
                frontier.setdefault(k, set()).add(v)
        seen = set()
        while True:
            frontier = {k: minimal(vals) for k, vals in frontier.items()}
            new = {(k, v) for k, vals in frontier.items() for v in vals} - seen
            if not new:
                break
            seen.update(new)
            for k, z in new:
                check(z != 0, "empty four-end bound")
                for t in self.finish(k, z):
                    check(t != 0 and (k[2] or t & self.end), ("nonempty chain", s, k))
                    outputs[k[2]].add(t)
                for next_kind, t in self.extend(k, z):
                    frontier.setdefault(next_kind, set()).add(t)
        return outputs

    def run(self):
        swap = [1 << pack((b, a)) for a, b in TWO]
        current = [{self.start}, set()]
        history = []
        while current not in history:
            history.append(current)
            candidates = [set(), set()]
            for charge, group in enumerate(current):
                for s in group:
                    for output, words in zip(
                        candidates, self.piece(s, charge, len(history) == 1)
                    ):
                        output.update(words)
                        output.update(apply(swap, t) for t in words)
            current = list(map(minimal, candidates))
            print(
                "  step",
                len(history),
                [sorted(z.bit_count() for z in f) for f in current],
                flush=True,
            )
        check(current != history[0], "iteration cannot return to start")
        print("PASS serial transfer, return to step", history.index(current))


def rung():
    # A doubly expanded rung with L on both sides.
    upper = (0, 1, 2)
    lower = (1, 2, 0)
    left = (1, 2)
    right = (2, 0)
    for i, end in enumerate((left, right)):
        check(
            normalize((end[0], upper[i], end[1], lower[i])) == TYPES["L"], "double rung"
        )
        check(end[0] in upper and end[1] in lower, "rung proper")
    check(upper[2] != lower[2] and upper[2] in lower and lower[2] in upper, "rung join")
    # Compatibility of a singly expanded rung against L,R and either I or H.
    for a, b, c, d, v, kind in [(1, 1, 0, 1, 0, "I"), (1, 2, 0, 1, 0, "H")]:
        check(normalize((a, 0, b, v)) == TYPES[kind], "inside")
        check(normalize((c, 1, d, v)) == TYPES["X"], "outside")
        check(a in (1, 2) and c in (0, 2) and v in (0, 1), "triangle")
        check(v not in (b, d, 2) and len({b, d, 2}) == 2, "unexpanded")


def run():
    rung()
    Transfer(Heawood().common()).run()


if __name__ == "__main__":
    run()
