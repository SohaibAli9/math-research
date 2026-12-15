#!/usr/bin/env python3
"""The one-sign transfer, end rungs and exceptional caps of REPLACEMENT.md."""

from functools import lru_cache
from itertools import permutations, product

from double import (
    FOUR,
    PAIRS,
    TWO,
    VERTEX,
    Heawood,
    Transfer,
    apply,
    cycle_tables,
    double_block,
    fork,
    join,
    minimal,
    pack,
)
from reductions import TYPES, delete_vertex, exceptions, normalize, partial
from verify import check


class OneEnd(Transfer):
    def __init__(self):
        # The whole brace is ordinary. There are no replacement positions.
        self.open = [fork(1, 1)]
        self.close = [join(1, 1)]
        self.perm = {
            p: [1 << pack(w[i] for i in p) for w in FOUR]
            for p in permutations(range(4))
        }
        self.small = [
            [table[i % 36] << (i // 36 * 36) for i in range(1296)]
            for table in (Heawood().relation(set()), double_block(1, 1))
        ]
        # In double.py the first cycle table has an ordinary vertex at every slot.
        self.cycles = cycle_tables()[:1]
        self.cycle_image = lru_cache(maxsize=16384)(self.cycle_image)
        self.extend = lru_cache(maxsize=4096)(self.extend)
        self.finish = lru_cache(maxsize=4096)(self.finish)

    def verify_chain(self, exterior, split):
        # The deleted vertex is at the start of the chain. Its two direct
        # ports use colour 2 and see the first two given exterior colours.
        start = sum(
            1 << j
            for j, (a, b) in enumerate(TWO)
            if PAIRS[a] == (exterior[0], 2) and PAIRS[b] == (exterior[1], 2)
        )
        # The last vertex uses 2, sees the third given exterior colour and
        # the two colours coming from the last fork. Check its neighbourhood.
        end = sum(
            1 << j
            for j, (a, b) in enumerate(TWO)
            if PAIRS[a][1] == PAIRS[b][1] == 2
            and len({PAIRS[a][0], PAIRS[b][0], exterior[2]}) == 2
        )
        check(start.bit_count() == 1 and end.bit_count() == 3, "endpoint conditions")
        opened = apply(self.open[0], start)
        initial = VERTEX, VERTEX, split
        frontier = {}
        # The bare K2,2 connection would have equal sign bits at both ends.
        for k, v in self.extend(initial, opened):
            frontier.setdefault(k, set()).add(v)
        seen = set()
        tests = 0
        while True:
            frontier = {k: minimal(vals) for k, vals in frontier.items()}
            new = {(k, v) for k, vals in frontier.items() for v in vals} - seen
            if not new:
                break
            seen.update(new)
            for k, z in new:
                check(z != 0, "empty four-link bound")
                if k[2] != split:
                    for t in self.finish(k, z):
                        tests += 1
                        check(t & end, ("chain", exterior, split, k))
                for next_kind, t in self.extend(k, z):
                    frontier.setdefault(next_kind, set()).add(t)
        return len(seen), tests


def check_rungs():
    # The common permitted colour at each of the three ports is 2.
    for a, b, d in set(permutations((0, 0, 1))):
        check(
            any(
                normalize((2, a, x, 2)) == normalize((2, b, y, 2)) == TYPES["L"]
                and len({x, y, d}) == 2
                for x, y in product(range(4), repeat=2)
            ),
            "deleted rung endpoint",
        )
    for u, b in permutations(range(4), 2):
        for other in set(range(4)) - {u, b}:
            check(normalize((u, b, other, u)) == TYPES["L"], "deleted end port")


def test_caps():
    # Check every position in the three exceptional opposite caps.
    # The replacement has port colours p, and at its ports forbids f
    # in addition to the port colour itself.
    all_patterns = [
        w
        for w in product(range(4), repeat=6)
        if normalize(w) == w and all(w[i] != w[i + 3] for i in range(3))
    ]
    check(len(all_patterns) == 74, "box types")
    total = 0
    for name, g in exceptions().items():
        if name not in ("A", "B", "J"):
            continue
        for v in range(len(g)):
            h = delete_vertex(g, v)
            t = [i for i in range(len(h)) if len(h[i]) == 2]
            check(len(t) == 3, "port count")

            def has(w, h=h, t=t):
                return partial(h, dict(zip(t, w[3:])), dict(zip(t, w[:3]))) is not None

            # A det-extremal cap supplies HLR relation R.
            check(
                any(
                    len(set(w[:3])) == 2 and len(set(w)) <= 3 and has(w)
                    for w in all_patterns
                ),
                ("R", name, v),
            )
            # For A at a vertex of the square and for B,J, a solution
            # of the ordinary closure supplies p and a common allowed label.
            ordinary = name != "A" or v < 4
            count = 0
            for w in all_patterns:
                p, f = w[:3], w[3:]
                if len(set(p)) != 2:
                    continue
                if ordinary:
                    if len(set(w)) > 3:
                        continue
                elif not set(f) - set(p):
                    continue
                check(
                    any(
                        has(p + q)
                        for q in product(
                            *(set(range(4)) - {a, b} for a, b in zip(p, f))
                        )
                    ),
                    ("box", name, v, p, f),
                )
                count += 1
            total += count
    print(
        f"PASS replacement at 34 exceptional cap positions, {total} two-choice boxes and 34 R tests"
    )


def run():
    check_rungs()
    test_caps()
    tester = OneEnd()
    for b, s, want in [
        ((0, 0, 1), False, (82, 18)),
        ((0, 1, 0), False, (72, 18)),
        ((0, 0, 1), True, (115, 43)),
    ]:
        out = tester.verify_chain(b, s)
        check(out == want, ("state count", b, s, out))
        print(f"PASS one-end transfer {b} split={s} states={out[0]} terminals={out[1]}")


if __name__ == "__main__":
    run()
