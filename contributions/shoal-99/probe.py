"""Run in the read-only checkout sandbox. Cross-check the submitted predicates."""

import sys
import json
from fractions import Fraction as Q
from itertools import product, combinations
from pathlib import Path

route = Path("routes/codex/wang296-n16-reinsert")
sys.path.insert(0, str(route.resolve()))
import complete as pr


def area(p, q, r):
    (x, y), (a, b), (u, v) = [(Q(i, k), Q(j, k)) for i, j, k in (p, q, r)]
    return abs((a - x) * (v - y) - (b - y) * (u - x))


rect = pr.RECT
segment = pr.clip(rect, (-1, 0, 0))
assert set(segment) == {(0, 0, 1), (0, 33, 1)}
assert pr.clip(segment, (0, 1, -33)) == [(0, 33, 1)]
assert not pr.clip(rect, (1, 0, -32))
sub = pr.clip(segment, (0, 2, -1))
assert set(sub) == {(0, 33, 1), (0, 1, 2)}
assert pr.clip(sub, (0, -2, 1)) == [(0, 1, 2)]
pools = [
    segment,
    sub,
    [(0, 1, 2)],
    [(0, 0, 1)],
    [(2, 0, 1)],
    [(0, 21, 1)],
    [(0, 20, 1)],
    rect,
]
for a, b, c in product(pools, repeat=3):
    assert pr.bad_triple(a, b, c) == (max(area(*t) for t in product(a, b, c)) < 42)
fixed = pr.P[:7]
for a, b in product(pools, repeat=2):
    bad = any(
        max(area((x, y, 1), p, q) for p, q in product(a, b)) < 42 for x, y in fixed
    )
    assert pr.bad(a, b, fixed) == bad
p = pr.read_points(pr.LOCAL / "n16.txt")
a, t, w, weight, r = pr.certify(
    p, json.loads((pr.LOCAL / "support16.json").read_text())
)
assert a == Q(7, 341) and t == 64 and r >= Q(1, 158)
assert 4 * weight * r < 1 and 4 * r + 4 * r * r < 2 * a
print("Closed clipping cases passed. Products checked: 512 triples, 64 pairs.")
print("Local certificate:", a, t, w, weight, r)

# Trace every actual product discharged by the submitted local test.
old = pr.resolve
total = 0


def traced(parts, fixed, removed, level):
    global total
    before = pr.stats["local"]
    checked_before = total
    result = old(parts, fixed, removed, level)
    if pr.stats["local"] > before and checked_before == total:
        # Only count the innermost matching call, not its recursive parents.
        if len(removed) == len(parts) and all(parts):
            matches = [
                {
                    i
                    for i, (x, y) in enumerate(removed)
                    if all(
                        max(abs(Q(u, 31 * z) - Q(x, 31)), abs(Q(v, 33 * z) - Q(y, 33)))
                        <= Q(1, 158)
                        for u, v, z in poly
                    )
                }
                for poly in parts
            ]
            assert all(len(m) == 1 for m in matches) and len(
                set.union(*matches)
            ) == len(parts)
            total += 1
    assert pr.stats["local"] - before == total - checked_before
    return result


pr.resolve = traced
for removed in combinations(pr.P, 5):
    pr.classify(removed)
assert total == pr.stats["local"] == 12
print("Confirmed all 12 local discharges with distinct matched boxes.")
