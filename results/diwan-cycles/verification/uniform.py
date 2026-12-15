#!/usr/bin/env python3
"""Independent, arbitrary-precision check of the abelian rank calculation.

The labels are integer vectors recording formal linear combinations of
group elements. Variables of earlier stages stay in the coordinate system.
No memoization of terminal signatures is used.
"""

from collections import Counter
from itertools import combinations, product
from operator import add as plus, neg as opposite, sub as minus
import sys

# These are fail-closed storage limits, not assumptions on the input group.
DEPTH = 7
DIM = 3 + 10 * DEPTH
ZERO = (0,) * DIM
UNIT = tuple(tuple(int(i == j) for j in range(DIM)) for i in reversed(range(DIM)))
counts = Counter()
patterns = Counter()
trace = None


def add(x, y):
    return tuple(map(plus, x, y))


def sub(x, y):
    return tuple(map(minus, x, y))


def neg(x):
    return tuple(map(opposite, x))


def combine(a, x, b, y):
    return tuple(a * u + b * v for u, v in zip(x, y))


def reduce_row(x, basis):
    for col, row in basis:
        if x[col]:
            q = x[col] // row[col]
            if q == 1:
                x = sub(x, row)
            elif q == -1:
                x = add(x, row)
            elif q:
                x = combine(1, x, -q, row)
    return x


def bezout(a, b):
    # Return d,s,t with a*s+b*t=d=gcd(a,b)>0.
    s, t, u, v = 1, 0, 0, 1
    while b:
        q = a // b
        a, b = b, a - q * b
        s, u = u, s - q * u
        t, v = v, t - q * v
    return (a, s, t) if a > 0 else (-a, -s, -t)


def impose(basis, x):
    rows = dict(basis)
    while x != ZERO:
        i = next(i for i, v in enumerate(x) if v)
        if i not in rows:
            rows[i] = x if x[i] > 0 else neg(x)
            break
        r = rows[i]
        a, b = r[i], x[i]
        d, s, t = bezout(a, b)
        # This two-row transformation has determinant 1.
        rows[i] = combine(s, r, t, x)
        x = combine(-(b // d), r, a // d, x)
    return tuple(sorted(rows.items()))


def signless(x, basis):
    x = reduce_row(x, basis)
    return min(x, reduce_row(neg(x), basis))


def require_equality(basis, forbidden, x):
    b = impose(basis, x)
    f = frozenset(signless(t, b) for t in forbidden)
    return None if ZERO in f else (b, f)


def refine(basis, forbidden, conditions):
    """For every set of cap+1 candidate sums, some pair must coincide."""
    counts["refinements"] += 1
    best = None
    for cap, values in conditions:
        if len(values) <= cap:
            continue
        items = set()
        for v in values:
            items.add(reduce_row(v, basis))
            if len(items) > cap:
                break
        if len(items) <= cap:
            continue
        options = {
            signless(sub(x, y), basis) for x, y in combinations(sorted(items), 2)
        }
        options -= forbidden
        if not options:
            counts["distinct"] += 1
            return
        if best is None or len(options) < len(best):
            best = options
            if len(best) == 1:
                break
    if best is None:
        yield basis, forbidden
        return
    for x in sorted(best):
        result = require_equality(basis, forbidden, x)
        if result is not None:
            yield from refine(*result, conditions)
        else:
            counts["inconsistent"] += 1
        forbidden = forbidden | {x}


def paths(graph, terms, basis):
    """Enumerate paths with support, separately from any shield tests."""
    vertices, edges = graph
    adj = [[] for _ in vertices]
    for x, y, w in edges:
        adj[x].append((y, add(w, vertices[y])))
        adj[y].append((x, add(w, vertices[x])))
    found = {pair: [] for pair in combinations(terms, 2)}
    for index, start in enumerate(terms[:-1]):
        targets = set(terms[index + 1 :])
        stack = [(start, {start}, vertices[start])]
        while stack:
            x, seen, s = stack.pop()
            if x in targets:
                found[start, x].append((seen, reduce_row(s, basis)))
            if targets <= seen:
                continue
            for y, w in adj[x]:
                if y not in seen:
                    stack.append((y, seen | {y}, add(s, w)))
    if any(not v for v in found.values()):
        raise ArithmeticError("lost connectivity")
    return found


def shields(graph, x, y, others):
    """Minimal connected sets containing an eligible third mark and touching x and y."""
    vertices, edges = graph
    adj = [set() for _ in vertices]
    for i, j, _ in edges:
        adj[i].add(j)
        adj[j].add(i)
    current = {frozenset({i}) for i in others}
    accepted = []
    while current:
        nxt = set()
        for group in current:
            if any(z <= group for z in accepted):
                continue
            near = set().union(*(adj[i] for i in group))
            if x in near and y in near:
                accepted.append(group)
                yield group
            else:
                nxt.update(group | {j} for j in near - group - {x, y})
        current = nxt


def card(caps, i, j):
    return 2 if max(caps[i], caps[j]) <= 3 else 3


def after_star(graph, caps, rows, neq, used, depth):
    counts["graphs"] += 1
    p = paths(graph, tuple(caps), rows)
    tests = [
        (card(caps, x, y), sorted({s for _, s in data})) for (x, y), data in p.items()
    ]
    for base, different in refine(rows, neq, tests):
        rules = []
        for (x, y), data in p.items():
            vals = {reduce_row(w, base) for _, w in data}
            if max(caps[x], caps[y]) == 2 and len(vals) == 2:
                u, v = vals
                delta = sub(u, v)
                if reduce_row(add(delta, delta), base) == ZERO:
                    rules.append((1, sorted(vals)))
            if len(vals) != 3 or min(caps[x], caps[y]) > 4:
                continue
            other = {i for i in caps if i != x and i != y and caps[i] <= 4}
            for z in shields(graph, x, y, other):
                avoiding = {
                    reduce_row(w, base) for support, w in data if z.isdisjoint(support)
                }
                if len(avoiding) == 3:
                    rules.append((2, sorted(avoiding)))
                    break
        for b, f in refine(base, different, rules):
            retained = {x: d for x, d in caps.items() if d <= 4}
            low = [i for i in retained if retained[i] == 2]
            extra = [i for i in retained if retained[i] == 3]
            if len(low) == 2 and len(extra) >= 2:
                retained = {x: retained[x] for x in low + extra[:2]}
            visit(graph, retained, b, f, used, depth + 1)


def visit(graph, caps, basis, forbidden, used, depth):
    if not caps:
        raise ArithmeticError("terminal extinction")
    if depth >= DEPTH or used + 10 > DIM:
        raise ArithmeticError("storage bound")
    vertices, edges = graph
    if trace is not None:
        data = [used, len(vertices), len(edges), len(caps), len(basis), len(forbidden)]
        for i, d in caps.items():
            data.extend((i, d))
        for row in vertices:
            data.extend(row[-used:])
        for i, j, row in edges:
            data.extend((i, j))
            data.extend(row[-used:])
        for row in [r for _, r in basis] + sorted(forbidden):
            data.extend(row[-used:])
        print(*data, file=trace)
    counts["states"] += 1
    counts["depth"] = max(counts["depth"], depth)
    counts["width"] = max(counts["width"], len(caps))
    counts["order"] = max(counts["order"], len(vertices))
    patterns["".join(map(str, sorted(caps.values())))] += 1
    if counts["states"] % 100 == 0:
        print(counts, file=sys.stderr, flush=True)
    if list(caps.values()).count(min(caps.values())) < 2:
        raise ArithmeticError("unique minimum")
    old = paths(graph, tuple(caps), basis)
    P = {ij: {w for _, w in data} for ij, data in old.items()}
    for size in range(2, min(len(caps), 5) + 1):
        for hit in combinations(caps, size):
            changed = {x: d + int(x in hit) for x, d in caps.items()}
            h = min(changed.values())
            if size > h:
                continue
            if sum(d == 2 for d in changed.values()) >= 2:
                counts["resets"] += 1
                continue
            counts["stars"] += 1
            g = UNIT[used]
            gains = dict(zip(hit, (ZERO, *UNIT[used + 1 : used + size])))
            excluded = set(forbidden)
            pre = []
            for x, y in combinations(hit, 2):
                v = sub(add(gains[x], gains[y]), g)
                excluded.update(signless(add(w, v), basis) for w in P[x, y])
                # The new center is itself a shield for the old paths.
                if h <= 4 and min(changed[x], changed[y]) <= 4:
                    pre.append((2, sorted(P[x, y])))
            if ZERO in excluded:
                raise ArithmeticError("fresh variable vanished")
            indirect = {}
            for x in caps:
                weights = {
                    add(w, gains[y])
                    for y in hit
                    if y != x
                    for w in P.get((x, y), P.get((y, x)))
                }
                indirect[x] = weights
                pre.append((2 if max(changed[x], h) <= 3 else 3, sorted(weights)))
            for b0, f0 in refine(basis, frozenset(excluded), pre):
                # Choose equality or mismatch explicitly before solving for the new labels.
                for flag in product((False, True), repeat=size):
                    split = [i for i, j in zip(hit, flag) if j]
                    counts["label_splits"] += 1
                    newvars = UNIT[used + size : used + size + len(split)]
                    actual = {x: vertices[x] for x in hit}
                    actual.update(zip(split, newvars))
                    forbidden2 = f0 | {
                        signless(sub(actual[x], vertices[x]), b0) for x in split
                    }
                    tests = []
                    for x in hit:
                        vals = indirect[x] | {add(actual[x], gains[x])}
                        tests.append(
                            (2 if max(changed[x], h) <= 3 else 3, sorted(vals))
                        )
                    for x, y in combinations(hit, 2):
                        v = sub(add(gains[x], gains[y]), g)
                        vals = P[x, y] | {add(add(actual[x], actual[y]), v)}
                        tests.append((card(changed, x, y), sorted(vals)))
                    for b1, f1 in refine(b0, forbidden2, tests):
                        nv = list(vertices)
                        ne = list(edges)
                        center = len(nv)
                        nv.append(g)
                        newcaps = {}
                        for x, d in changed.items():
                            pos = x
                            if x in split:
                                pos = len(nv)
                                nv.append(actual[x])
                                ne.append((x, pos, neg(actual[x])))
                            if x in hit:
                                ne.append((pos, center, sub(gains[x], g)))
                            newcaps[pos] = d
                        newcaps[center] = h
                        after_star(
                            (nv, ne), newcaps, b1, f1, used + size + len(split), depth
                        )


def main():
    t = UNIT[:3]
    graph = (
        [neg(s) for s in t],
        [(i, j, add(t[i], t[j])) for i, j in combinations(range(3), 2)],
    )
    forbidden = {signless(add(add(t[0], t[1]), t[2]), ())}
    visit(graph, {0: 2, 1: 2, 2: 2}, (), frozenset(forbidden), 3, 0)
    print("PASS universal rank proof", dict(counts))
    print("terminal caps", dict(sorted(patterns.items())))


if __name__ == "__main__":
    if len(sys.argv) == 1:
        main()
    elif len(sys.argv) == 2:
        with open(sys.argv[1], "w", encoding="ascii") as trace:
            main()
    else:
        raise SystemExit("usage: uniform.py [diagnostic-output]")
