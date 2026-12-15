#!/usr/bin/env python3
"""Exact linear-identity search on abelian-group networks.

A row is the coefficient vector of a sum of formal group elements.
Rows in a lattice are known to vanish. A list of rows must be nonzero.
No division in the ambient abelian group is used.
"""

from collections import Counter
from itertools import combinations
import argparse
import sys


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def neg(a):
    return tuple(-x for x in a)


def mul(a, n):
    return tuple(x * n for x in a)


def lincomb(a, m, b, n):
    return tuple(x * m + y * n for x, y in zip(a, b))


def rem(f, rows):
    for i, r in rows:
        if f[i]:
            q = f[i] // r[i]
            if q:
                f = lincomb(f, 1, r, -q)
    return f


def insert(rows, x):
    """Echelon basis over Z, using only row swaps, signs, and integer multiples."""
    out = list(rows)
    j = 0
    while any(x):
        i = next(i for i, v in enumerate(x) if v)
        if x[i] < 0:
            x = neg(x)
        while j < len(out) and out[j][0] < i:
            j += 1
        if j == len(out) or out[j][0] > i:
            out.insert(j, (i, x))
            break
        r = out[j][1]
        if x[i] < r[i]:
            x, r = r, x
            out[j] = i, r
        x = lincomb(x, 1, r, -(x[i] // r[i]))
    return tuple(out)


def msign(x):
    return x if next((a for a in x if a), 0) >= 0 else neg(x)


def distinct(f, rows):
    x = rem(f, rows)
    y = rem(neg(x), rows)
    return min(x, y)


def impose(rows, neq, x):
    new = insert(rows, x)
    different = frozenset(distinct(t, new) for t in neq)
    if not all(map(any, different)):
        return None
    return new, different


def vars_at(n, start, count):
    if start + count > n:
        raise ArithmeticError("too few variables")
    return tuple(
        tuple(int(i == n - 1 - j) for i in range(n))
        for j in range(start, start + count)
    )


class Symbolic:
    def __init__(self, rank, limit, depth, keep):
        self.keep = keep
        self.rank = rank
        self.limit = limit
        self.depth = depth
        self.stats = Counter()
        self.dim = 3 + depth * (2 * rank + 4)
        self.zero = (0,) * self.dim
        self.loss = None
        self.maxwidth = 0
        self.widths = Counter()
        self.beads = Counter()

    def split(self, rows, neq, queries, threshold=None):
        rank = threshold or self.rank
        self.stats["checks"] += 1
        if self.limit and self.stats["checks"] > self.limit:
            raise RuntimeError("check budget")
        best = None
        shrunk = []
        for paths in queries:
            if len(paths) < rank:
                continue
            vals = tuple(sorted({rem(s, rows) for s in paths}))
            if len(vals) < rank:
                continue
            shrunk.append(vals)
            # If r weights are not all distinct, at least one pair is equal.
            # Try to choose r with many pairs already known to differ.
            # Every tested triple is a sound branching point.
            for group in (vals[:rank],):
                options = []
                for x, y in combinations(group, 2):
                    t = distinct(sub(x, y), rows)
                    if t not in neq:
                        options.append(t)
                if not options:
                    self.stats["rank_contradiction"] += 1
                    return
                if best is None or len(options) < len(best):
                    best = options
            if len(best) == 1:
                break
        if best is None:
            self.stats["leaves"] += 1
            yield rows, neq
            return
        for t in best:
            out = impose(rows, neq, t)
            if out is not None:
                yield from self.split(*out, queries, rank)
            else:
                self.stats["nonzero_contradiction"] += 1
            neq = neq | {t}

    def scan(self, rows, neq, H, used, terms, history):
        n = len(H)
        d = len(history)
        self.stats["states"] += 1
        self.stats["depth" + str(d)] += 1
        if self.stats["states"] % 100 == 0:
            print("states", self.stats, self.widths, file=sys.stderr, flush=True)
        self.maxwidth = max(self.maxwidth, len(terms))
        self.widths[tuple(sorted(t for x, t in terms))] += 1
        if not terms:
            self.loss = (history, rows, neq, H)
            return
        if d >= self.depth:
            self.loss = ("depth", history, rows, neq, H)
            return
        kk = self.rank
        terminals = tuple(x for x, t in terms)
        P = weights(H, terminals, rows)
        for size in range(min(len(terms), self.keep + 1), 1, -1):
            for hit in combinations(terminals, size):
                newdeg = {x: b + int(x in hit) for x, b in terms}
                bound = min(newdeg.values())
                if bound < size:
                    continue
                remaining = tuple(newdeg)
                if sum(t == 2 for t in newdeg.values()) >= 2:
                    self.stats["triangle_resets"] += 1
                    continue
                live = tuple(x for x in hit if x in remaining)
                # Full paths to v from hit vertex x gain f[x], first f=0.
                g, *ff = vars_at(self.dim, used, size)
                f = dict(zip(hit, (self.zero, *ff)))
                newneq = set(neq)
                for x, y in combinations(hit, 2):
                    extra = sub(add(f[x], f[y]), g)
                    for w in P[x, y]:
                        newneq.add(distinct(add(w, extra), rows))
                assert all(map(any, newneq))
                star = tuple((x, sub(f[x], g)) for x in hit)
                before3 = []
                before4 = []
                for x in terminals:
                    vals = set()
                    for y in hit:
                        if x == y:
                            continue
                        for path in P.get((x, y), P.get((y, x))):
                            vals.add(add(path, f[y]))
                    (before3 if max(newdeg[x], bound) <= kk else before4).append(vals)
                possibilities = []
                for constraint in self.split(rows, frozenset(newneq), before3, kk):
                    possibilities.extend(self.split(*constraint, before4, kk + 1))
                for localrows, localneq in possibilities:
                    for bits in range(1 << len(live)):
                        self.stats["networks"] += 1
                        split = tuple(x for i, x in enumerate(live) if bits >> i & 1)
                        W = vars_at(self.dim, used + size, len(split))
                        targets = {x: n + 1 + j for j, x in enumerate(split)}
                        child = [(a, dict(E)) for a, E in H]
                        child.append((g, {}))
                        diff = set(localneq)
                        for x, w in zip(split, W):
                            diff.add(distinct(sub(w, H[x][0]), localrows))
                            child.append((w, {x: neg(w)}))
                            child[x][1][targets[x]] = neg(w)
                        for x, w in star:
                            u = targets.get(x, x)
                            child[n][1][u] = child[u][1][n] = w
                        nxt = tuple((targets.get(x, x), newdeg[x]) for x in remaining)
                        nxt += ((n, bound),)
                        seen = history + [(terms, hit, split)]
                        ndeg = dict(nxt)
                        query, path_info = collect(child, tuple(ndeg), localrows)
                        straightforward = [
                            v
                            for (x, y), v in query.items()
                            if max(ndeg[x], ndeg[y]) <= kk
                        ]
                        tests = []
                        for cr in self.split(
                            localrows, frozenset(diff), straightforward
                        ):
                            tests.extend(self.split(*cr, tuple(query.values()), kk + 1))
                        if not tests:
                            continue
                        guards = []
                        if bound <= kk + 1:
                            for (x, y), vals in query.items():
                                if len(vals) < kk or max(ndeg[x], ndeg[y]) <= kk:
                                    continue
                                if min(ndeg[x], ndeg[y]) > kk + 1:
                                    continue
                                others = {
                                    v
                                    for v, t in nxt
                                    if v != x and v != y and t <= kk + 1
                                }
                                for forbidden in shields(child, x, y, others):
                                    test = {
                                        wt
                                        for z, wt in path_info[x, y]
                                        if z.isdisjoint(forbidden)
                                    }
                                    if len(test) >= kk:
                                        guards.append(test)
                        for result in tests:
                            for newrows, different in self.split(*result, guards):
                                future = tuple((x, t) for x, t in nxt if t <= self.keep)
                                self.scan(
                                    newrows,
                                    different,
                                    child,
                                    used + size + len(split),
                                    future,
                                    seen,
                                )
                                if self.loss is not None:
                                    return

    def go(self):
        T = vars_at(self.dim, 0, 3)
        E = [(neg(x), {}) for x in T]
        for x, y in combinations(range(3), 2):
            E[x][1][y] = E[y][1][x] = add(T[x], T[y])
        self.scan(
            (),
            frozenset({distinct(add(add(T[0], T[1]), T[2]), ())}),
            E,
            3,
            tuple((i, 2) for i in range(3)),
            [],
        )
        if self.loss is not None:
            print("OPEN BRANCH", self.loss[0], flush=True)
            rows, neq, H = self.loss[-3:]

            def sparse(v):
                return (
                    " ".join(f"{n}*x{self.dim - 1 - i}" for i, n in enumerate(v) if n)
                    or "0"
                )

            print("relations", [sparse(r) for i, r in rows])
            print("nonzero", [sparse(v) for v in sorted(neq)])
            print(
                "graph",
                [(sparse(a), [(u, sparse(b)) for u, b in e.items()]) for a, e in H],
            )
        else:
            print("CLOSED")
        print(self.stats, self.widths)


def shields(G, x, y, others):
    candidates = {frozenset({i}) for i in others}
    small = []
    while candidates:
        nxt = set()
        for s in candidates:
            if any(t <= s for t in small):
                continue
            near = {j for i in s for j in G[i][1]}
            if x in near and y in near:
                small.append(s)
                yield s
            else:
                for j in near - s - {x, y}:
                    nxt.add(s | {j})
        candidates = nxt


def collect(G, terminals, rows):
    reduced = [(rem(a, rows), {y: rem(e, rows) for y, e in E.items()}) for a, E in G]
    order = {x: i for i, x in enumerate(terminals)}
    result = {}
    info = {}
    for s in terminals[:-1]:

        def dfs(x, seen, cost):
            if x in order and order[s] < order[x]:
                w = rem(cost, rows)
                result.setdefault((s, x), set()).add(w)
                info.setdefault((s, x), []).append((seen, w))
            for y, e in reduced[x][1].items():
                if y not in seen:
                    dfs(y, seen | {y}, add(add(cost, e), reduced[y][0]))

        dfs(s, {s}, reduced[s][0])
    return result, info


def weights(G, terminals, rows):
    return collect(G, terminals, rows)[0]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--rank", type=int, default=3)
    p.add_argument("--depth", type=int, default=7)
    p.add_argument("--limit", type=int, default=0)
    p.add_argument("--keep", type=int, default=3)
    args = p.parse_args()
    Symbolic(args.rank, args.limit, args.depth, args.keep).go()
