#!/usr/bin/env python3
"""Independent modulo-five calculation at minimum degree seven.

Paths are stored as lists of (vertex set, weight). Before building a child,
test the old paths plus one arm through the center. This pruning is optional.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
import sys

K = 5
ALL = 31
R = range(5)
ROT = tuple(
    tuple(((mask << a) | (mask >> (5 - a))) & ALL for mask in range(32)) for a in R
)
MEMBERS = tuple(tuple(i for i in R if mask >> i & 1) for mask in range(32))
NEEDED = (0, 0, 3, 3, 4, 5)
counts = Counter()


def scan(graph, marks, caps):
    a, e = graph
    result = {}
    p = [[0] * len(marks) for _ in marks]
    for i, x in enumerate(marks):
        if not i:
            continue
        targets = {marks[j]: j for j in range(i)}
        stack = [(x, 1 << x, a[x])]
        while stack:
            v, seen, cost = stack.pop()
            if v in targets:
                j = targets[v]
                p[i][j] |= 1 << cost
                p[j][i] = p[i][j]
                if p[i][j].bit_count() >= NEEDED[max(caps[i], caps[j])]:
                    return None
                result.setdefault((i, j), []).append((seen, cost))
            for u, weight in e[v].items():
                if not seen >> u & 1:
                    stack.append((u, seen | 1 << u, (cost + weight + a[u]) % K))
    for (i, j), ls in result.items():
        if not p[i][j]:
            raise ArithmeticError("missing pair")
    if len(result) != len(marks) * (len(marks) - 1) // 2:
        raise ArithmeticError("disconnected")
    return p, result


def visit(graph, marks, caps, depth):
    data = scan(graph, marks, caps)
    if data is None:
        return
    counts["states"] += 1
    if depth > 9:
        raise ArithmeticError("depth limit")
    p, previous = data
    a, e = graph
    for (i, j), ls in previous.items():
        if p[i][j].bit_count() != 4:
            continue
        for z, vertex in enumerate(marks):
            if z in (i, j) or p[i][z].bit_count() != 4 or p[j][z].bit_count() != 4:
                continue
            u, v = (MEMBERS[ALL ^ p[q][z]][0] for q in (i, j))
            t = (u + v - a[vertex]) % K
            if (not p[i][j] >> t & 1) or any(
                cost == t and not seen >> vertex & 1 for seen, cost in ls
            ):
                counts["triads"] += 1
                return

    kept = tuple(i for i, d in enumerate(caps) if d <= 4)
    if len(kept) < 2:
        raise ArithmeticError("terminal extinction")
    if sum(caps[i] == min(caps) for i in kept) < 2:
        raise ArithmeticError("unique minimum")
    counts["depth"] = max(counts["depth"], depth)
    counts["width"] = max(counts["width"], len(kept))
    # Forbid one old position on an old path.
    without = {}
    for i in kept:
        for j, k in combinations((v for v in kept if v != i), 2):
            mask = 0
            for used, cost in previous[k, j]:
                if not used >> marks[i] & 1:
                    mask |= 1 << cost
            without[i, j, k] = without[i, k, j] = mask

    for size in range(2, min(len(kept), 5) + 1):
        for hit in combinations(kept, size):
            deg = {i: caps[i] + int(i in hit) for i in kept}
            h = min(deg.values())
            if h < size:
                continue
            if sum(v == 2 for v in deg.values()) >= 2:
                counts["resets"] += 1
                continue
            counts["hitsets"] += 1
            rest = hit[1:]
            pairs = list(combinations(rest, 2))
            thresholds = {i: NEEDED[max(h, deg[i])] for i in kept}
            gains = [0] * len(marks)
            domains = [MEMBERS[ALL ^ p[hit[0]][i]] for i in rest]
            for g in R:
                for misses in product(*domains):
                    for i, t in zip(rest, misses):
                        gains[i] = (g - t) % K
                    if any(
                        p[i][j] >> ((g - gains[i] - gains[j]) % K) & 1 for i, j in pairs
                    ):
                        continue
                    counts["stars"] += 1
                    extra = {}
                    for i in kept:
                        mask = 0
                        for z in hit:
                            if i != z:
                                mask |= ROT[gains[z]][p[i][z]]
                        if mask.bit_count() >= thresholds[i]:
                            break
                        extra[i] = mask
                    else:
                        choices = []
                        for i in hit:
                            opts = []
                            domain = (
                                R
                                if extra[i].bit_count() < thresholds[i] - 1
                                else [(c - gains[i]) % K for c in MEMBERS[extra[i]]]
                            )
                            for b in domain:
                                gain = (gains[i] + b - g) % K
                                change = {}
                                for j in kept:
                                    if j == i:
                                        continue
                                    v = 0
                                    for z in hit:
                                        if z not in (i, j):
                                            u = (
                                                without[i, j, z]
                                                if b == a[marks[i]]
                                                else p[j][z]
                                            )
                                            v |= ROT[gains[z]][u]
                                    change[j] = ROT[gain][v]
                                    if (change[j] | p[i][j]).bit_count() >= NEEDED[
                                        max(deg[i], deg[j])
                                    ]:
                                        break
                                else:
                                    opts.append((b, change))
                            if not opts:
                                break
                            choices.append(opts)
                        else:
                            for assigned in product(*choices):
                                choose = dict(zip(hit, assigned))
                                for i, j in combinations(hit, 2):
                                    bi, left = choose[i]
                                    bj, right = choose[j]
                                    w = (bi + bj + gains[i] + gains[j] - g) % K
                                    mask = p[i][j] | left[j] | right[i] | (1 << w)
                                    if mask.bit_count() >= NEEDED[max(deg[i], deg[j])]:
                                        break
                                else:
                                    center = len(a)
                                    labels = a + [g]
                                    adj = [row.copy() for row in e] + [{}]
                                    fresh = []
                                    for i in kept:
                                        x = marks[i]
                                        if i in hit:
                                            b = choose[i][0]
                                            if b != a[x]:
                                                y = len(labels)
                                                labels.append(b)
                                                adj.append({x: -b})
                                                adj[x][y] = -b
                                                x = y
                                            adj[x][center] = adj[center][x] = (
                                                gains[i] - g
                                            )
                                        fresh.append(x)
                                    visit(
                                        (labels, adj),
                                        fresh + [center],
                                        list(deg.values()) + [h],
                                        depth + 1,
                                    )


def main():
    for t in combinations_with_replacement(R, 3):
        if sum(t) % K == 0:
            continue
        labels = [(-i) % K for i in t]
        adj = [{v: t[v] + t[i] for v in range(3) if v != i} for i in range(3)]
        visit((labels, adj), [0, 1, 2], [2, 2, 2], 0)
        print(t, counts["states"], file=sys.stderr, flush=True)
    print("PASS k=5 degree=7", dict(counts))


if __name__ == "__main__":
    main()
