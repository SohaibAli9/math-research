#!/usr/bin/env python3
"""One-sided deviation bound three, with arbitrary runs of both signs.

All counts are integral. The finite reductions are in PROOF.md and triples.py.
This file also assembles explicit ballots without a general-purpose solver.
"""

import argparse
import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import permutations, product

from paths import ballots_from_intervals, dual, pair_demands
from search import sequences
from triples import H, L, PACKETS, S, TAILS, check, layout, template, weight
from verify import landau, labelled_scores


def special_check(groups, mode, certificate):
    """Check optional nested pair, exposed boundary, and possible layer additions."""
    blocks, heights, rows, nested = certificate
    if sorted(groups) != sorted(blocks):
        raise ArithmeticError("wrong template input")
    one = max(0, mode)
    two = int(mode == -1)
    extra = int(nested is not None)
    t, rem = divmod(sum(heights)-one-2*two, 3)
    if rem or t < extra:
        raise ArithmeticError("wrong residue")
    check(sum(groups, ()), (one+extra, two+extra, t-extra), (heights, rows), blocks)
    data = list(rows)
    if nested is not None:
        i, j = nested
        if not i <= j <= i+1:
            raise ArithmeticError("wrong nested intervals")
        data.remove((i, 2))
        data.remove((j, 1))
    if one and (0, 1) not in data:
        raise ArithmeticError("missing exposed length-one row")
    if two and ((0, 2) not in data or (0, 1) in rows):
        raise ArithmeticError("cannot extend the initial double to the left")


@lru_cache(maxsize=256)
def special(groups, mode):
    """Use triples, plus mode ordinary singles, or one exposed double if mode=-1.

    A pair [i,i+1], [j,j] with j=i or i+1 can stand for one size-three
    supply using a zero-deviation candidate. Its location is returned.
    """
    for blocks in sorted(set(permutations(groups))):
        centers, n = set(), 0
        for g in blocks:
            if len(g) == 3:
                centers.add(n+1)
            n += len(g)
        for parts in product(*(sorted(set(permutations(g))) for g in blocks)):
            heights = sum(parts, ())
            for j in (range(n) if mode == 2 else (0,)):
                ordinary = [(0, 2)] if mode == -1 else [(0, 1), (j, 1)][:mode]
                candidates = [None] + [(k, z) for k in range(n-1) for z in (k, k+1)]
                for nested in candidates:
                    rows = ordinary.copy()
                    if nested is not None:
                        rows += [(nested[0], 2), (nested[1], 1)]
                    if any(w == 1 and (l in centers or (l == 0 and mode == -1)) for l, w in rows):
                        continue
                    left = list(heights)
                    for l, w in rows:
                        for k in range(l, l+w):
                            left[k] -= 1
                    # Once the short rows are fixed, remaining triples are forced.
                    for k in range(n-2):
                        if left[k] > 0:
                            rows.extend([(k, 3)]*left[k])
                            left[k+1] -= left[k]
                            left[k+2] -= left[k]
                            left[k] = 0
                    if any(left):
                        continue
                    rows.sort()
                    end = [l+w for l, w in rows]
                    if end != sorted(end):
                        continue
                    result = (blocks, heights, tuple(rows), nested)
                    special_check(groups, mode, result)
                    return result
    raise ArithmeticError(f"unverified special case {groups}, {mode}")


def special_tests():
    counts = Counter()
    for x, y, z, tail in product(range(3), range(3), range(2), TAILS):
        if x and y:
            continue
        g = tuple(sorted((L,)*x + (H,)*y + (S,)*z + ((tail,) if tail else ())))
        for mode in (-1, 0, 1, 2):
            if (weight(g)-mode) % 3 == 0:
                special_check(g, mode, special(g, mode))
                counts[mode] += 1
    print(f"PASS {sum(counts.values())} special templates {dict(sorted(counts.items()))}", flush=True)


def sparse(q, mode):
    """Handle no doubles, or a single double whose end must remain extendible."""
    q = sorted(q, reverse=True)
    offsets = defaultdict(list)
    packets = []
    removed = []
    i = 0
    while i < len(q):
        if mode >= q[i]:
            mode -= q[i]
            removed.append(q[i])
            i += 1
        else:
            if i+2 < len(q):
                x, y, z = q[i:i+3]
                offsets[1, y-z+1, x-z+1].append(z-1)
            else:
                offsets[tuple(q[i:][::-1])].append(0)
            i += 3
    if mode not in (-1, 0, 1, 2):
        raise ArithmeticError("unexpected remaining count")
    available = Counter({g: len(v) for g, v in offsets.items()})
    for packet in PACKETS:
        while Counter(packet) <= available:
            packets.append(packet)
            available.subtract(packet)
    rest = tuple(sorted(available.elements()))
    blocks, h, starts, nested = special(rest, mode)
    heights, rows = [], list(starts)
    for g in blocks:
        extra = offsets[g].pop()
        rows.extend([(len(heights), 3)]*extra)
        heights.extend(v+extra for v in h[len(heights):len(heights)+len(g)])
    for packet in packets:
        for g, (part, partial) in template(packet, 0, 0):
            extra = offsets[g].pop()
            rows.extend([(len(heights), 3)]*extra)
            rows.extend((len(heights)+j, d) for j, d in partial)
            heights.extend(v+extra for v in part)
    for x in removed:
        rows.extend([(len(heights), 1)]*x)
        heights.append(x)
    return heights, sorted(rows), nested


def short_rows(demands, doubles):
    # The first theorem's packing. If singles are needed, split a bridge
    # or an isolated pair first, so a singleton is exposed at an end.
    q = sorted(demands, reverse=True)
    order, pairs, singles = pair_demands(list(zip(q, range(len(q)))))
    idx = {x: j for j, x in enumerate(order)}
    rows = []
    pairs.sort(key=lambda uv: min(idx[x] for x in uv))
    for j, (u, v) in enumerate(pairs):
        if j < len(pairs)-doubles:
            singles.extend((u, v))
        else:
            rows.append((min(idx[u], idx[v]), 2))
    rows.extend((idx[v], 1) for v in singles)
    return [q[v] for v in order], sorted(rows), None


def local(demands, r, s, t):
    if not t:
        result = short_rows(demands, s)
    elif not s:
        result = sparse(demands, r)
    elif not r and s == 1:
        result = sparse(demands, -1)
    else:
        h, rows = layout(r, s, t, demands)
        result = h, rows, None
    h, rows, nested = result
    add = int(nested is not None)
    check(demands, (r+add, s+add, t-add), (h, rows))
    return result


def allocation(r, s, t, total):
    """Return local counts of lengths 1,2,3 and the length to extend later."""
    if r < 1 or total > r+2*s+3*t:
        raise ArithmeticError("resource inequalities")
    if total <= r+2*s:
        doubles = min(s, total//2)
        return total-2*doubles, doubles, 0, 0
    triples = (total-r-2*s+2)//3
    left = total-3*triples
    if left == -1:
        return 0, 1, triples-1, 2
    if left == 0:
        return 0, 0, triples, 0
    doubles = min(s, (left-1)//2)
    singles = left-2*doubles
    return singles, doubles, triples, int(singles > r)


def orient_block(heights, rows, nested, before, after):
    """Expose the required endpoint on the requested side."""
    if not before and not after:
        return heights, rows, nested
    n = len(heights)
    for _ in range(2):
        pool = rows.copy()
        if nested is not None:
            i, j = nested
            pool.remove((i, 2))
            pool.remove((j, 1))
        if before and (0, 1) in pool:
            return heights, rows, nested
        if after and (n-after, after) in pool and not (after == 2 and (n-1, 1) in rows):
            return heights, rows, nested
        heights = heights[::-1]
        rows = sorted((n-l-w, w) for l, w in rows)
        if nested is not None:
            nested = n-2-nested[0], n-1-nested[1]
    raise ArithmeticError("no required exposed row")


def vote(m, blocks):
    sinks, rows, nested = [], [], []
    for order, data, pair in blocks:
        origin = len(sinks)
        sinks.extend(order)
        rows.extend((origin+l, origin+r, x) for l, r, x in data)
        if pair:
            nested.extend(pair)
    priority = {}
    swaps = []
    for u, z, common_left in nested:
        # Put the two rows next to each other at the shared endpoint.
        priority[u] = -1 if common_left else 1
        priority[z] = 1 if common_left else -1
        swaps.append((1 if common_left else 2, u+1, z+1))
    rows.sort(key=lambda row: (row[0], row[1], priority.get(row[2], 0)))
    if any(v >= sinks[j] for l, r, v in rows for j in range(l, r+1)):
        raise ArithmeticError("a sink is too early")
    ballots = ballots_from_intervals(m, sinks, rows)
    for voter, u, z in swaps:
        row = ballots[voter]
        i = row.index(z)
        if i+1 >= len(row) or row[i+1] != u:
            raise ArithmeticError("not consecutive at the shared endpoint")
        row[i], row[i+1] = u, z
    return ballots


def assemble(e, stats):
    sources = {1: [], 2: [], 3: []}
    ready = []
    pending = None
    i = 0
    while i < len(e):
        while i < len(e) and e[i] >= 0:
            if e[i]:
                sources[e[i]].append(i)
            i += 1
        if i == len(e):
            break
        zero = i-1
        if zero < 0 or e[zero] != 0:
            raise ArithmeticError("missing zero before a negative run")
        group = defaultdict(list)
        while i < len(e) and e[i] <= 0:
            if e[i]:
                group[-e[i]].append(i)
            i += 1
        q = [w for w, ids in group.items() for _ in ids]
        r, s, t = (len(sources[v]) for v in (1, 2, 3))
        one, two, three, after = allocation(r+int(pending is not None), s, t, sum(q))
        before = pending is not None and one > 0
        if pending and after:
            raise ArithmeticError("two open rows")
        if stats is not None:
            stats['runs'] += 1
            if after:
                stats[f'open length {after}'] += 1
            if pending and not before:
                stats['deferred'] += 1
        h, rows, compound = orient_block(*local(q, one, two, three), before, after)
        order = [group[v].pop() for v in h]
        data, pairs = [], []
        if compound is not None:
            if stats is not None:
                stats['nested'] += 1
            l, j = compound
            u = sources[3].pop()
            rows.remove((l, 2))
            rows.remove((j, 1))
            data.extend([(l, l+1, u), (j, j, zero)])
            pairs.append((u, zero, l == j))
        if before:
            rows.remove((0, 1))
        if after:
            rows.remove((len(h)-after, after))
            new_src = sources[after+1].pop()
        data.extend((l, l+w-1, sources[w].pop()) for l, w in rows)

        if after:
            data.append((len(h)-after, len(h), new_src))
            pending = (order, data, pairs)
        elif before:
            old_order, old_rows, old_pairs = pending
            off = len(old_order)
            old_rows.extend((off+l, off+r, x) for l, r, x in data)
            ready.append((old_order+order, old_rows, old_pairs+pairs))
            pending = None
        else:
            ready.append((order, data, pairs))
    if pending or any(sources.values()):
        raise ArithmeticError("unused supply")
    return vote(len(e), ready)


def construct(scores, stats=None):
    d = tuple(scores)
    if not landau(d):
        raise ValueError("not a score sequence")
    e = tuple(x-i for i, x in enumerate(d))
    if max(e) <= 3:
        ballots = assemble(e, stats)
    elif min(e) >= -3:
        v = construct(dual(d), stats)
        ballots = [[len(d)+1-x for x in reversed(row)] for row in v]
    else:
        return None
    if labelled_scores(ballots) != d:
        raise ArithmeticError(f"bad labelled realization for {d}")
    return ballots


def stress():
    from math import isqrt
    from random import Random

    random = Random(261215764)
    stats = Counter()
    for _ in range(2500):
        e, balance = [], 0
        for step in range(random.randint(1, 7), 0, -1):
            p = [1]*random.randint(1, 5)+[2]*random.randint(0, 5)
            if 2 in p:
                p += [3]*random.randint(0, 7)
            e += sorted(p, reverse=True)+[0]
            balance += sum(p)
            total = balance if step == 1 else random.randint(1, balance)
            balance -= total
            max_level = (isqrt(8*total+1)-1)//2
            level = random.randint(max(1, max_level-2), max_level)
            q = list(range(1, level+1))
            left = total-sum(q)
            while left:
                x = random.randint(1, min(level, left))
                q.append(x)
                left -= x
            e += [-x for x in sorted(q)]
        d = tuple(i+x for i, x in enumerate(e))
        construct(d, stats)
    if any(not stats[k] for k in ('nested', 'open length 1', 'open length 2', 'deferred')):
        raise ArithmeticError("missing stress-test coverage")
    print(f"PASS 2500 generated examples {dict(stats)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=13)
    parser.add_argument("scores", type=int, nargs="*")
    args = parser.parse_args()
    if args.scores:
        b = construct(args.scores)
        if b is None:
            parser.error("outside the one-sided bound")
        print(json.dumps(dict(scores=args.scores, ballots=b)))
        return
    special_tests()
    stats = Counter()
    for n in range(1, args.through+1):
        checked = 0
        for s in sequences(n):
            try:
                if construct(s, stats):
                    checked += 1
            except Exception:
                print(f"Failed on {s}")
                raise
        print(f"PASS m={n:2d} bound-three profiles {checked}", flush=True)
    print(f"PASS {dict(stats)}")
    stress()


if __name__ == "__main__":
    main()
