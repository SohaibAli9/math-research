#!/usr/bin/env python3
"""Build full unit profiles when one side of the sorted deviations is at most four."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import json
from math import isqrt
from random import Random

from paths import ballots_from_intervals, dual
from phases import construct as three
from quartet_layout import Layout, require, witness
from quartets import PAIRS, TRIPLES, packets, short_weight, ungrouped, weight
from search import sequences
from verify import landau, labelled_scores


def scan(demand, counts):
    flags = tuple(int(v > 0) for v in counts[:3])
    budget = [(j+1)*(v-f) for j, (v, f) in enumerate(zip(counts, flags))]
    q = sorted(demand, reverse=True)
    full, paid = [], []
    i = eligible = 0
    while i < len(q):
        for size in (1, 2, 3):
            if i+size <= len(q) and sum(q[i:i+size]) <= budget[size-1]:
                g = tuple(reversed(q[i:i+size]))
                budget[size-1] -= sum(g)
                paid.append(g)
                i += size
                break
        else:
            if len(q)-i < 4:
                break
            full.append(tuple(reversed(q[i:i+4])))
            eligible = len(paid)
            i += 4
    return flags, budget, full, paid, eligible, tuple(q[i:])


def peel(actual, minimum, library, deficit=0):
    """Peel packets, retaining the group-specific layer counts for reinstatement."""
    lifted = defaultdict(list)
    for group in actual:
        t = group[0]-minimum
        require(t >= 0, "negative layer count")
        lifted[tuple(x-t for x in group)].append(t)
    area = sum(sum(g)*len(copies) for g, copies in lifted.items())
    removed = []
    for packet in library:
        need = Counter(packet)
        size = weight(packet)
        while area-size >= deficit and all(len(lifted[g]) >= r for g, r in need.items()):
            removed.append(tuple((g, lifted[g].pop()) for g in packet))
            area -= size
    kept = tuple((g, t) for g, values in lifted.items() for t in values)
    require(area >= deficit, "normalization exhausted the available area")
    return removed, kept


def separate_full(full, tail, baseline):
    if not full:
        return tail, (), []
    raw = full[-1]+tail
    previous = list(full[:-1])
    x = full[-1][-1]
    removed = []
    if x == 1:
        kept = 0
        while previous and previous[-1][0] == 1:
            block = previous.pop()
            if block[-1] > 1:
                raw += block
                break
            if kept < 2:
                raw += block
                kept += 1
            else:
                removed.append(((block, 0),))
    m = max(2, min(3, x))
    parts, groups = peel(previous, m, packets(m), baseline-sum(raw))
    return raw, groups, removed+parts


def restore(plan, stored):
    """Add the same height to each column of a protected group."""
    lifts = defaultdict(list)
    for g, t in stored:
        lifts[g].append(t)
    i = 0
    for g in plan.groups:
        if len(g) > 1:
            t = lifts[g].pop()
            if t:
                plan.rows.extend([(i, len(g))]*t)
                for j in range(i, i+len(g)):
                    plan.heights[j] += t
        i += len(g)
    require(not any(lifts.values()), "unrestored layers")
    return plan


@lru_cache(maxsize=256)
def pure_packet(groups):
    size = len(groups[0])
    counts = [0]*4
    counts[size-1] = weight(groups)//size
    plan = witness(groups, counts, plain=True, limit=250000, trace=True)
    require(plan is not None, "failed pure packet")
    return plan


def append_packet(plan, packet):
    core = pure_packet(tuple(g for g, _ in packet))
    detached = restore(Layout(core.heights.copy(), core.rows.copy(), core.groups), packet)
    offset = len(plan.heights)
    plan.rows.extend((i+offset, s) for i, s in detached.rows)
    plan.heights.extend(detached.heights)


def finish(raw, active, charged, flags, budget, expose, plain):
    parts = []
    residual = list(active)
    for size, family in ((2, PAIRS), (3, TRIPLES)):
        pieces, rest = peel([g for g in charged if len(g) == size], 1, family)
        parts += pieces
        residual.extend(rest)
    amounts = []
    for i, (f, b) in enumerate(zip(flags, budget), 1):
        extra = sum(sum(g) for g, _ in residual if len(g) == i)
        a, rem = divmod(b+extra, i)
        require(not rem, "wrong leftover congruence")
        amounts.append(f+a)
    all_groups = ungrouped(raw)+tuple(g for g, _ in residual)
    d, rem = divmod(weight(all_groups)-sum((i+1)*v for i, v in enumerate(amounts)), 4)
    require(not rem and d >= 0, "wrong quartet count")
    plan = witness(all_groups, tuple(amounts)+(d,), expose, plain, 200000, True)
    if plan is None:
        return None
    restore(plan, residual)
    for g in charged:
        if len(g) == 1:
            plan.rows.extend([(len(plan.heights), 1)]*g[0])
            plan.heights.append(g[0])
    for packet in parts:
        append_packet(plan, packet)
    return plan


def local(demand, counts, expose=0, plain=False, stats=None):
    """One phase, with the requested ordinary row at the left boundary."""
    flags, budget, full, charged, after, tail = scan(demand, counts)
    raw, active, packets4 = separate_full(full, tail, short_weight(budget, flags))
    plan = finish(raw, active, charged, flags, budget, expose, plain)
    if plan is None:
        if stats is not None:
            stats['undo'] += 1
        for i in range(after, len(charged)):
            g = charged[i]
            larger = budget.copy()
            larger[len(g)-1] += sum(g)
            plan = finish(raw+g, active, charged[:i]+charged[i+1:],
                          flags, larger, expose, plain)
            if plan is not None:
                break
    require(plan is not None, f"unresolved local input {demand}, {counts}, {expose}")
    for packet in packets4:
        append_packet(plan, packet)
    plan.rows.sort()
    expected = list(counts)
    if plan.helper:
        length, _, _ = plan.helper
        expected[length] -= 1
        expected[length-1] += 1
        expected[0] += 1
    require(Counter(w for _, w in plan.rows) == Counter(dict(enumerate(expected, 1))),
            "wrong total row counts")
    actual = [0]*len(demand)
    end = 0
    for i, size in plan.rows:
        require(0 <= i < i+size <= len(actual) and i+size >= end, "interval endpoints")
        end = i+size
        for j in range(i, end):
            actual[j] += 1
    if plan.sink_pair:
        i, j = plan.sink_pair
        actual[i] -= 1
        actual[j] += 1
    require(actual == plan.heights and sorted(actual) == sorted(demand), "wrong column counts")
    return plan


def allocate(available, total, pending):
    """Spend fours first. A partially spent source always uses two incidences now."""
    a, b, c, d = available
    require(a and 0 < total <= a+2*b+3*c+4*d+pending, "resource inequality")
    four = min(d, total//4)
    left = total-4*four
    two = triple = take = start = 0
    if four < d:
        if pending == 1:
            if left:
                take = 1
                if left == 3:
                    require(b, "spare double needed with a pending unit")
                    two = 1
                    left -= 2
        elif left >= 2:
            if pending == 2:
                take = 2
            else:
                start = 4
            two = 1
            left -= 2
    else:
        triple = min(c, left//3)
        left -= 3*triple
        two = min(b, left//2)
        left -= 2*two
        if pending == 1 and left:
            take = 1
        elif pending == 2 and left >= 2:
            take = 2
            two += 1
            left -= 2
        elif not pending and left > a:
            require(left == 2 and triple < c, "cannot start a triple")
            start = 3
            two += 1
            left -= 2
    require(left <= a+int(take == 1) and not (start and pending), "allocation")
    return (left, two, triple, four), take, start


def reflect(plan):
    n = len(plan.heights)
    plan.heights.reverse()
    plan.rows = sorted((n-i-w, w) for i, w in plan.rows)
    if plan.helper:
        p, i, j = plan.helper
        plan.helper = p, n-i-p, n-1-j
    if plan.sink_pair:
        i, j = plan.sink_pair
        plan.sink_pair = n-1-i, n-1-j


def assemble(e, stats):
    sources = {i: [] for i in range(1, 5)}
    pending = 0
    waiting = None
    done = []
    first_negative = next((i for i, x in enumerate(e) if x < 0), len(e))
    plain = not any(x > 0 for x in e[first_negative:])
    i = 0
    while i < len(e):
        while i < len(e) and e[i] >= 0:
            if e[i]:
                sources[e[i]].append(i)
            i += 1
        if i == len(e):
            break
        helper = i-1
        require(helper >= 0 and not e[helper], "missing helper")
        labels = defaultdict(list)
        while i < len(e) and e[i] <= 0:
            if e[i]:
                labels[-e[i]].append(i)
            i += 1
        q = [w for w in labels for _ in labels[w]]
        left = tuple(len(sources[s]) for s in range(1, 5))
        counts, take, start = allocate(left, sum(q), pending)
        plan = local(q, counts, take or (2 if start else 0), plain, stats)
        if start:
            reflect(plan)
        order = [None]*len(q)
        swaps = []
        rows = plan.rows.copy()
        roles = []
        stats['phases'] += 1
        if plan.sink_pair:
            low, high = plan.sink_pair
            for j in (low, high):
                order[j] = labels[plan.heights[j]].pop(0)
            require(order[low] < order[high], "wrong chronological correction")
            swaps.append((2 if low < high else 1, order[low], order[high]))
            stats['sink swaps'] += 1
        for j, level in enumerate(plan.heights):
            if order[j] is None:
                order[j] = labels[level].pop()
        if plan.helper:
            p, l, j = plan.helper
            src = sources[p+1].pop()
            rows.remove((l, p))
            rows.remove((j, 1))
            roles.extend([(l, l+p-1, src), (j, j, helper)])
            swaps.append((1 if j == l else 2, src, helper))
            stats['helpers'] += 1
        if take:
            rows.remove((0, take))
        if start:
            rows.remove((len(q)-2, 2))
            src = sources[start].pop()
        roles.extend((l, l+w-1, sources[w].pop()) for l, w in rows)
        if start:
            pending = start-2
            roles.append((len(q)-2, len(q)-1+pending, src))
            waiting = order, roles, swaps
            stats[f'open {pending}'] += 1
        elif take:
            old, previous, changes = waiting
            off = len(old)
            previous.extend((off+l, off+r, x) for l, r, x in roles)
            done.append((old+order, previous, changes+swaps))
            pending, waiting = 0, None
        else:
            if pending:
                stats['deferred'] += 1
            done.append((order, roles, swaps))
    require(waiting is None and not any(sources.values()), "unused rows")
    return ballots(len(e), done)


def ballots(n, blocks):
    cols, rows, priority, swaps = [], [], {}, []
    for sinks, entries, moves in blocks:
        off = len(cols)
        cols.extend(sinks)
        rows.extend((l+off, r+off, x) for l, r, x in entries)
        spans = {x: (l, r) for l, r, x in entries}
        for v, u, z in moves:
            if u in spans:
                if spans[u] == spans[z]:
                    priority[z], priority[u] = -2, -1
                else:
                    priority[u], priority[z] = (-1, 1) if v == 1 else (1, -1)
            swaps.append((v, u+1, z+1))
    rows.sort(key=lambda t: (t[0], t[1], priority.get(t[2], 0)))
    require(all(x < cols[j] for l, r, x in rows for j in range(l, r+1)),
            "misdirected interval upset")
    v = ballots_from_intervals(n, cols, rows)
    for ballot, u, z in swaps:
        row = v[ballot]
        i = row.index(z)
        require(i+1 < len(row) and row[i+1] == u, "interchange is not adjacent")
        row[i], row[i+1] = u, z
    return v


def construct(scores, stats=None):
    d = tuple(scores)
    if not landau(d):
        raise ValueError("invalid score list")
    e = tuple(x-i for i, x in enumerate(d))
    if max(e) > 4:
        if min(e) < -4:
            return None
        v = construct(dual(d), stats)
        v = [[len(d)+1-x for x in reversed(row)] for row in v]
    elif max(e) < 4:
        return three(d)
    else:
        v = assemble(e, stats if stats is not None else Counter())
    require(labelled_scores(v) == d, f"incorrect final degrees {d}")
    return v


def tests(through, total):
    stats = Counter()
    count = 0
    for m in range(1, through+1):
        for d in sequences(m):
            count += construct(d, stats) is not None
    print(f"PASS {count} bound-four profiles through {through}, {dict(stats)}", flush=True)
    # Force the partially spent triple and its interaction with a new
    # four. The fresh runs in random tests often carry excess singles.
    prefix = (4, 3, 2, 1, 0)+(-1,)*6+(1, 0, -1, -1)*2
    for end in [(1, 0, -1, -1, -1), (4, 3, 2, 1, 0, -1, -1, -1, 1, 0)+(-1,)*10]:
        special = Counter()
        construct(tuple(i+x for i, x in enumerate(prefix+end)), special)
        require(special['open 1'] == 1, "failed to exercise the unit carry")
    print("PASS two unit-carry examples, including a fresh four")
    # Both the helper and an internal sink swap occur in this input,
    # after adding a layer to a protected group.
    q = (1,)*7+(2,)*4+(3, 3, 4, 5, 6)
    e = (4,)*9+(3, 2, 1, 0)+tuple(-i for i in q)+(1, 0)+(-1,)*7
    special = Counter()
    construct(tuple(i+x for i, x in enumerate(e)), special)
    require(special['helpers'] and special['sink swaps'], "missing joint correction")
    # The answer uses a group formerly charged against the doubles.
    q = (1, 2, 2, 3, 4, 4, 5, 5, 5, 5, 5, 5)
    e = (4,)*5+(3,)*5+(2,)*5+(1, 0)+tuple(-i for i in q)
    special.clear()
    d = tuple(i+x for i, x in enumerate(e))
    v = construct(d, special)
    require(special['undo'] == 1, "failed to exercise the charge reversal")
    from robust import count_upsets
    require(count_upsets(v) == sum(x for x in e if x > 0), "one-phase minimality")
    print("PASS joint correction and charge reversal with a minimum-upset profile")
    rng = Random(261215764)
    stats.clear()
    for _ in range(total):
        e, bank = [], 0
        for j in range(rng.randint(1, 8), 0, -1):
            top = 4 if not e else rng.randint(1, 4)
            p = [i for i in range(1, top+1) for _ in range(rng.randint(1, 4))]
            if top == 4:
                p.extend([4]*rng.randint(0, 9))
            e.extend(sorted(p, reverse=True)+[0])
            bank += sum(p)
            t = bank if j == 1 else rng.randint(1, bank)
            bank -= t
            h = (isqrt(8*t+1)-1)//2
            top = rng.randint(max(1, h-2), h)
            q = list(range(1, top+1))
            spare = t-sum(q)
            while spare:
                z = rng.randint(1, min(top, spare))
                q.append(z)
                spare -= z
            e.extend(-x for x in sorted(q))
        construct(tuple(i+x for i, x in enumerate(e)), stats)
    print(f"PASS {total} generated bound-four cases, {dict(stats)}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, default=13)
    parser.add_argument('--stress', type=int, default=1200)
    parser.add_argument('scores', type=int, nargs='*')
    args = parser.parse_args()
    if args.scores:
        v = construct(args.scores)
        if not v:
            parser.error('outside the one-sided bound')
        print(json.dumps(dict(scores=args.scores, ballots=v)))
    else:
        tests(args.through, args.stress)
