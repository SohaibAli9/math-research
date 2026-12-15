#!/usr/bin/env python3
"""Construct a unit profile when max(d[i]-i) <= 2 or its dual (i from zero).

This algorithm uses no matching search. Lists of candidates here use zero-based
indices until the conversion to the public ballot format at the end.
"""

from argparse import ArgumentParser

from verify import landau, labelled_scores, verify


def dual(d):
    return tuple(len(d) - 1 - x for x in reversed(d))


def pair_demands(demands):
    """Return a path order on sinks and a maximum packing of two-sink rows."""
    levels = sorted(demands, reverse=True)
    order, double, leftover = [], [], []
    for k in range(0, len(levels) - 1, 2):
        a, u = levels[k]
        b, v = levels[k + 1]
        if a - b not in (0, 1):
            raise ArithmeticError("missing demand level")
        double.extend([(u, v)] * b)
        if a == b:
            order.extend([v, u])
        else:
            leftover.append([v, u])  # unpaired incidence at the last sink
    if len(levels) % 2:
        a, u = levels[-1]
        if a != 1:
            raise ArithmeticError("last demand is not one")
        leftover.append([u])
    for k in range(0, len(leftover) - 1, 2):
        left, right = leftover[k:k+2]
        order.extend(left)
        order.extend(reversed(right))
        double.append((left[-1], right[-1]))
    single = []
    if len(leftover) % 2:
        order.extend(leftover[-1])
        single.append(leftover[-1][-1])
    return order, double, single


def intervals(e):
    """Assign each positive deviation an interval in a constructed sink order."""
    pending = {1: [], 2: []}
    order, adj = [], {}
    i = 0
    while i < len(e):
        while i < len(e) and e[i] >= 0:
            if e[i]:
                pending[e[i]].append(i)
            i += 1
        demands = []
        while i < len(e) and e[i] <= 0:
            if e[i]:
                demands.append((-e[i], i))
            i += 1
        if not demands:
            continue
        path, pairs, singles = pair_demands(demands)
        order.extend(path)
        # Each phase has a new positive deviation of size one. Use full
        # doubles whenever available, splitting only the unfilled pairs.
        for u, v in pairs:
            if pending[2]:
                adj[pending[2].pop()] = (u, v)
            else:
                singles.extend([u, v])
        for u in singles:
            adj[pending[1].pop()] = (u,)
    if pending[1] or pending[2]:
        raise ArithmeticError("unused supply")
    index = {x: j for j, x in enumerate(order)}
    rows = []
    for source, neighbors in adj.items():
        ends = [index[x] for x in neighbors]
        if max(ends) - min(ends) + 1 != len(ends) or any(t <= source for t in neighbors):
            raise ArithmeticError("bad interval or backward edge")
        rows.append((min(ends), max(ends), source))
    return order, sorted(rows)


def ballots_from_intervals(n, sinks, rows):
    """Rows (left, right, source) have nondecreasing left and right endpoints."""
    if any(a[0] > b[0] or a[1] > b[1] for a, b in zip(rows, rows[1:])):
        raise ArithmeticError("endpoints are not monotone")
    zeros = sorted(set(range(n)) - set(sinks) - {src for _, _, src in rows})
    before = [[] for _ in sinks]
    after = [[] for _ in sinks]
    for left, right, src in rows:
        before[left].append(src)
        after[right].append(src)
    u = zeros.copy()
    for j, sink in enumerate(sinks):
        u.extend(before[j])
        u.append(sink)
    v = []
    for j in reversed(range(len(sinks))):
        v.extend(reversed(after[j]))
        v.append(sinks[j])
    v.extend(reversed(zeros))
    return [[x + 1 for x in ballot] for ballot in (reversed(range(n)), u, v)]


def construct(scores):
    """Return top-first ballots, or None outside the one-sided family."""
    d = tuple(scores)
    if not landau(d):
        raise ValueError("not a Landau sequence")
    e = tuple(x - i for i, x in enumerate(d))
    if max(e) > 2:
        if min(e) < -2:
            return None
        ballots = construct(dual(d))
        result = [[len(d) + 1 - x for x in reversed(b)] for b in ballots]
    else:
        sinks, rows = intervals(e)
        result = ballots_from_intervals(len(d), sinks, rows)
    # This construction fixes the labels and a first ballot order. Verify
    # these stronger properties in addition to the sorted score multiset.
    if labelled_scores(result) != d or result[0] != list(range(len(d), 0, -1)):
        raise ArithmeticError(f"wrong labelled realization of {d}")
    return result


def self_test(through):
    from search import sequences
    total = counted = 0
    for m in range(1, through + 1):
        checked = 0
        for d in sequences(m):
            e = [x - i for i, x in enumerate(d)]
            levels = {}
            eligible = True
            for z in e:
                if z:
                    levels[abs(z)] = levels.get(abs(z), 0) + (1 if z>0 else -1)
                    if levels[abs(z)] < 0:
                        eligible = False
            eligible = eligible and not any(levels.values())
            stairs = balanced_levels(d)
            if eligible != (stairs is not None):
                raise ArithmeticError(f"magnitude eligibility mismatch: {d}")
            counted += eligible
            ballots = construct(d)
            if (max(e) <= 2 or min(e) >= -2) != (ballots is not None):
                raise ArithmeticError("family coverage mismatch")
            if ballots:
                checked += 1
        total += checked
        print(f"PASS m={m:2d} path family {checked}", flush=True)
    # Unboundedly large demands on one side, both orientations. Supply uses
    # exactly one single and then doubles plus any needed extra single.
    for h in range(3, 32):
        area = h * (h + 1) // 2
        k = (area - 1) // 2
        e = [2] * k + [1] * (area - 2*k) + [0] + list(range(-1, -h-1, -1))
        d = tuple(i + x for i, x in enumerate(e))
        for target in (d, dual(d)):
            verify(target, construct(target))
    print(f"PASS {counted} balanced-level cases")
    print(f"PASS {total} enumerated path cases and 58 growing examples")


def balanced_levels(scores):
    """Match equal positive and negative magnitudes using a staircase board."""
    from collections import defaultdict
    d = tuple(scores)
    if not landau(d):
        raise ValueError("not a score sequence")
    starts = defaultdict(list)
    rows, order = [], []
    finish = 0
    for i, x in enumerate(d):
        amount = x-i
        if amount > 0:
            j = len(rows)
            rows.append((j, j+amount-1, i))
            while rows[finish][1] < j:
                finish += 1
            starts[j+1-finish].append(j)
            order.append(None)
        elif amount < 0:
            if not starts[-amount]:
                return None
            order[starts[-amount].pop()] = i
    if any(starts.values()) or None in order:
        return None
    v = ballots_from_intervals(len(d), order, rows)
    if labelled_scores(v) != d:
        raise ArithmeticError("incorrect staircase assignment")
    return v


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=13)
    parser.add_argument("scores", type=int, nargs="*")
    args = parser.parse_args()
    if args.scores:
        import json
        votes = construct(args.scores)
        if votes is None:
            votes = balanced_levels(args.scores)
        if votes is None:
            parser.error("outside both sufficient families")
        print(json.dumps(dict(scores=args.scores, ballots=votes)))
    else:
        self_test(args.through)
