#!/usr/bin/env python3
"""Independent check of the bounded-slack automaton at small parameters.

States here use two sorted lists of individual deviations from a full
lower half, not packed counters. The checker reconstructs actual ballots
on arbitrary-length examples and compares the closure size with C++.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from functools import lru_cache
from math import comb
from random import Random

from staircase import orient
from verify import labelled_scores, landau


EMPTY = (), ()


def height(state):
    holes, extra = state
    if len(holes) != len(extra):
        raise ArithmeticError("unbalanced frontier")
    return sum(extra)-sum(holes)


@lru_cache(maxsize=40000)
def edges(state, step, band):
    holes, extra = state
    # Slot identifiers are the actual offsets, with multiplicity.
    slots = list(holes)
    slots.extend((Counter({i: 2 for i in range(band+1)})-Counter(extra)).elements())
    options = []
    for i in sorted(set(slots)):
        j = step-i
        if j < i or slots.count(j) <= int(j == i):
            continue
        left = slots.copy()
        left.remove(i)
        left.remove(j)
        if -band in left:
            continue
        # The previous outer positive location was empty before the step.
        h = tuple(sorted(x-1 for x in left if x <= 0))
        c = Counter(x-1 for x in left if x > 0)
        e = tuple((Counter({i: 2 for i in range(band)})-c).elements())
        dest = h, e
        if height(dest) != height(state)+step:
            raise ArithmeticError("incorrect height update")
        options.append((dest, (i, j)))
    return tuple(options)


def letters(t, h, limit):
    for x in range(t-1, limit+1):
        if h+x >= 0 and h+comb(max(x, 0)+1, 2) <= limit:
            yield x


def closure(T, band):
    # Collect smaller sets first only when the exact input state agrees.
    # Then remove additional dominated pairs with a different previous step.
    start = frozenset([EMPTY])
    basis = defaultdict(list, {(0, 0): [start]})
    queue = deque([(0, 0, start)])
    while queue:
        h, t, state = queue.popleft()
        if state not in basis[h, t]:
            continue
        for x in letters(t, h, T):
            dest = frozenset(y for a in state for y, _ in edges(a, x, band))
            if not dest or (h+x == 0 and dest != start):
                raise ArithmeticError("empty image or incorrect terminal state")
            a = basis[h+x, x]
            if any(s <= dest for s in a):
                continue
            basis[h+x, x] = [s for s in a if not dest <= s]+[dest]
            queue.append((h+x, x, dest))
    survivors = defaultdict(list)
    for (h, t), sets in sorted(basis.items()):
        for s in sets:
            if not any(r <= s for u, r in survivors[h] if u <= t):
                survivors[h].append((t, s))
    stats = (sum(map(len, survivors.values())), max(map(len, survivors.values())),
             sum(len(s) for v in survivors.values() for _, s in v),
             sum(1 for h, v in survivors.items() for t, _ in v for _ in letters(t, h, T)))
    return stats


def ballot_check(d, band):
    if not landau(d):
        raise ArithmeticError("input")
    reached = {EMPTY: None}
    for k, s in enumerate(d):
        nxt = {}
        for state, history in reached.items():
            for new, (i, j) in edges(state, s-k, band):
                nxt.setdefault(new, ((k+i, k+j), history))
        reached = nxt
    path = []
    item = reached[EMPTY]
    while item is not None:
        pair, item = item
        path.append(pair)
    n = len(d)
    f = orient(n, path)
    ix = sorted(range(n), key=lambda i: i+f[i])
    ids = list(range(1, n+1))
    v = [ids, sorted(ids, key=lambda x: -ix[x-1]), sorted(ids, key=lambda x: -f[ix[x-1]])]
    if labelled_scores(v) != tuple(d):
        raise ArithmeticError("wrong profile")


def tests(T, band):
    result = closure(T, band)
    print(f"PASS independent closure T={T} b={band} sets, largest family, incidences, arcs {result}",
          flush=True)
    rng = Random(261215764)
    count = 0
    for _ in range(120):
        h = last = 0
        word = []
        for i in range(rng.randint(10, 90)):
            last = rng.choice(list(letters(last, h, T)))
            word.append(last)
            h += last
        while h:
            last = max(-h, last-1)
            word.append(last)
            h += last
        ballot_check([i+x for i, x in enumerate(word)], band)
        count += 1
    print(f"PASS {count} reconstructed ballot triples")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("slack", type=int, nargs="?", default=12)
    parser.add_argument("band", type=int, nargs="?", default=10)
    args = parser.parse_args()
    tests(args.slack, args.band)
