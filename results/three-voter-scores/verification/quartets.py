#!/usr/bin/env python3
"""Certify the finite reductions for intervals up to length four.

The terminal-state generator covers all sizes. Positive witnesses are always
checked in C++. --decode-every 1 also reconstructs every witness in Python.
No failed heuristic search can establish an affirmative case.
"""
import argparse
from hashlib import sha256
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations_with_replacement, product
from math import comb

from quartet_layout import require, witness


Z, L, R, J = (1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 2, 3)
TAILS = ((), (1,), (1, 1), (1, 2), Z, L, R, J)
PAIRS = (((1, 1),), ((1, 2), (1, 2)))
TRIPLES = ((Z,), (J, J), (L, R), (L, L, L), (R, R, R))
QUARTETS = """0 14 22 36 55 77 112 126 135 167 233 234 244 257 266 347 456
1111 1116 1133 1157 1166 1237 1666 2467 3333 3334 3344 3357 3444 4444 4457
4466 5667 6666 11137 13337 44467 46667""".split()


def weight(groups):
    return sum(map(sum, groups))


def ungrouped(heights):
    return tuple((v,) for v in heights)


def shapes(minimum):
    return tuple(tuple(accumulate((minimum,)+gaps)) for gaps in product((0, 1), repeat=3))


def contains(groups, packet):
    return all(groups.count(g) >= packet.count(g) for g in set(packet))


@lru_cache(maxsize=2)
def packets(minimum):
    forms = shapes(minimum)
    return tuple(tuple(forms[int(x)] for x in word) for word in QUARTETS)


@lru_cache(maxsize=2)
def remainders(minimum):
    """Every packet-free multiset has at most four groups, verified at size five."""
    out = []
    for size in range(6):
        for g in combinations_with_replacement(shapes(minimum), size):
            if any(contains(g, p) for p in packets(minimum)):
                continue
            require(size < 5, "a five-group remainder escaped")
            out.append(g)
    require(len(out) == 89, "wrong number of remainders")
    return tuple(out)


@lru_cache(maxsize=240)
def prefixes(minimum, deficit):
    """Possible earlier normalized groups after all affordable packet removals."""
    out = set()
    for g in remainders(minimum):
        if (weight(g)-deficit) % 4:
            continue
        if weight(g) >= deficit:
            out.add(g)
            continue
        for p in packets(minimum):
            v = tuple(sorted(g+p))
            if weight(v) < deficit:
                continue
            if not any(weight(v)-weight(q) >= deficit and contains(v, q)
                       for q in packets(minimum)):
                out.add(v)
    return tuple(sorted(out))


@lru_cache(maxsize=150000)
def suffix(w, a, b, c):
    """All possible final budgets and tails after a last full group ending in w."""
    out = set()
    if w == 1:
        out.add((a, b, c, ()))
    for x in range(max(1, w-1), w+1):
        if x <= a:
            out.update(suffix(x, a-x, b, c))
            continue
        if x == 1:
            out.add((a, b, c, (1,)))
        for y in range(max(1, x-1), x+1):
            if x+y <= b:
                out.update(suffix(y, a, b-x-y, c))
                continue
            if y == 1:
                out.add((a, b, c, (1, x)))
            for z in range(max(1, y-1), y+1):
                if x+y+z <= c:
                    out.update(suffix(z, a, b, c-x-y-z))
                elif z == 1:
                    out.add((a, b, c, (1, y, x)))
    return frozenset(out)


def states(flags):
    out = set()
    for w in range(1, 16):
        for g in shapes(w):
            w, z, y, x = g
            bounds = (x, x+y, x+y+z)
            for A, B, C in product(*(range(d if f else 1) for d, f in zip(bounds, flags))):
                if A+B+C+6 < comb(w, 2):
                    continue
                for a, b, c, tail in suffix(w, A, B, C):
                    out.add((g, tail, (a, b, c)))
    suffix.cache_clear()
    return sorted(out)


def short_weight(budget, flags):
    return sum(budget)+sum(i*v for i, v in enumerate(flags, 1))


@lru_cache(maxsize=12000)
def fragments(budget, flags):
    """All possible leftovers from pairs and triples and the actual rows they require."""
    a, b, c = budget
    i, j, k = flags
    duo = ((1, 2),) if b % 2 else ()
    out = []
    for u, v in product(((), (L,), (R,), (L, L), (R, R)), ((), (J,))):
        tri = u+v
        if (tri and not k) or (weight(tri)+c) % 3:
            continue
        counts = a+i, j+(b+weight(duo))//2, k+(c+weight(tri))//3
        out.append((duo+tri, counts))
    require(out, "missing short-fragment cases")
    return tuple(out)


def candidates(group, tail, budget, flags):
    """Retain the last full group and a possible low exceptional part as raw heights."""
    x = group[-1]
    add = [()]
    if x == 1:
        add = [(1,)*(q*4)+extra for q in range(3) for extra in ((),)+shapes(1)[1:]]
    for extra in add:
        h = group+tail+extra
        deficit = short_weight(budget, flags)-sum(h)
        require(deficit <= (5 if x == 1 else 8 if x == 2 else 14), "deficit bound")
        for p in prefixes(max(2, min(3, x)), deficit):
            yield h, p


def check_packets():
    total = 0
    for size, family in ((2, PAIRS), (3, TRIPLES), (4, packets(2)), (4, packets(3))):
        for groups in family:
            counts = [0]*4
            counts[size-1], rem = divmod(weight(groups), size)
            require(not rem and witness(groups, counts, plain=True, limit=250000, trace=True),
                    f"unverified removable packet {groups}")
            total += 1
    print(f"PASS {total} removable packets, {len(remainders(2))} and "
          f"{len(remainders(3))} packet-free multisets", flush=True)


class Checker:
    def __init__(self, flags, plain, decode_every):
        self.flags = flags
        self.plain = plain
        self.decode_every = decode_every
        self.exposures = ((0,) if plain else tuple(
            i for i in (1, 2) if flags[i-1]) or (0,))
        self.stats = Counter()

    def test(self, h, p, budget, exposure, limit):
        rows4, rem = divmod(weight(p)+sum(h)-short_weight(budget, self.flags), 4)
        require(rows4 >= 0 and not rem, "bad length-four budget")
        core = ungrouped(h)+p
        for other, counts in fragments(budget, self.flags):
            self.stats['calls'] += 1
            trace = self.decode_every > 0 and self.stats['calls'] % self.decode_every == 0
            result = witness(core+other, counts+(rows4,), exposure, self.plain, limit, trace)
            if result is None:
                return False
            if trace:
                self.stats['decoded'] += 1
        return True

    def can_undo(self, group, tail, h, p, budget, exposure):
        """Prove that some removed group can be returned to the template."""
        w, z, y, x = group
        available = tuple(d-1-r if flag else 0
                          for d, r, flag in zip((x, x+y, x+y+z), budget, self.flags))
        need = set(range(1, w))-set(tail)
        failing = []
        for width in range(1, 4):
            for block in combinations_with_replacement(range(1, w+1), width):
                if (not need.intersection(block) or sum(block) > available[width-1]
                        or any(j > i+1 for i, j in zip(block, block[1:]))):
                    continue
                new = list(budget)
                new[width-1] += sum(block)
                if self.test(h+block, p, tuple(new), exposure, 20000):
                    continue
                if not self.test(h+block, p, tuple(new), exposure, 200000):
                    failing.append(block)

        def covered_by_failures(missing, unspent):
            if not missing:
                return True
            top = max(missing)
            for block in failing:
                j = len(block)-1
                if top not in block or sum(block) > unspent[j]:
                    continue
                new = list(unspent)
                new[j] -= sum(block)
                if covered_by_failures(missing.difference(block), new):
                    return True
            return False

        return not covered_by_failures(need, available)

    def run(self):
        for tail in TAILS[1:]:
            for budget in product(*(range(7 if f else 1) for f in self.flags)):
                diff = sum(tail)-short_weight(budget, self.flags)
                if diff < 0 or diff % 4:
                    continue
                for e in self.exposures:
                    require(self.test(tail, (), budget, e, 200000), "no-full-group case")
                    self.stats['tails'] += 1
        terminal = states(self.flags)
        for group, tail, budget in terminal:
            for h, p in candidates(group, tail, budget, self.flags):
                for e in self.exposures:
                    self.stats['requests'] += 1
                    if self.test(h, p, budget, e, 4000) or self.test(h, p, budget, e, 100000):
                        continue
                    require(self.can_undo(group, tail, h, p, budget, e),
                            f"unresolved request {group} {tail} {budget} {p} {e}")
                    self.stats['undo'] += 1
        tag = 'plain' if self.plain else ''.join(map(str, self.flags))
        print(f"PASS {tag} states={len(terminal)} {dict(self.stats)}", flush=True)


def domain():
    # Input check only, no calls to the native layout search.
    for flags in product((0, 1), repeat=3):
        data = states(flags)
        count = 0
        digest = sha256()
        for g, t, budget in data:
            digest.update(bytes(g+(len(t),)+t+budget))
            count += sum(1 for _ in candidates(g, t, budget, flags))
        print(''.join(map(str, flags)), len(data), count, digest.hexdigest(), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--domain', action='store_true', help='print just the covered input sets')
    parser.add_argument('--case', choices=['all', 'plain']+[
        ''.join(map(str, x)) for x in product((0, 1), repeat=3)], default='all')
    parser.add_argument('--decode-every', type=int, default=500,
                        help='also validate every Nth solver answer in Python, 1 for every answer')
    args = parser.parse_args()
    if args.domain:
        domain()
        raise SystemExit
    check_packets()
    if args.case in ('plain', 'all'):
        Checker((1, 1, 1), True, args.decode_every).run()
    for flags in product((0, 1), repeat=3):
        if args.case in ('all', ''.join(map(str, flags))):
            Checker(flags, False, args.decode_every).run()
