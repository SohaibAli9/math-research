#!/usr/bin/env python3
"""Independent reverse search for the bounded inputs of the width-four lemma.

This executable imports only the standard library. The producer uses forward
suffix recursion and constructs allowed prefixes by a packet-free remainder.
Here we prepend charges to terminal tails and enumerate multiplicities.
"""
from collections import Counter
import hashlib
from itertools import accumulate, combinations_with_replacement, product
from math import comb


PACKETS = ('0 14 22 36 55 77 112 126 135 167 233 234 244 257 266 347 456 '
           '1111 1116 1133 1157 1166 1237 1666 2467 3333 3334 3344 3357 '
           '3444 4444 4457 4466 5667 6666 11137 13337 44467 46667').split()


def shapes(m):
    return [tuple(accumulate((m,)+v)) for v in product((0, 1), repeat=3)]


def bounds(flags):
    out = {}
    for w in range(1, 16):
        for g in shapes(w):
            w, z, y, x = g
            values = x-1, x+y-1, x+y+z-1
            out[g] = tuple(u*on for u, on in zip(values, flags))
    return out


def reverse_states(flags):
    cap = bounds(flags)
    peak = tuple(max(items) for items in zip(*cap.values()))
    by_w = {w: shapes(w) for w in range(1, 16)}
    maxrem = max(sum(b)+6-comb(g[0], 2) for g, b in cap.items())
    tails = [g for i in range(4) for g in combinations_with_replacement(range(1, 4), i)
             if not g or g[0] == 1 and all(y <= x+1 for x, y in zip(g, g[1:]))]
    result = set()
    for a in range(min(maxrem, peak[0])+1):
        for b in range(min(maxrem-a, peak[1])+1):
            for c in range(min(maxrem-a-b, peak[2])+1):
                final = a, b, c
                for tail in tails:
                    if any(sum(tail[-i-1:]) <= final[i] for i in range(len(tail))):
                        continue
                    # An empty tail must follow height one. Otherwise, a suffix
                    # starting at v can follow either v or v+1.
                    root = tail[-1]+1 if tail else 1
                    seen = [[] for _ in range(17)]
                    seen[root] = [final]
                    for w in range(root, 17):
                        if not seen[w]:
                            continue
                        for z in (w-1, w):
                            for g in by_w.get(z, ()):
                                A, B, C = cap[g]
                                if any(x <= A and y <= B and t <= C for x, y, t in seen[w]):
                                    result.add((g, tail, final))
                        for group_size in range(1, 4):
                            if not flags[group_size-1]:
                                continue
                            # Select the new group from smallest to largest.
                            # Only increasing the leading height matters. An
                            # equal leading height is dominated by doing nothing.
                            for start in (w-1, w):
                                if start < 1:
                                    continue
                                for steps in product((0, 1), repeat=group_size-1):
                                    front = tuple(accumulate((start,)+steps))
                                    new = front[-1]+1
                                    if not w < new <= 16:
                                        continue
                                    for budget in seen[w]:
                                        if any(sum(front[-j-1:]) <= budget[j]
                                               for j in range(group_size-1)):
                                            continue
                                        updated = list(budget)
                                        updated[group_size-1] += sum(front)
                                        if updated[group_size-1] > peak[group_size-1]:
                                            continue
                                        u, v, t = updated
                                        if any(a0 <= u and b0 <= v and c0 <= t
                                               for a0, b0, c0 in seen[new]):
                                            continue
                                        seen[new] = [(a0, b0, c0) for a0, b0, c0 in seen[new]
                                                     if a0 < u or b0 < v or c0 < t]
                                        seen[new].append((u, v, t))
    return result


def direct_prefixes():
    packets = [Counter(map(int, x)) for x in PACKETS]
    possible = {}
    for m in (2, 3):
        lengths = [sum(g) for g in shapes(m)]
        limit = 8 if m == 2 else 14
        # The single-type packets bound each packet-free multiplicity.
        caps = [min(sum(p.values()) for p in packets if len(p) == 1 and j in p)
                for j in range(8)]
        free = [x for x in product(*(range(v) for v in caps))
                if not any(all(x[j] >= c for j, c in q.items()) for q in packets)]
        if len(free) != 89 or max(map(sum, free)) != 4:
            raise ArithmeticError("packet-free multiplicity audit")
        # A nonfree irreducible configuration leaves weight < deficit on
        # deleting one packet. By congruence this is below the lightest group.
        # Consequently that packet is the entire configuration.
        for size in range(6):
            for group in combinations_with_replacement(range(8), size):
                counts = Counter(group)
                w = sum(lengths[i] for i in group)
                removed = [sum(lengths[i]*c for i, c in q.items()) for q in packets
                           if all(counts[i] >= c for i, c in q.items())]
                for d in range(-80, limit+1):
                    if d > w or (w-d) % 4 or (removed and w-min(removed) >= d):
                        continue
                    possible.setdefault((m, d), []).append(group)
    return possible


def checksum(states):
    digest = hashlib.sha256()
    for group, tail, budget in sorted(states):
        digest.update(bytes(group+(len(tail),)+tail+budget))
    return digest.hexdigest()


def summary():
    p = direct_prefixes()
    for f in product((0, 1), repeat=3):
        states = reverse_states(f)
        count = 0
        for g, t, b in states:
            L = sum(b)+sum(i*x for i, x in enumerate(f, 1))
            x = g[-1]
            extra = [0]
            if x == 1:
                extra = [4*q+z for q in range(3) for z in [0]+[sum(y) for y in shapes(1)[1:]]]
            for z in extra:
                d = L-sum(g)-sum(t)-z
                if d < -80:
                    raise ArithmeticError("deficit range")
                count += len(p[max(2, min(x, 3)), d])
        print(''.join(map(str, f)), len(states), count, checksum(states), flush=True)


if __name__ == '__main__':
    summary()
