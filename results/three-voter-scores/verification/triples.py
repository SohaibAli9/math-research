#!/usr/bin/env python3
"""Finite certificate for intervals of lengths 1, 2 and 3.

All cases are existence claims. A separately implemented checker validates
every diagram. Search completeness is irrelevant. See PROOF.md for why the
finite lists cover unbounded instances.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product

from minimum import diagram

Z, L, H, S = (1, 1, 1), (1, 1, 2), (1, 2, 2), (1, 2, 3)
CHUNKS = Z, L, H, S
TAILS = (), (1,), (1, 1), (1, 2)
PACKETS = (Z,), (S, S), (L, H), (L, L, L), (H, H, H)


def weight(groups):
    return sum(map(sum, groups))


def check(q, counts, layout, chunks=None):
    """Check a concrete column order and rows (left, length).

    If given chunk data, verify that adding any number of copies of any
    designated length-three row would preserve endpoint monotonicity.
    """
    heights, rows = layout
    if sorted(heights) != sorted(q):
        raise ArithmeticError("different columns")
    cols = list(range(len(q)))
    if any(w not in (1, 2, 3) or i < 0 or i+w > len(q) for i, w in rows):
        raise ArithmeticError("row bounds")
    if [sum(i <= j < i+w for i, w in rows) for j in cols] != list(heights):
        raise ArithmeticError("column totals")
    if Counter(w for i, w in rows) != Counter({1: counts[0], 2: counts[1], 3: counts[2]}):
        raise ArithmeticError("row totals")
    probe = list(rows)
    if chunks is not None:
        pos, found = 0, []
        for g in chunks:
            part = tuple(sorted(heights[pos:pos+len(g)]))
            if part != g:
                raise ArithmeticError("chunk contents")
            found.append(part)
            if len(g) == 3:
                probe.append((pos, 3))
            pos += len(g)
        if pos != len(q):
            raise ArithmeticError("chunk bounds")
    right = [i+w for i, w in sorted(probe)]
    if right != sorted(right):
        raise ArithmeticError("nonmonotone endpoints")


@lru_cache(maxsize=20000)
def transitions(chunk, a, b, max1, max2):
    # At the current column a and b count earlier rows with one and two
    # entries still due. New rows must end no earlier than old ones.
    out = {}

    def visit(order, i, x, y, r, s, rows):
        if i == len(order):
            out[(x, y, r, s)] = (order, rows)
            return
        need = order[i]-x-y
        if need < 0:
            return
        no_single = y or (len(order) == 3 and i == 1)
        for p in range(1+min(max1-r, 0 if no_single else need)):
            for q in range(1+min(max2-s, need-p)):
                t = need-p-q
                starts = ((i, 1),)*p + ((i, 2),)*q + ((i, 3),)*t
                visit(order, i+1, y+q, t, r+p, s+q, rows+starts)

    for order in sorted(set(permutations(chunk))):
        visit(order, 0, a, b, 0, 0, ())
    return tuple(out.items())


@lru_cache(maxsize=50000)
def fill(groups, r, s, a=0, b=0):
    if not groups:
        return () if r == s == a == b == 0 else None
    if weight(groups) < r+2*s+a+2*b:
        return None
    for i, group in enumerate(groups):
        if i and groups[i-1] == group:
            continue
        for (x, y, p, q), data in transitions(group, a, b, r, s):
            rest = fill(groups[:i]+groups[i+1:], r-p, s-q, x, y)
            if rest is not None:
                return ((group, data),) + rest
    return None


def exposed(groups, r, s):
    """Use a singleton on the first column whenever the template needs one."""
    if not r:
        return fill(groups, r, s)
    for i, g in enumerate(groups):
        for (x, y, p, q), data in transitions(g, 0, 0, r, s):
            if (0, 1) not in data[1]:
                continue
            rest = fill(groups[:i]+groups[i+1:], r-p, s-q, x, y)
            if rest is not None:
                return ((g, data),) + rest
    return None


def template(groups, r, s):
    blocks = exposed(groups, r, s)
    if blocks is None or sorted(groups) != sorted(g for g, _ in blocks):
        raise ArithmeticError(f"unverified template {groups}, {r}, {s}")
    heights, rows = [], []
    for _, (part, partial) in blocks:
        rows.extend((len(heights)+i, length) for i, length in partial)
        heights.extend(part)
    t = (weight(groups)-r-2*s)//3
    check(sum(groups, ()), (r, s, t), (heights, rows), [g for g, _ in blocks])
    if r and (0, 1) not in rows:
        raise ArithmeticError("missing exposed singleton")
    return blocks


def suffixes(prefix, last, a, b):
    """All continuations of a retained last triple without a further triple.

    Remaining demands are positive, weakly decreasing, and change by 0 or 1.
    A nonempty tail has at most two entries and must end at one.
    """
    if last == 1:
        yield prefix, a, b, ()
    for x in range(max(1, last-1), last+1):
        if x <= a:
            yield from suffixes(prefix+(x,), x, a-x, b)
            continue
        if x == 1:
            yield prefix+(x,), a, b, (x,)
        for y in range(max(1, x-1), x+1):
            if x+y <= b:
                yield from suffixes(prefix+(x, y), y, a, b-x-y)
            elif y == 1:
                yield prefix+(x, y), a, b, (x, y)


def terminal_tests():
    cases, exceptional = 0, 0
    observed = set()
    for z, d, e in product(range(1, 9), range(2), range(2)):
        y = z+d
        x = y+e
        for a, b in product(range(x), range(x+y)):
            for seq, u, v, tail in suffixes((x, y, z), z, a, b):
                cases += 1
                r, s = u+(v % 2), v//2+1
                observed.add((r, s))
                if not (0 <= r <= 3 and 1 <= s <= 6-r):
                    raise ArithmeticError("terminal bounds")
                excess = r+2*s - (x+y-2*z+3+sum(tail))
                if excess > 5:
                    raise ArithmeticError("unexpected short-row excess")
                if excess != 3:
                    continue
                total3, rem = divmod(sum(seq)-a-b-2, 3)
                if rem or total3 < 1:
                    continue
                # Undo the removals from the sole retained triple onwards.
                one, two = a+b%2, b//2+1
                p = (3,)*total3 + (2,)*two + (1,)*one
                found = diagram((p, tuple(-q for q in seq)))
                if found is None:
                    raise ArithmeticError(f"unverified exceptional case {p}, {seq}")
                perm, intervals = found
                order = [seq[j-len(p)] for j in perm]
                rows = [(l, end-l+1) for l, end, _ in intervals]
                check(seq, (one, two, total3), (order, rows))
                if one and not any(l in (0, len(seq)-1) and w == 1 for l, w in rows):
                    raise ArithmeticError("exposed singleton missing in exception")
                exceptional += 1
    print(f"PASS {cases} terminal states, {len(observed)} short-row pairs, "
          f"{exceptional} exceptional diagrams")
    return cases, exceptional


def template_tests():
    for packet in PACKETS:
        template(packet, 0, 0)
    cases = 0
    for count in range(9):  # 9 full chunks would weigh at least 27
        for groups in combinations_with_replacement(CHUNKS, count):
            for tail in TAILS:
                entire = groups + ((tail,) if tail else ())
                w = weight(entire)
                if w > 26:
                    continue
                for r in range(4):
                    for s in range(1, 7-r):
                        if w >= r+2*s and (w-r-2*s) % 3 == 0:
                            template(entire, r, s)
                            cases += 1
    print(f"PASS {len(PACKETS)} removable packets and {cases} terminal templates")
    return cases


def layout(r, s, t, demands):
    """Build the diagram for a single phase, returning heights and row intervals."""
    q = tuple(sorted(demands, reverse=True))
    if (min(r, s, t) < 1 or not q or q[-1] != 1
            or any(x-y > 1 for x, y in zip(q, q[1:]))
            or sum(q) != r+2*s+3*t):
        raise ValueError("need a gapless demand list and positive row multiplicities")
    a, b = r-1, 2*s-1
    singles, pairs, groups = [], [], []
    i = 0
    while i < len(q):
        if q[i] <= a:
            singles.append(q[i])
            a -= q[i]
            i += 1
        elif i+1 < len(q) and q[i]+q[i+1] <= b:
            pairs.append(q[i:i+2])
            b -= q[i]+q[i+1]
            i += 2
        else:
            if not groups:
                anchor = i, a, b, len(singles), len(pairs)
            if i+2 < len(q):
                x, y, z = q[i:i+3]
                groups.append(((1, y-z+1, x-z+1), z-1))
            else:
                groups.append((q[i:][::-1], 0))
            i += 3
    heights, rows = [], []
    one, two = a+b%2, b//2+1
    norm = sum(sum(g) for g, _ in groups)
    if norm < one+2*two:
        start, a, b, ns, np = anchor
        singles, pairs = singles[:ns], pairs[:np]
        p = (3,)*t + (2,)*(b//2+1) + (1,)*(a+b%2)
        perm, intervals = diagram((p, tuple(-x for x in q[start:])))
        heights.extend(q[start+j-len(p)] for j in perm)
        rows.extend((l, u-l+1) for l, u, _ in intervals)
        if (0, 1) not in rows and (len(heights)-1, 1) in rows:
            rows = [(len(heights)-l-w, w) for l, w in rows]
            heights.reverse()
    else:
        supply = {}
        for g, offset in groups:
            supply.setdefault(g, []).append(offset)

        def append_packet(packet, r0, s0):
            for g, (part, partial) in template(packet, r0, s0):
                offset = supply[g].pop()
                rows.extend([(len(heights), 3)]*offset)
                rows.extend((len(heights)+j, d) for j, d in partial)
                heights.extend(j+offset for j in part)

        packets = []
        available = Counter(g for g, _ in groups)
        while norm >= 27:
            packet = next(u for u in PACKETS if Counter(u) <= available)
            available.subtract(packet)
            packets.append(packet)
            norm -= weight(packet)
        rest = tuple(sorted(available.elements()))
        append_packet(rest, one, two)
        for packet in packets:
            append_packet(packet, 0, 0)

    odd = []
    for x, y in pairs:
        if x == y:
            rows.extend([(len(heights), 2)]*x)
            heights.extend((x, x))
        else:
            odd.append((x, y))
    for j in range(0, len(odd), 2):
        x, y = odd[j]
        rows.extend([(len(heights), 2)]*y)
        heights.extend((y, x))
        if j+1 < len(odd):
            v, w = odd[j+1]
            rows.append((len(heights)-1, 2))
            rows.extend([(len(heights), 2)]*w)
            heights.extend((v, w))
        else:
            rows.append((len(heights)-1, 1))
    for x in singles:
        rows.extend([(len(heights), 1)]*x)
        heights.append(x)
    rows.sort()
    check(q, (r, s, t), (heights, rows))
    if not any(w == 1 and j in (0, len(q)-1) for j, w in rows):
        raise ArithmeticError("missing end singleton")
    return heights, rows


def assigned_layout(e):
    """Supply positive labels before the first negative, return sink order, rows."""
    by_value = {}
    for i, x in enumerate(e):
        by_value.setdefault(x, []).append(i)
    heights, data = layout(*(len(by_value[i]) for i in (1, 2, 3)),
                           [-x for x in e if x < 0])
    rows = [(j, j+size-1, by_value[size].pop()) for j, size in data]
    order = [by_value[-y].pop() for y in heights]
    return order, rows


def construct(scores):
    """Use the single-phase theorem or the path construction, plus duality."""
    from paths import ballots_from_intervals, construct as paths, dual
    from verify import labelled_scores, landau
    d = tuple(scores)
    if not landau(d):
        raise ValueError("invalid input")
    e = tuple(x-i for i, x in enumerate(d))
    if max(e) <= 2 or min(e) >= -2:
        return paths(d)
    if max(i for i, x in enumerate(e) if x > 0) > min(i for i, x in enumerate(e) if x < 0):
        return None
    if max(e) == 3:
        order, rows = assigned_layout(e)
        ballots = ballots_from_intervals(len(d), order, rows)
    elif min(e) == -3:
        v = construct(dual(d))
        ballots = [[len(d)+1-x for x in reversed(row)] for row in v]
    else:
        return None
    if labelled_scores(ballots) != d:
        raise ArithmeticError("wrong labelled realization")
    return ballots


def controls():
    from random import Random
    from paths import dual
    from verify import verify
    rng = Random(261215764)
    n = 0
    for _ in range(150):
        peak = rng.randrange(3, 25)
        q = sorted(list(range(1, peak+1)) + [rng.randint(1, peak) for _ in range(8)])
        area = sum(q)
        for t in (1, (area-3)//3, rng.randint(1, (area-3)//3)):
            s = rng.randint(1, (area-3*t-1)//2)
            r = area-2*s-3*t
            e = [3]*t+[2]*s+[1]*r+[0]+[-x for x in q]
            d = tuple(i+x for i, x in enumerate(e))
            for z in (d, dual(d)):
                verify(z, construct(z))
                n += 1
    print(f"PASS {n} ballot checks on growing one-phase examples")


if __name__ == '__main__':
    terminal_tests()
    template_tests()
    controls()
