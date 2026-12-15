#!/usr/bin/env python3
"""Finite proof for connected cyclic lifts of K4. See CYCLIC.md."""

from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import ceil, floor, gcd, isqrt, prod
from pathlib import Path

from verify import check, graph, valid

BOUND = 361
GRID = 4096
TRI = ((1, 2), (2, 3), (3, 1))
PATH = ((0, 1), (1, 2), (2, 3))

# Each row gives the minimum integral offsets in a closed box of side one
# measured in cells. The four consecutive words have one letter per cell.
BOXES = [
    ((3, 0, 0), "012012100221100221221100"),
    ((4, 4, 3), "02312013100332211100332221100332"),
    ((7, 7, 7), "00013222210230112000003311111112033300312222222033333311"),
]

# Auxiliary intervals use either the triangular or the path gauge.
# The displayed test point is measured in tenths of a cell.
AUX = [
    (TRI, (-8, -1, 2), 24, "02312013110033221003322121100332"),
    (TRI, (-8, -1, 4), 23, "00330033110222011111222223111322"),
    (TRI, (-7, 2, 6), 19, "01321023122003312003311222003311"),
    (TRI, (-6, -2, 3), 19, "03102132112233001223300122330011"),
    (TRI, (-6, -1, 4), 31, "02312013100332212110033211003322"),
    (PATH, (-4, 1, -2), 11, "03102132001122332233001111223300"),
    (TRI, (-3, 2, 2), 17, "03102132112233002233001112233001"),
    (PATH, (-2, 0, 1), 11, "0312312012032031"),
    (TRI, (-2, 0, 1), 11, "03322110100332211003322131201302"),
]


def shifts(gauge, offsets):
    mat = [[0] * 4 for _ in range(4)]
    for (i, j), a in zip(gauge, offsets, strict=True):
        mat[i][j], mat[j][i] = a, -a
    return mat


def faces(mat):
    return tuple(
        mat[i][j] + mat[j][k] + mat[k][i]
        for i, j, k in ((0, 1, 2), (0, 2, 3), (0, 3, 1), (1, 3, 2))
    )


def canonical(v):
    u = tuple(sorted(v))
    return min(u, tuple(-t for t in reversed(u)))


def cells(word):
    check(len(word) % 4 == 0 and set(word) <= set("0123"), "word")
    m = len(word) // 4
    return [word[i * m : (i + 1) * m] for i in range(4)]


def star(a, neighbours):
    used = set(neighbours)
    check(a not in used and len(used) == 2, ("invalid star", a, neighbours))


def templates():
    count = 0
    for (lo, word), m in zip(BOXES, (6, 8, 14), strict=True):
        w = cells(word)
        check(len(w[0]) == m, "box length")
        for offsets in product(*[(a, a + 1) for a in lo]):
            mat = shifts(TRI, offsets)
            check(faces(mat)[:3] == offsets, "triangular gauge")
            for v, j in product(range(4), range(m)):
                star(w[v][j], [w[u][(j + mat[v][u]) % m] for u in range(4) if u != v])
                count += 1
    print(f"PASS three boxes, {count} local stars at the corners")


def test_phase(w, mat, t):
    m = len(w[0])
    for v in range(4):
        row = [a * m * t for a in mat[v]]
        # Each cell offset is constant from this breakpoint up to the next.
        for b in {(-x) % 1 for x in row}:
            for j in range(m):
                star(
                    w[v][j],
                    [w[u][(j + floor(b + row[u])) % m] for u in range(4) if u != v],
                )


def auxiliary():
    result = {}
    for gauge, offsets, sample, word in AUX:
        w = cells(word)
        m = len(w[0])
        mat = shifts(gauge, offsets)
        roots = {F(0), F(1)}
        for row in mat:
            for x, y in combinations(row, 2):
                d = m * abs(x - y)
                roots.update(F(i, d) for i in range(1, d))
        mid = F(sample, 10 * m)
        check(mid not in roots, "interior point")
        lo = max(t for t in roots if t < mid)
        hi = min(t for t in roots if t > mid)
        for t in (lo, mid, hi):
            test_phase(w, mat, t)
        v = canonical(faces(mat))
        check(gcd(*v) == 1 and v not in result and hi - lo > F(1, BOUND), "interval")
        result[v] = lo, hi
    print(
        f"PASS {len(result)} auxiliary intervals, minimum length {min(b - a for a, b in result.values())}"
    )
    return result


# Twice the cosine of a twelfth root angle, as x + y sqrt(3).
COS = [
    (2, 0),
    (0, 1),
    (1, 0),
    (0, 0),
    (-1, 0),
    (0, -1),
    (-2, 0),
    (0, -1),
    (-1, 0),
    (0, 0),
    (1, 0),
    (0, 1),
]
WEIGHTS = (14, 27, 38, 45, 49, 49, 45, 38, 27, 14)
DEG = len(WEIGHTS)
R = [sum(x * y for x, y in zip(WEIGHTS[k:], WEIGHTS)) for k in range(DEG)] + [0, 0]
DIFF = [R[k + 1] + R[abs(k - 1)] - 2 * R[k] for k in range(DEG + 1)]


def positive(x, y):
    if x >= 0:
        return (y >= 0 and x + y > 0) or (y < 0 and x * x > 3 * y * y)
    return y > 0 and 3 * y * y > x * x


def coefficient(v):
    w = tuple(map(abs, v))
    return 267 * prod(R[i] for i in w) + 1000 * sum(
        DIFF[j] * prod(R[i] for i in w[:k] + w[k + 1 :]) for k, j in enumerate(w)
    )


def shifted(v):
    z = coefficient(v)
    a, b, c = v
    x, y = COS[(a + b + 7 * c) % 12]
    return z * x, z * y


def triple(row):
    x, y, z, t = row
    return x - t, y - t, z - t


def normal(row):
    # Translation, sign and permutation have no effect on a face relation.
    a, b, c, d = sorted(row)
    return min((0, b - a, c - a, d - a), (0, d - c, d - b, d - a))


def positive_on_plane(v):
    x, y = coefficient((0, 0, 0)), 0
    for k in range(1, DEG // max(map(abs, v)) + 1):
        a, b = shifted(tuple(k * i for i in v))
        x += a
        y += b
    return positive(x, y)


def directions():
    check(1733**2 > 3 * 1000**2, "threshold")
    for r in (2, 3):
        check(coefficient((0,) * r) > 0, "positive mean")
    freqs = []
    normals = set()
    for v in product(range(-DEG, DEG + 1), repeat=3):
        if v <= (0, 0, 0):
            continue
        x, y = shifted(v)
        if positive(-x, -y):
            freqs.append(v)
            normals.add(normal((*[a // gcd(*v) for a in v], 0)))
    check((len(freqs), len(normals)) == (1876, 329), "frequency coverage")
    lines = set()
    skipped = set()
    for h in normals:
        choices = []
        for u in set(permutations(h)):
            z = triple(u)
            check(gcd(*z) == 1, "primitive plane")
            if positive_on_plane(z):
                choices.append((sum(map(abs, z)), u))
        if not choices:
            skipped.add(h)
            continue
        _, u = min(choices)
        a, b, c = triple(u)
        for i, j, k in freqs:
            x, y, z = b * k - c * j, c * i - a * k, a * j - b * i
            d = gcd(x, y, z)
            if not d:
                continue
            check(d <= BOUND, "cross product divisor")
            x, y, z = x // d, y // d, z // d
            lines.add(canonical((x, y, z, -x - y - z)))
    check(skipped == {(0, 0, 1, 1), (0, 0, 0, 1)}, "exceptional planes")
    for x, y in product(range(-DEG, DEG + 1), repeat=2):
        if gcd(x, y) == 1:
            lines.add(canonical((x, y, 0, -x - y)))
            lines.add(canonical((x, -x, y, -y)))
    check(
        len(lines) == 130079 and max(max(map(abs, t)) for t in lines) == BOUND,
        "line coverage",
    )
    print(
        f"PASS {len(freqs)} negative frequencies, {len(normals)} planes, {len(lines)} directions"
    )
    return lines


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def grid_masks(q, x, margin):
    # For step x and grid point j/q, insist that its ENTIRE closed
    # interval of radius margin/q has image in the respective cell range.
    low = high = left = right = centre = 0
    z = abs(x) * margin
    for j in range(q):
        t = j * x % q
        a, b = t - z, t + z
        bit = 1 << j
        if a >= 0 and 6 * b <= q:
            low |= bit
        if 2 * a >= q and 3 * b <= 2 * q:
            high |= bit
        if 8 * a >= 3 * q and 2 * b <= q:
            left |= bit
        if 2 * a >= q and 8 * b <= 5 * q:
            right |= bit
        if 7 * a >= 3 * q and 7 * b <= 4 * q:
            centre |= bit
    return low, high, left, right, centre


def two(a, b, c, d):
    return (a & b) | (c & d) | ((a | b) & (c | d))


def three(a, b, c, d):
    return ((a & b) & (c | d)) | ((a | b) & (c & d))


def accepted(w, x, y, z):
    a, b, c, d, e = w
    f, g, h, i, j = x
    k, l, m, n, o = y
    p, q, r, s, t = z
    box6 = two(a, f, k, p) & (b | g | l | q)
    box8 = three(c | d, h | i, m | n, r | s) & (c | h | m | r) & (d | i | n | s)
    box14 = three(e, j, o, t)
    return box6 | box8 | box14


def literal(v, t, p):
    # A slow direct test for a single point with no thickness.
    r = [a * t % p for a in v]
    box6 = sum(6 * x <= p for x in r) >= 2 and any(
        p <= 2 * x and 3 * x <= 2 * p for x in r
    )
    box14 = sum(3 * p <= 7 * x <= 4 * p for x in r) >= 3
    mixed = [x for x in r if 3 * p <= 8 * x <= 5 * p]
    box8 = len(mixed) >= 3 and 2 * min(mixed) <= p <= 2 * max(mixed)
    return box6 or box8 or box14


def bits(x):
    while x:
        yield (x & -x).bit_length() - 1
        x &= x - 1


def large(lines, aux):
    primes = [p for p in range(BOUND + 1, GRID // 2) if prime(p)]
    allp = (1 << len(primes)) - 1
    # Bit j means that the interval about i/GRID contains a multiple of 1/p_j.
    hit = [
        sum(
            1 << j
            for j, p in enumerate(primes)
            if min(i * p % GRID, -i * p % GRID) <= p
        )
        for i in range(GRID)
    ]
    w = {x: grid_masks(GRID, x, 1) for x in range(-BOUND, BOUND + 1)}
    extra = 0
    outside = set()
    for v in lines:
        pts = accepted(*(w[i] for i in v))
        if not pts:
            outside.add(v)
            continue
        need = allp
        for t in bits(pts):
            need &= ~hit[t]
            if not need:
                break
        for j in bits(need):
            p = primes[j]
            check(any(literal(v, t, p) for t in range(1, p)), ("residual", v, p))
            extra += 1
    check(outside == set(aux), "all uncovered lines have auxiliary words")
    print(
        f"PASS {len(lines) - len(outside)} thick-grid directions, {extra} point checks, {len(primes)} intermediate primes"
    )


def representative(x, p):
    return min(tuple(sorted(t * pow(v, -1, p) % p for t in x)) for v in x if v)


def small(aux):
    total = 0
    cases = set()
    via_aux = 0
    for p in range(2, BOUND + 1):
        if not prime(p):
            continue
        w = [grid_masks(p, i, 0) for i in range(p)]
        failed = set()
        for a in range(p):
            for b in range(a, p):
                c = (-1 - a - b) % p
                if c < b:
                    continue
                total += 1
                pts = accepted(w[1], w[a], w[b], w[c])
                if p <= 19:
                    check(
                        pts
                        == sum(1 << j for j in range(p) if literal((1, a, b, c), j, p)),
                        "bit mask",
                    )
                if not pts:
                    failed.add(representative((1, a, b, c), p))
        covered = set()
        for v, (lo, hi) in aux.items():
            if ceil(lo * p) <= floor(hi * p):
                covered.add(representative([x % p for x in v], p))
        via_aux += len(failed & covered)
        cases.update((p, *v) for v in failed - covered)
    print(
        f"PASS {total} small triples, {via_aux} further classes by intervals, {len(cases)} direct cases"
    )
    return cases


def direct(cases):
    path = Path(__file__).with_name("cyclic-witnesses.txt")
    todo = cases.copy()
    for line in path.read_text().splitlines():
        p, a, b, c, d, w = line.split()
        t = tuple(map(int, (p, a, b, c, d)))
        check(t in todo, ("witness index", t))
        todo.remove(t)
        p, *v = t
        mat = shifts(TRI, v[:3])
        check([x % p for x in faces(mat)] == v, "direct faces")
        g = graph(
            4 * p,
            (
                (u * p + i, j * p + (i + mat[u][j]) % p)
                for u, j in combinations(range(4), 2)
                for i in range(p)
            ),
        )
        check(valid(g, list(map(int, w)), 4), ("direct witness", t))
    check(not todo, ("missing", len(todo)))
    print(
        f"PASS {len(cases)} cyclic lift witnesses, largest order {max(4 * t[0] for t in cases)}"
    )


def run():
    templates()
    aux = auxiliary()
    large(directions(), aux)
    direct(small(aux))


if __name__ == "__main__":
    run()
