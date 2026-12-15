#!/usr/bin/env python3
"""Exact finite checks of the formulae and arithmetic used in RANDOM.md and FALL.md."""

from collections import Counter
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import factorial, prod

from verify import check


def constants():
    # The explicit numerical bounds in (3) and (5), using integers only.
    check(4**3 > F(9, 4) ** 5, "Holder numerator")
    check(F(4, 27) ** 3 * F(17, 4) ** 5 / 9 > F(3, 4) ** 3, "M''")
    a = F(9, 4) * F(3, 8)
    b = F(9, 4) * F(5, 4) / 2 * F(3, 8) ** 2
    check((a, b) == (F(27, 32), F(405, 2048)), "Taylor coefficients")
    check(2 * b < 1 and a + b > 1, "quadratic comparison")
    check(4**6 > F(26, 5) ** 5 and 4 * F(4, 3) ** 5 < 18, "edge bound")
    check(F(5, 3) / (16 * 15) == F(1, 144), "normalization")


def pairs(r, palette=4):
    labels = list(product(range(palette), repeat=r))
    return [
        (u, v)
        for u, v in combinations(range(len(labels)), 2)
        if all(a != b for a, b in zip(labels[u], labels[v]))
    ]


def allowed(triple, r, homogeneous, palette=4):
    if not homogeneous:
        return True
    return all(
        len({(i // palette**j) % palette for i in triple}) == 2 for j in range(r)
    )


def local(r, homogeneous):
    s, d = 4**r, 3**r
    orient = sorted((i, j) for u, v in pairs(r) for i, j in [(u, v), (v, u)])
    check(len(orient) == s * d, "directed degree")
    total = (72 if homogeneous else 108) ** r
    for v in range(s):
        choices = [j for i, j in orient if i == v]
        check(len(choices) == d, "label graph degree")
        law = [t for t in product(choices, repeat=3) if allowed(t, r, homogeneous)]
        check(len(law) * s == total, "local state space")
        for a, b in combinations(range(3), 2):
            c = Counter((t[a], t[b]) for t in law)
            check(len(c) == d * d and set(c.values()) == {len(law) // d**2}, "pairs")
        for a, b in combinations(choices, 2):
            check(
                any(
                    allowed((i, j, a), r, homogeneous)
                    and allowed((i, j, b), r, homogeneous)
                    for i, j in product(choices, repeat=2)
                ),
                "lattice generators",
            )
        products = Counter((i, j) for t in law for i in t for j in t)
        for i, j in product(choices, repeat=2):
            check(
                products[i, j] * s * d**2 == total * (6 + 3 * d * (i == j)),
                "second moment matrix",
            )


def determinant(a):
    sign, prev = 1, 1
    for i in range(len(a) - 1):
        if not a[i][i]:
            t = next(j for j in range(i + 1, len(a)) if a[j][i])
            a[i], a[t] = a[t], a[i]
            sign *= -1
        for j in range(i + 1, len(a)):
            for k in range(i + 1, len(a)):
                value = a[i][i] * a[j][k] - a[j][i] * a[i][k]
                a[j][k], rem = divmod(value, prev)
                check(rem == 0, "Bareiss division")
        prev = a[i][i]
    return sign * a[-1][-1]


def prefactor_square(r):
    edges = [set(e) for e in pairs(r)]
    s, d, h = 4**r, 3**r, len(edges)
    # This includes the constant direction, whose eigenvalue is -1/3.
    mat = [[3 * d * (e == f) - 2 * len(e & f) for e in edges] for f in edges]
    restricted_det = F(-3 * determinant(mat), (3 * d) ** h)
    return 1 / (3 ** (s - 1) * restricted_det)


def direct(n, palette=4):
    # Enumerate labelled pairings themselves. Terms with loops vanish.
    def visit(stubs, edges):
        if not stubs:
            yield tuple(sorted(edges))
            return
        a, *rest = stubs
        for i, b in enumerate(rest):
            if a != b:
                yield from visit(rest[:i] + rest[i + 1 :], edges + [(a, b)])

    @cache
    def suffix(stubs):
        if not stubs:
            return Counter({(): 1})
        a, *rest = stubs
        results = Counter()
        for i, b in enumerate(rest):
            if a == b:
                continue
            for edges, count in suffix(tuple(rest[:i] + rest[i + 1 :])).items():
                results[tuple(sorted(((a, b), *edges)))] += count
        return results

    stubs = [i // 3 for i in range(3 * n)]
    multiplicities = suffix(tuple(stubs))
    if n <= 4:
        check(multiplicities == Counter(visit(stubs, [])), "literal enumeration")
    totals = Counter()
    for edges, mult in multiplicities.items():
        rows = [[] for _ in range(n)]
        for a, b in edges:
            rows[a].append(b)
            rows[b].append(a)
        p = z = 0
        for c in product(range(palette), repeat=n):
            if all(c[a] != c[b] for a, b in edges):
                p += 1
                z += all(len({c[t] for t in row}) == 2 for row in rows)
        for r in (1, 2):
            totals[r, False] += mult * p**r
            totals[r, True] += mult * z**r
    return totals


@cache
def row_count(degrees, labels, r, homogeneous, palette):
    if not any(degrees):
        return 1
    count = 0
    for t in product([i for i, x in enumerate(degrees) if x], repeat=3):
        if not allowed(tuple(labels[j] for j in t), r, homogeneous, palette):
            continue
        left = tuple(x - t.count(i) for i, x in enumerate(degrees))
        if min(left) >= 0:
            count += row_count(left, labels, r, homogeneous, palette)
    return count


def edge_types(choices, k, prefix, rem, start):
    # If any used label cannot reach a positive multiple of
    # three in the remaining incident positions, prune the type.
    marks = [sum(i in e for e in prefix) for i in range(k)]
    missing = [(-x) % 3 if x else 3 for x in marks]
    if sum(missing) > 2 * rem or max(missing) > rem:
        return
    if rem == 0:
        yield prefix
        return
    for index in range(start, len(choices)):
        if any(missing[i] for i in range(choices[index][0])):
            break
        yield from edge_types(choices, k, (*prefix, choices[index]), rem - 1, index)


def sum_by_type(n, r, homogeneous, palette=4):
    # A nonempty support has at most n labels. List its undirected counts
    # directly, requiring each row total to be positive and divisible by 3.
    allowed_edges = set(pairs(r, palette))
    total = 0
    for k in range(2, n + 1):
        for support in combinations(range(palette**r), k):
            choices = [
                (i, j)
                for i, j in combinations(range(k), 2)
                if (support[i], support[j]) in allowed_edges
            ]

            for taken in edge_types(choices, k, (), 3 * n // 2, 0):
                counts = Counter(taken)
                degrees = [sum(i in e for e in taken) for i in range(k)]
                if any(not x or x % 3 for x in degrees):
                    continue
                ways = factorial(n) // prod(factorial(x // 3) for x in degrees)
                for i in range(k):
                    row = tuple(counts[min(i, j), max(i, j)] for j in range(k))
                    ways *= row_count(row, support, r, homogeneous, palette)
                total += ways * prod(factorial(x) for x in counts.values())
    return total


def three_arithmetic():
    d = F(5, 16)
    k = 1 / d - 1
    coeff = [
        d * prod(1 - d + i for i in range(j)) / factorial(j)
        + F(j == 0, 4)
        - F(1, 8) / d * prod(k - i for i in range(j)) / factorial(j) / 2**j
        for j in range(4)
    ]
    check(6**5 > F(3, 2) ** 16, "boundary derivative")
    check(
        coeff == [F(13, 80), -F(1441, 6400), F(50457, 1024000), F(12942677, 81920000)],
        "Taylor",
    )
    a, b, c, e = coeff
    check(
        a + 2 * b / 3 > 0 and c > 0 and e > 0 and a + b + 4 * e / 9 > 0,
        "positive derivative",
    )
    check(F(21, 22) * F(32, 21) == F(16, 11), "KL balance")


def three_law(r):
    s, d = 3**r, 2**r
    orient = sorted((i, j) for u, v in pairs(r, 3) for i, j in [(u, v), (v, u)])
    scale = 3**r

    def weight(a, b):
        return 2 ** sum((a // 3**i) % 3 != (b // 3**i) % 3 for i in range(r))

    for v in range(s):
        choices = [j for i, j in orient if i == v]
        law = [t for t in product(choices, repeat=3) if allowed(t, r, True, 3)]
        check(len(choices) == d and len(law) * s == 18**r, "three-colour local states")
        for a, b in combinations(range(3), 2):
            c = Counter((t[a], t[b]) for t in law)
            for i, j in product(choices, repeat=2):
                check(
                    c[i, j] * d * scale == len(law) * weight(i, j),
                    "conditional transition",
                )
        for i, j in combinations(choices, 2):
            check(
                any(
                    (a, b, i) in law and (a, b, j) in law
                    for a, b in product(choices, repeat=2)
                ),
                "three-colour lattice",
            )
        m = Counter((i, j) for t in law for i in t for j in t)
        for i, j in product(choices, repeat=2):
            check(
                m[i, j] * scale * d
                == len(law) * (3 * scale * (i == j) + 6 * weight(i, j)),
                "covariance",
            )
    mat = [
        [scale * ((i, j) == (k, l)) - 2 * (i == l) * weight(j, k) for k, l in orient]
        for i, j in orient
    ]
    # Remove the eigenvalue -1 on the constant direction in I - 2Q.
    return F(-(scale ** len(orient)), determinant(mat))


def independent_three_total(n):
    fac = [factorial(i) for i in range(3 * n + 1)]
    total = 0
    for a in range(n // 2 + 1):
        for b in range(n // 2 + 1):
            c = n - a - b
            sizes = a, b, c
            edge = [3 * (n // 2 - t) for t in sizes]
            doubled = [
                x - y for i, x in enumerate(edge) for j, y in enumerate(sizes) if i != j
            ]
            if min(doubled) >= 0:
                total += prod(fac[x] for x in edge) // prod(fac[x] for x in doubled)
    return total * 3**n * fac[n]


def three_checks():
    three_arithmetic()
    first, second = [three_law(r) for r in (1, 2)]
    check(first == F(27, 121), "fall first prefactor")
    # lambda=1/3 once and z,conjugate(z) twice each.
    # (1-2*z/3)(1-2*conj(z)/3)=43/27 and
    # (1-2*z*z)(1-2*conj(z)*conj(z))=17/9.
    determinant_product = F(7, 9) * F(43, 27) ** 4 * F(17, 9) ** 4 * F(1, 3) ** 8
    check(
        second * determinant_product == first**2,
        ("fall second", second, determinant_product),
    )
    print(
        "PASS fall local states, lattices, covariance, derivative and moment constants"
    )
    for n in (2, 4, 6):
        result = direct(n, 3)
        check(result[1, True] == independent_three_total(n), ("fall closed sum", n))
        for r in (1, 2):
            check(
                sum_by_type(n, r, True, 3) == result[r, True],
                ("fall pairing check", n, r),
            )
        print(
            f"PASS order {n} pairing totals Z3={result[1, True]} Z3_squared={result[2, True]}"
        )
    for n in (100, 200, 400):
        val = independent_three_total(n)
        normalized = F(
            val * 2 ** (2 * n) * factorial(3 * n // 2), factorial(3 * n) * 3 ** (n // 2)
        )
        print(
            f"order {n} fall first moment divided by (3/2)^(n/2) = {float(normalized):.9f}"
        )


def run():
    constants()
    three_checks()
    for r, hom in product((1, 2), (False, True)):
        local(r, hom)
    first, second = [prefactor_square(r) for r in (1, 2)]
    check(first == F(3, 5) ** 3, "first prefactor")
    check(second / first**2 == F(9, 7) ** 9, "second moment ratio")
    print("PASS local moments, lattices, scalar bounds and determinants in RANDOM.md")
    for n in (2, 4):
        totals = direct(n)
        for key, count in sorted(totals.items()):
            check(sum_by_type(n, *key) == count, ("pairing check", n, key))
        print(
            f"PASS order {n} pairing totals "
            f"Z={totals[1, True]} Z2={totals[2, True]} "
            f"P={totals[1, False]} P2={totals[2, False]}"
        )


if __name__ == "__main__":
    run()
