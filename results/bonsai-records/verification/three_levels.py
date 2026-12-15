#!/usr/bin/env python3
"""Rational controls for the nonvanishing lemma and power-sum recovery."""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial

from verify import parse, record_counts, require, threshold_counts


@cache
def series(r, j):
    """(r+j)! [z^(r+j)] (exp(z)-1-z)^j."""
    if j == 0:
        return int(r == 0)
    if j > r:
        return 0
    return sum(comb(r+j, k+1) * series(r-k, j-1) for k in range(1, r-j+2))


@cache
def coefficient(a, r):
    """Integral of x^(a-1) [z^r] log M_x(z)."""
    return sum(Fraction((-1)**(j-1)*series(r, j)*factorial(a-1),
                        j*factorial(a+r+j)) for j in range(1, r+1))


def check_signs():
    for a in (1, 2):
        for r in range(2, 101):
            sign = (-1)**((r-2)//2)
            require(sign*coefficient(a, r) > 0, (a, r))
    require(coefficient(7, 4) == 0 and coefficient(26, 5) == 0, "negative controls")
    print("PASS signs a=1,2 r=2..100 and zeros (7,4),(26,5)")


def partitions(n, least=1):
    if not n:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,)+rest


def test_recovery(limit=16):
    tested = pairs = 0
    largest = 0
    for a in (1, 2):
        for m in range(1, limit+1):
            n = m + a
            groups = defaultdict(list)
            for sizes in partitions(m):
                k = len(sizes)
                f = tuple(((),)*(b-1) for b in sizes)
                for _ in range(a):
                    f = (f,)
                counts = record_counts(f)
                mean = Fraction(sum(j*x for j, x in enumerate(counts)), factorial(n))
                shifted = mean - sum(Fraction(1, j) for j in range(1, a+1))
                require(shifted == Fraction(k, a+1) + Fraction(m-k, a+2), sizes)
                powers = tuple(sum((b-1)**r for b in sizes) for r in range(k+1))
                groups[k].append((powers, counts))
                tested += 1
            for group in groups.values():
                for (u, x), (v, y) in combinations(group, 2):
                    r = next(i for i, t in enumerate(u) if t != v[i])
                    lhs = Fraction(sum(comb(j, r)*(b-c) for j, (b, c)
                                       in enumerate(zip(x, y))), factorial(n))
                    rhs = a * (-1)**r * coefficient(a, r) * (u[r]-v[r])
                    require(lhs == rhs != 0, (a, m, r))
                    largest = max(largest, r)
                    pairs += 1
    print(f"PASS star-forest powers m<= {limit} cases={tested} pairs={pairs} "
          f"last first difference={largest}")


def high_order_cases():
    # The first pair agrees through degree three. The second uses the fifth
    # finite difference and agrees through degree four.
    pairs = [(4, (0, 4, 7, 11), (1, 2, 9, 10), 7),
             (5, tuple(i for i in range(0, 6, 2) for _ in range(comb(5, i))),
              tuple(i for i in range(1, 6, 2) for _ in range(comb(5, i))), 26)]
    for r, u, v, zero in pairs:
        delta = [sum(b**i for b in u)-sum(b**i for b in v) for i in range(r+1)]
        require(not any(delta[:-1]) and delta[r], (u, v))
        for a in (1, 2, zero):
            core = parse("((()))") if a == 2 else ()
            values = []
            for group in (u, v):
                f = tuple(sorted(tuple(sorted(core + ((),)*b)) for b in group))
                for _ in range(a):
                    f = (f,)
                values.append(record_counts(f))
            x, y = values
            require(x != y and len(x) == len(y), "control pair")
            differences = [Fraction(sum(comb(j, i)*(b-c) for j, (b, c)
                                        in enumerate(zip(x, y))), factorial(len(x)-1))
                           for i in range(r+1)]
            expected = a * (-1)**r * coefficient(a, r) * delta[r]
            require(not any(differences[:-1]) and differences[-1] == expected, (a, r))
            require((expected == 0) == (a == zero), (a, r))
            threshold_counts.cache_clear()
    print("PASS first differences r=4,5 with a shared path and both vanishing controls")


if __name__ == "__main__":
    check_signs()
    test_recovery()
    high_order_cases()
