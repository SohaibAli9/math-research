#!/usr/bin/env python3
"""Exact finite-dimensional checks for arbitrarily many bounded branches."""
from collections import defaultdict
from functools import cache
from math import comb, factorial, gcd, lcm, prod

from flint import ctx, fmpz_mat, fmpz_poly

from verify import order, require

ctx.threads = 1
X = fmpz_poly([0, 1])
ZERO = fmpz_poly()
MOD = 1000000007


def join(a, b):
    return tuple(sorted(a + b))


def add_to(result, a, b, scalar, excess=None):
    for la, p in a.items():
        p = p * scalar
        for lb, q in b.items():
            label = join(la, lb)
            if excess is not None and sum(label)-len(label) > excess:
                continue
            result[label] = result.get(label, ZERO) + p*q


@cache
def scaled(f):
    """Return |f|! V_f(y), grouped by the partition of the power sums."""
    if not f:
        return {(): fmpz_poly([1])}
    n = order(f)
    if len(f) > 1:
        result = {}
        add_to(result, scaled(f[:1]), scaled(f[1:]), comb(n, order(f[:1])))
        return result
    result = {}
    for part, poly in scaled(f[0]).items():
        result[part] = poly * n
        new = join(part, (n - sum(part),))
        c = [0] * (n + 1)
        for i, x in enumerate(poly):
            q, r = divmod(n * x, n - i)
            require(not r, (n, part, i))
            c[n] += q
            c[i] -= q
        result[new] = result.get(new, ZERO) + fmpz_poly(c)
    return result


class Branch:
    def __init__(self, tree, scale):
        self.scale = scale
        self.v = defaultdict(dict)
        for part, p in scaled(tree).items():
            if part:
                self.v[len(part)][part] = p * (scale // factorial(order(tree)))
        self.log = {}

    def next(self, h):
        # C_h = h D^h [log V]_h. Use V' = V (log V)'.
        result = {la: p * (h * self.scale**(h-1)) for la, p in self.v[h].items()}
        for j in range(1, h):
            add_to(result, self.log[j], self.v[h-j], -self.scale**(h-j-1))
        self.log[h] = {la: p for la, p in result.items() if not p.is_zero()}
        return self.log[h]


def moment(terms, n):
    """Integral of a coefficient row, times a nonzero common denominator."""
    d = prod(n - j for j in terms)
    require(d != 0, "pole")
    factors = [d // (n - j) for j in terms]
    return [sum(c*v for c, v in zip(factors, col)) for col in zip(*terms.values())]


def pivots(rows):
    """Pick a nonsingular minor. All conclusions are checked in characteristic 0."""
    chosen = {}
    for part, row in rows.items():
        v = [x % MOD for x in row]
        for j, (_, w) in chosen.items():
            if v[j]:
                c = v[j]
                v = [(x-c*y) % MOD for x, y in zip(v, w)]
        j = next((i for i, x in enumerate(v) if x), None)
        if j is not None:
            c = pow(v[j], -1, MOD)
            chosen[j] = (part, [(x*c) % MOD for x in v])
    return [a for a, _ in chosen.values()], list(chosen)


def poly_row(terms, idx):
    num = [ZERO] * len(idx)
    den = fmpz_poly([1])
    for j, row in terms.items():
        num = [(X-j)*p + den*row[i] for p, i in zip(num, idx)]
        den *= X-j
    factor = gcd(*(int(x) for p in num for x in p))
    require(factor != 0, "zero row")
    return [p // factor for p in num]


def rank_at(data, n):
    """Merged monomials when the root part might not be the largest."""
    rows = []
    grouped = {}
    factor = lcm(*range(1, n+1))
    for part, terms in data.items():
        if sum(part) >= n:
            # At first difference these are identically zero for actual
            # inserted forests, whose total order is at most n-1.
            rows.extend(terms.values())
        else:
            mon = join(part, (n - sum(part),))
            for j, row in terms.items():
                dest = grouped.setdefault(mon, [0] * len(row))
                c = factor // (n-j)
                for i, x in enumerate(row):
                    dest[i] += c * x
    rows.extend(grouped.values())
    return fmpz_mat(rows).rank()
