#!/usr/bin/env python3
"""Check reconstruction from the first differing connected ancestor patterns.

An internal vertex has label equal to its original subtree size. Selecting
a set of such vertices keeps their ancestor order, skipping omitted vertices.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from math import lcm

from flint import fmpz_mat, fmpz_poly

from branches import X, ZERO, add_to, join, moment, pivots, poly_row, rank_at
from verify import forests, order, require

# Every operator coefficient uses an integer denominator <= the branch bound.
SCALE = lcm(*range(1, 13))


@cache
def pattern(t):
    return 1 + order(t), tuple(sorted(pattern(x) for x in t if x))


@cache
def internal(p):
    return 1 + sum(internal(q) for q in p[1])


@cache
def split(p):
    """Count two-colorings with root in the first class. Omit the root in output."""
    _, children = p
    options = Counter({((), ()): 1})
    for child in children:
        new = Counter()
        for (a, b), c in split(child).items():
            first = ((child[0], a),)
            for (u, v), z in options.items():
                new[join(u, first), join(v, b)] += z*c
                new[join(u, b), join(v, first)] += z*c
        options = new
    return options


@cache
def leading(f, excess=None):
    """Leading squarefree coefficient on a selected forest, scaled once per vertex."""
    if not f:
        return {(): fmpz_poly([1])}
    out = {}
    if len(f) > 1:
        add_to(out, leading(f[:1], excess), leading(f[1:], excess), 1, excess)
        return out
    w, children = f[0]
    for part, p in leading(children, excess).items():
        require(sum(part) < w and p.degree() < w, (f, part, p))
        label = join(part, (w - sum(part),))
        c = [0] * (w+1)
        for j, x in enumerate(p):
            require(SCALE % (w-j) == 0, "denominator")
            q = x * (SCALE // (w-j))
            c[w] += q
            c[j] -= q
        out[label] = out.get(label, ZERO) + fmpz_poly(c)
        label = join(part, (1,))
        out[label] = out.get(label, ZERO) - SCALE * (X-1) * p
    return {k: v for k, v in out.items() if not v.is_zero()
            and (excess is None or sum(k) - len(k) <= excess)}


@cache
def connected(p, excess=None):
    """Leading squarefree coefficient in the logarithm, same scaling."""
    w, _ = p
    out = leading((p,), excess).copy()
    for (a, b), c in split(p).items():
        if b:
            add_to(out, connected((w, a), excess), leading(b, excess), -c, excess)
    return {k: v for k, v in out.items() if not v.is_zero()
            and (excess is None or sum(k) - len(k) <= excess)}


def integral_data(patterns):
    cols = [connected(p) for p in patterns]
    labels = sorted(set().union(*(c.keys() for c in cols)), key=lambda a: (sum(a), a))
    result = {}
    for part in labels:
        polys = [c.get(part, ZERO) for c in cols]
        powers = sorted(set().union(*({i for i, x in enumerate(p) if x} for p in polys)))
        result[part] = {j: tuple(int(p[j]) for p in polys) for j in powers}
    return result


def certify(h, group, k, lower):
    data = integral_data(group)
    sample = {la: moment(terms, 101) for la, terms in data.items()}
    parts, idx = pivots(sample)
    require(len(idx) == len(group), ("rank loss", h, len(idx), len(group)))
    cut = k + max(map(sum, parts))
    print(f"h={h} patterns={len(group)} rows={len(data)} cut={cut}", flush=True)
    mat = [poly_row(data[la], idx) for la in parts]
    # The determinant is a polynomial of degree at most the sum of row
    # degrees. Compute its Newton expansion by exact integer evaluations.
    degree_bound = sum(max(p.degree() for p in row) for row in mat)
    start = max(cut + 1, lower)
    values = []
    for z in range(start, start + degree_bound + 1):
        values.append(fmpz_mat([[p(z) for p in row] for row in mat]).det())
    coeffs = []
    while values:
        coeffs.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    require(any(coeffs), "zero minor")
    while not coeffs[-1]:
        coeffs.pop()
    direct = list(range(lower, min(start, cut + 1)))
    while not coeffs[0] or (min(coeffs) < 0 < max(coeffs)):
        if not coeffs[0]:
            direct.append(start)
        coeffs = [x+y for x, y in zip(coeffs, coeffs[1:])] + [coeffs[-1]]
        start += 1
        require(start < 2000, ("Newton shift", h))
    for n in direct:
        require(rank_at(data, n) == len(group), ("rank", n, h))
    print(f"PASS h={h} degree={len(coeffs)-1} bound={degree_bound} ray={start} direct={direct}",
          flush=True)


def prove(k, lower, selected):
    require(2 <= k <= 12, "invalid branch bound")
    groups = defaultdict(list)
    for size in range(2, k+1):
        for tree in forests(size-1):
            p = pattern(tree)
            groups[internal(p)].append(p)
    # h=1 follows from the fringe profile theorem.
    print(f"patterns excluding the singleton={sum(map(len, groups.values()))}", flush=True)
    for h in range(2, k):
        if not selected or h in selected:
            certify(h, groups[h], k, lower)
    if not selected:
        print(f"PASS every stage K<={k} for all n>={lower}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-branch", type=int, default=9)
    parser.add_argument("--from-order", type=int, default=22)
    parser.add_argument("--stages", type=int, nargs="+")
    args = parser.parse_args()
    prove(args.max_branch, args.from_order, args.stages)
