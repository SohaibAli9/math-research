#!/usr/bin/env python3
"""Compare symbolic branch covers as functions of the graph labels.

Each displayed label is a formal linear expression. Eliminate the auxiliary
variables integrally, then use inclusion-exclusion on disequalities. The
result is a signed sum of indicators of homogeneous relation lattices.
Matching the coefficients is a sufficient identity over *all* abelian groups.
"""

import argparse
from collections import Counter, defaultdict
from pathlib import Path
from operator import add, sub


def check(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def axpy(x, q, y):
    if not q:
        return x
    if q == 1:
        return tuple(map(add, x, y))
    if q == -1:
        return tuple(map(sub, x, y))
    return tuple(a + q * b for a, b in zip(x, y))


def hermite(rows):
    """Row Hermite form by Euclidean division, keeping the column order."""
    a = list(rows)
    if not a:
        return ()
    i = 0
    for j in range(len(a[0])):
        while True:
            nz = [t for t in range(i, len(a)) if a[t][j]]
            if not nz:
                break
            p = min(nz, key=lambda t: abs(a[t][j]))
            a[i], a[p] = a[p], a[i]
            if a[i][j] < 0:
                a[i] = tuple(-x for x in a[i])
            if len(nz) == 1:
                for t in range(i):
                    a[t] = axpy(a[t], -(a[t][j] // a[i][j]), a[i])
                i += 1
                break
            for t in range(i + 1, len(a)):
                a[t] = axpy(a[t], -(a[t][j] // a[i][j]), a[i])
        if i == len(a):
            break
    check(not any(any(x) for x in a[i:]), "incomplete row reduction")
    return tuple(a[:i])


def reduced(row, basis):
    for b in basis:
        j = next(i for i, t in enumerate(b) if t)
        row = axpy(row, -(row[j] // b[j]), b)
    return row


def decode(line):
    tokens = iter(map(int, line.split()))
    dim, n, m, nt, ne, nd = [next(tokens) for _ in range(6)]

    def row():
        return tuple(next(tokens) for _ in range(dim))

    terminals = tuple((next(tokens), next(tokens)) for _ in range(nt))
    labels = [row() for _ in range(n)]
    edges = {}
    for _ in range(m):
        i, j = sorted((next(tokens), next(tokens)))
        edges[i, j] = row()
    check(len(edges) == m, "parallel edges in trace")
    labels.extend(edges[key] for key in sorted(edges))
    equations = [row() for _ in range(ne)]
    different = [row() for _ in range(nd)]
    check(next(tokens, None) is None, "trailing data")
    return (n, tuple(sorted(edges)), terminals), dim, labels, equations, different


def closed_systems(dim, labels, equations, different):
    # Auxiliary variables X, labels Y. Attach equations L X - Y = 0.
    size = len(labels)
    rows = [row + (0,) * size for row in equations]
    rows.extend(
        row + (0,) * i + (-1,) + (0,) * (size - i - 1) for i, row in enumerate(labels)
    )
    basis = hermite(rows)
    for i in range(dim):
        check(
            basis[i][:dim] == (0,) * i + (1,) + (0,) * (dim - i - 1),
            "non-unit variable projection",
        )
    relations = tuple(row[dim:] for row in basis[dim:])
    forbidden = set()
    for v in different:
        t = reduced(v + (0,) * size, basis)
        check(not any(t[:dim]), "uneliminated variable")
        f = t[dim:]
        if not any(f):
            return Counter()
        forbidden.add(min(f, reduced(tuple(-x for x in f), relations)))
    result = Counter({relations: 1})
    for f in sorted(forbidden):
        updated = result.copy()
        for system, count in result.items():
            same = hermite(system + (f,))
            updated[same] -= count
        result = Counter({q: n for q, n in updated.items() if n})
    return result


def compare(left, right):
    difference = defaultdict(Counter)
    numbers = []
    for file, sign in ((left, 1), (right, -1)):
        raw = Counter()
        for line in file.read_text().splitlines():
            key, *args = decode(line)
            raw[key] += 1
            for system, count in closed_systems(*args).items():
                difference[key][system] += sign * count
        numbers.append(raw)
    residual = {
        key: {system: amount for system, amount in d.items() if amount}
        for key, d in difference.items()
        if any(d.values())
    }
    print("symbolic state counts", *(sum(c.values()) for c in numbers))
    print(
        "unweighted shapes",
        len(difference),
        "different partition counts",
        sum(numbers[0][q] != numbers[1][q] for q in difference),
    )
    if residual:
        for key, d in list(residual.items())[:5]:
            print(
                "unresolved",
                key,
                "lattices",
                len(d),
                "coefficients",
                Counter(d.values()),
            )
        raise ArithmeticError(f"unmatched signed sums for {len(residual)} shapes")
    print("PASS identical signed relation-lattice counts for every model shape")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cpp_trace", type=Path)
    p.add_argument("python_trace", type=Path)
    args = p.parse_args()
    compare(args.cpp_trace, args.python_trace)
