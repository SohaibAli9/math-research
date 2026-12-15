#!/usr/bin/env python3
"""Check arbitrary multiplicities of components with a bound on each size.

Requires python-flint. Each column has a pivot chosen by the same ordering
of nonconstant irreducibles. Extra elimination is only needed for a tie.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import factorial
from flint import ctx, fmpz_poly

from verify import TREE_COUNTS, encode, forests, prunings, record_counts, require

ctx.threads = 1


def columns(bound):
    table = {(): fmpz_poly([1])}
    for n in range(1, bound + 1):
        for children in forests(n - 1):
            tree = (children,)
            p = fmpz_poly()
            for d, g in prunings(tree):
                p += table[g] * (factorial(n - 1) // factorial(n - d))
            p = p.left_shift(1)
            require(p.degree() == n and p(1) == factorial(n), (n, children))
            if n <= 9:
                require(tuple(p.coeffs()) == record_counts(tree), tree)
            if n < bound:
                table[tree] = p
            content, factors = p.factor()
            product = fmpz_poly([content])
            column = {}
            for factor, e in factors:
                product *= factor ** e
                key = (factor.degree(), tuple(map(int, factor.coeffs())))
                column[key] = int(e)
            require(product == p, children)
            yield n, children, column


def combine(a, b, ratio):
    out = a.copy()
    for k, v in b.items():
        out[k] = out.get(k, 0) - ratio * v
        if not out[k]:
            del out[k]
    return out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", default=15, type=int)
    args = parser.parse_args()
    require(1 <= args.through <= 17, "size range 1..17")
    rows = {}
    seen = Counter()
    eliminations = 0
    for n, tree, column in columns(args.through):
        seen[n] += 1
        relation = {tree: 1}
        while column:
            lead = max(column)
            if lead not in rows:
                rows[lead] = column, relation
                break
            eliminations += 1
            prev, witness = rows[lead]
            ratio = Fraction(column[lead], prev[lead])
            column = combine(column, prev, ratio)
            relation = combine(relation, witness, ratio)
        else:
            print("DEPENDENCE", [(encode((k,)), str(v)) for k, v in relation.items()])
        if seen[n] == TREE_COUNTS[n]:
            print(f"n={n} trees={seen[n]} cumulative_rank={len(rows)} "
                  f"eliminations={eliminations}", flush=True)
    require(len(rows) == sum(TREE_COUNTS[:args.through + 1]), "dependence")
    print(f"PASS {len(rows)} independent tree columns, arbitrary multiplicities")


if __name__ == "__main__":
    main()
