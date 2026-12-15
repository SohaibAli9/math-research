#!/usr/bin/env python3
"""Check rank after removing every possible factor of the unbounded families."""
from argparse import ArgumentParser
from array import array
from fractions import Fraction
from hashlib import blake2b
from pathlib import Path

from flint import fmpz_poly

from factors import combine
from stream_rank import columns, decode, insert, key
from verify import TREE_COUNTS, encode, require


def is_path(tree):
    while len(tree) == 1:
        tree = tree[0]
    return not tree


def family(tree):
    if is_path(tree) or all(not child for child in tree):
        return True
    while len(tree) == 1:
        tree = tree[0]
    return len(tree) == 2 and () in tree and all(is_path(child) for child in tree)


def belongs(k, cyclotomics):
    if k in cyclotomics:
        return True
    degree, coeffs = k
    if degree == 1:
        return coeffs[1] == 1 and coeffs[0] >= 0
    if degree != 2:
        return False
    # Invert the sign convention in stream_rank.key.
    c, d, e = (-v for v in coeffs)
    if d <= 0 or e <= 0 or 2*c % d:
        return False
    s = 2*c // d  # a+b
    a, r = divmod((s+1)*d, 2*e+d)
    return r == 0 and 1 <= a < s


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--through", default=15, type=int)
    parser.add_argument("--checkpoints", type=Path)
    args = parser.parse_args()
    require(1 <= args.through <= 20, args.through)
    expected = sum(TREE_COUNTS[:args.through+1])
    table = array("Q", [0]) * (1 << (expected * 3 // 2).bit_length())
    # phi(r)^2 >= r/2. Every factor tested has degree at most 19.
    cycs = {key(fmpz_poly.cyclotomic(r)) for r in range(2, 2*19**2+1)}
    high_cycs = {int.from_bytes(blake2b(repr(k).encode("ascii"),
                                      digest_size=8).digest(), "little")
                 for k in cycs if 8 < k[0] <= 19}
    high = excluded = steps = 0
    low = {}
    for n in range(1, args.through + 1):
        for code, _, digest, column in columns(args.binary.resolve(), n, args.checkpoints):
            if digest:
                require(insert(table, digest), ("duplicate digest", code))
                if digest in high_cycs:
                    require(family(decode(code)[0]), ("unexpected high cyclotomic", code))
                    excluded += 1
                else:
                    high += 1
                continue
            tree = decode(code)[0]
            col = {k: v for k, v in column.items() if not belongs(k, cycs)}
            if family(tree):
                require(not col, ("unrecognized model factor", code))
                excluded += 1
                continue
            while col:
                lead = max(col)
                if lead not in low:
                    low[lead] = col
                    break
                steps += 1
                old = low[lead]
                col = combine(col, old, Fraction(col[lead], old[lead]))
            else:
                raise AssertionError(("residual dependence", n, encode((tree,))))
        print(f"order={n} family={excluded} high={high} low={len(low)} "
              f"eliminations={steps}", flush=True)
    require(high + len(low) + excluded == expected, "rank")
    bound = args.through
    # 1 path per order, 1 new star per order >=3, n-2 leaf splits
    # per order >=3, with S_3 counted only once.
    overlap = bound + max(0, bound-2) + sum(n-2 for n in range(4, bound+1))
    require(excluded == overlap, (excluded, overlap))
    print(f"PASS rank={high+len(low)} after removing {excluded} family types "
          "and all possible family factors")


if __name__ == "__main__":
    main()
