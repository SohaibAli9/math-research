#!/usr/bin/env python3
"""Small, reproducible limits of three possible approaches."""
from itertools import permutations, product

from verify import labelled_scores, landau, verify
from search import witness


def check():
    old = ((1, 2, 3, 4, 5, 6), (3, 4, 5, 6, 1, 2), (6, 5, 2, 1, 4, 3))
    if labelled_scores(old) != (3, 2, 3, 2, 3, 2):
        raise ArithmeticError("wrong starting profile")
    unit = regular = 0
    for cuts in product(range(7), repeat=3):
        v = tuple(b[:i]+(7,)+b[i:] for b, i in zip(old, cuts))
        try:
            d = labelled_scores(v)
        except ValueError:
            continue
        unit += 1
        regular += d == (3,)*7
    if (unit, regular) != (169, 0):
        raise ArithmeticError("insertion claim")
    verify((3,)*7, witness((3,)*7))
    print("PASS 343 insertions, 169 unit, 0 regular. A different profile realizes the regular list.")

    d = (2, 3, 4, 1, 2, 3)
    if not landau(sorted(d)):
        raise ArithmeticError("bad example")
    # Fix voter 1's ranks at 0,...,5. Voter 2 determines voter 3 by (3).
    if any(sorted(5+d[i]-i-x for i, x in enumerate(p)) == list(range(6))
           for p in permutations(range(6))):
        raise ArithmeticError("unexpected fixed order")
    verify(sorted(d), witness(sorted(d)))
    print("PASS fixed labelled order impossible for the example, sorted target attainable")

    # Symmetric magnitudes are impossible irrespective of label assignment.
    d = (3,)*5+(9,)*10
    e = [(x-i) % 6 for i, x in enumerate(d)]
    if not all(x % 6 == 3 for x in d) or (e.count(2), e.count(4)) != (3, 2):
        raise ArithmeticError("residue obstruction")
    verify(d, witness(d))
    print("PASS asymmetric residue counts 3 and 2, target attainable")


if __name__ == '__main__':
    check()
