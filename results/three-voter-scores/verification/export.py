#!/usr/bin/env python3
"""Emit compact positive certificates for replay by the separate audit checker."""
import json
from itertools import combinations_with_replacement, product
from minimum import diagram
from phases import special
from triples import CHUNKS, H, L, PACKETS, S, TAILS, suffixes, template, weight


def output(kind, key, groups, heights, rows, pair=None):
    print(json.dumps([kind, key, groups, heights, rows, pair], separators=(',', ':')))


def ordinary(kind, groups, r, s):
    blocks = template(groups, r, s)
    h, rows = [], []
    for _, (ordered, data) in blocks:
        rows.extend((len(h)+l, w) for l, w in data)
        h.extend(ordered)
    output(kind, (r, s), [g for g, _ in blocks], h, rows)


def main():
    for g in PACKETS:
        ordinary('pure', g, 0, 0)
    for k in range(9):
        for g in combinations_with_replacement(CHUNKS, k):
            for tail in TAILS:
                blocks = g+((tail,) if tail else ())
                for r in range(4):
                    for s in range(1, 7-r):
                        if r+2*s <= weight(blocks) <= 26 and (weight(blocks)-r-2*s) % 3 == 0:
                            ordinary('normal', blocks, r, s)

    for x, y, z, tail in product(range(3), range(3), range(2), TAILS):
        if x and y:
            continue
        g = tuple(sorted((L,)*x + (H,)*y + (S,)*z + ((tail,) if tail else ())))
        for mode in (-1, 0, 1, 2):
            if (weight(g)-mode) % 3 == 0:
                output('special', mode, *special(g, mode))

    for z, d, e in product(range(1, 9), range(2), range(2)):
        y = z+d
        x = y+e
        for a, b in product(range(x), range(x+y)):
            for seq, u, v, tail in suffixes((x, y, z), z, a, b):
                if u+v+2-(x+y-2*z+3+sum(tail)) != 3:
                    continue
                t, rem = divmod(sum(seq)-a-b-2, 3)
                if rem or t < 1:
                    continue
                p = (3,)*t+(2,)*(b//2+1)+(1,)*(a+b%2)
                order, intervals = diagram((p, tuple(-x for x in seq)))
                h = [seq[i-len(p)] for i in order]
                output('exception', (a, b, seq), [], h, [(l, u-l+1) for l, u, _ in intervals])


if __name__ == '__main__':
    main()
