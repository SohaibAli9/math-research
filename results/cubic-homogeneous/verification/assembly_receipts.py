#!/usr/bin/env python3
"""Check all base pieces and count decorated positions independently."""

import re
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path

from verify import check, graph6


def masks(g):
    return [sum(1 << x for x in row) for row in g]


def primitive(adj):
    # A nontrivial cut of size at most three has a connected shore
    # of at least two and at most n/2 vertices. Explore connected
    # sets only, tracking the boundary size incrementally.
    n = len(adj)
    dist = {1 << i: 3 for i in range(n)}
    todo = list(dist)
    for s in todo:
        if s.bit_count() >= n // 2:
            continue
        outside = 0
        m = s
        while m:
            low = m & -m
            outside |= adj[low.bit_length() - 1]
            m ^= low
        outside &= ~s
        while outside:
            low = outside & -outside
            outside ^= low
            t = s | low
            if t not in dist:
                d = dist[s] + 3 - 2 * (adj[low.bit_length() - 1] & s).bit_count()
                if d <= 3:
                    return False
                dist[t] = d
                todo.append(t)
    return True


@cache
def assignments(n, plain_or_triangle, free, marked):
    # b binary positions (ordinary or triangle), c free positions
    # (ordinary, triangle or prism with three possible orientations).
    b, c = plain_or_triangle, free
    if marked and n >= 8:
        return 2**b * 5**c
    return sum(
        comb(c, p) * 3**p * comb(b + c - p, a)
        for p in range(c + 1)
        for a in range(b + c - p + 1)
        if n + 2 * a + 4 * p >= (8 if marked else 21)
    )


def totals(adj):
    # Classify a matching by its whole endpoint set. For fixed endpoints
    # count perfect matchings inside the induced subgraph by deleting
    # one vertex with each possible partner.
    n = len(adj)

    @cache
    def perfect(t):
        if not t:
            return 1
        b = t & -t
        m = adj[b.bit_length() - 1] & t
        ans = 0
        while m:
            low = m & -m
            ans += perfect(t ^ b ^ low)
            m ^= low
        return ans

    out = [0] * ((n + 1) // 2)
    for t in range(1 << n):
        k = t.bit_count()
        if k % 2 or k == n:
            continue
        mul = perfect(t)
        if not mul:
            continue
        # The root can be any unmatched vertex. Separate those adjacent
        # to a marked endpoint from those outside its neighbourhood.
        alone = 0
        outside = 0
        for v, neighbours in enumerate(adj):
            contacts = (neighbours & t).bit_count()
            if t >> v & 1:
                alone += n == 4 or contacts == 1
            else:
                outside += n == 4 or not contacts
        near = n - k - outside
        if outside:
            out[k // 2] += (
                mul * outside * assignments(n, alone + near, outside - 1, k > 0)
            )
        if near:
            out[k // 2] += mul * near * assignments(n, alone + near - 1, outside, k > 0)
    return out


def read(rows):
    results = {}
    for line in rows:
        m = re.fullmatch(
            r"(\S+) aut=(\d+) cases=(\d+) tries=(\d+) split=(\d+) nodes=(\d+) totals((?: \d+)+)",
            line,
        )
        check(m is not None, ("malformed receipt", line))
        name = m[1]
        check(name not in results, ("repeated base graph", name))
        results[name] = [int(x) for x in m.groups()[1:6]] + [
            int(x) for x in m[7].split()
        ]
    return results


def validate(root, data, through):
    summary = Counter()
    for n in range(4, through + 1, 2):
        pieces = []
        for line in (root / f"c{n}.g6").read_text().splitlines():
            g = graph6(line)
            check(len(g) == n and all(len(r) == 3 for r in g), "bad input")
            a = masks(g)
            if primitive(a):
                pieces.append(line)
                expected = totals(a)
                check(
                    line in data and data[line][5:] == expected,
                    ("order or coverage", line, expected),
                )
        wanted = {s for s in data if ord(s[0]) - 63 == n}
        check(set(pieces) == wanted and len(pieces) == len(wanted), ("piece list", n))
        row = Counter(
            pieces=len(pieces),
            reduced=sum(data[g][1] for g in pieces),
            searches=sum(data[g][2] for g in pieces),
            concrete=sum(sum(data[g][5:]) for g in pieces),
        )
        summary.update(row)
        print(f"PASS n={n} {dict(row)}", flush=True)
    print(f"PASS through {through} {dict(summary)}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("--through", choices=(10, 12, 14), type=int, default=12)
    parser.add_argument(
        "--from-runs", action="store_true", help="use the external rerun logs"
    )
    parser.add_argument(
        "--write", action="store_true", help="save validated external logs"
    )
    args = parser.parse_args()
    saved = Path(__file__).with_name("assembly.txt")
    if args.from_runs or args.write:
        logs = [
            args.root / "menudata" / f"final{n}.log"
            for n in range(10, args.through + 1, 2)
        ]
        rows = [line for f in logs for line in f.read_text().splitlines()]
    else:
        rows = saved.read_text().splitlines()
    validate(args.root, read(rows), args.through)
    if args.write:
        saved.write_text("\n".join(rows) + "\n")


if __name__ == "__main__":
    main()
