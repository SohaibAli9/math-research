#!/usr/bin/env python3
"""Read the pinned Vojtechovsky and Yang library as data. Never execute GAP input."""

import argparse
import hashlib
import re
from collections import Counter, defaultdict
from pathlib import Path
from zipfile import ZipFile

from verify import analyze, check, height, isomorphism, node, orbits, regular, signatures
from verify import tmn, trivial, validate

DIGEST = "abd8e9c9739b7d2a2fbfef3facbdae7c9acf38698f5d00005c0be9b345ac8189"
COUNTS = [0, 1, 1, 3, 7, 22, 73, 298, 1581, 11079]


def compose(g, h):
    return tuple(g[x] for x in h)


def conj(g, h):
    result = [None] * len(g)
    for x, y in enumerate(g):
        result[y] = g[h[x]]
    return tuple(result)


def gap_perm(n, raw):
    perm = list(range(n))
    for cycle in re.findall(r"\(([^()]*)\)", raw):
        points = [int(x) - 1 for x in cycle.split(",") if x]
        for x, y in zip(points, points[1:] + points[:1]):
            perm[x] = y
    check(sorted(perm) == list(range(n)))
    return tuple(perm)


def group(n, gens):
    work = [tuple(range(n))]
    found = set(work)
    for g in work:
        for a in gens:
            h = compose(a, g)
            if h not in found:
                found.add(h)
                work.append(h)
    return work


def folders(n, gens):
    """For each orbit choose the least representative, transporters, Z(G_x)."""
    G = group(n, gens)
    unseen = set(range(n))
    result = []
    while unseen:
        x = min(unseen)
        transport = {a[x]: a for a in G}
        unseen.difference_update(transport)
        stab = [a for a in G if a[x] == x]
        center = sorted(a for a in stab if all(compose(a, b) == compose(b, a) for b in stab))
        result.append((transport, center))
    return result


def entries(archive, n):
    raw = archive.read(f"quandles_of_order_{n}.txt").decode("ascii").replace("\\\n", "")
    blocks = re.findall(r":=\s*(.+?);", raw, flags=re.S)
    groups, ids = [re.findall(r"\[([^\[\]]*)\]", b) for b in blocks]
    for group_text, deltas in zip(groups, ids, strict=True):
        gens = [gap_perm(n, g) for g in re.split(r"(?<=\)),\s*(?=\()", group_text)]
        choices = folders(n, gens)
        for k, token in enumerate(deltas.split(",")):
            step = int(token.strip() or 1)
            key = step if k % 100 == 0 else key + step
            index = key - 1
            q = [None] * n
            for transport, center in reversed(choices):
                index, digit = divmod(index, len(center))
                for y, t in transport.items():
                    q[y] = conj(t, center[digit])
            check(index == 0)
            yield validate(q)


def census(path, limit=8):
    check(hashlib.sha256(path.read_bytes()).hexdigest() == DIGEST, "wrong catalogue")
    totals = [0] * 3
    with ZipFile(path) as archive:
        for n in range(1, limit + 1):
            fibres, buckets = defaultdict(list), defaultdict(list)
            count = 0
            for q in entries(archive, n):
                count += 1
                tree, tos = analyze(q)
                sig = (tree, tos, tuple(sorted(signatures(q))))
                for r in buckets[sig]:
                    check(isomorphism(q, r) is None, "duplicate", n, count)
                buckets[sig].append(q)
                if tos:
                    fibres[tree].append(q)
            check(count == COUNTS[n], "catalogue size", n, count)
            if n == 5:
                check(node([(), regular(2, 2)]) not in fibres, "Proposition 1")
            singles = {tree: qs[0] for tree, qs in fibres.items() if len(qs) == 1}
            expected = [trivial(n)] + [tmn(m, n - m) for m in range(1, n // 2 + 1) if n > 2]
            check(len(singles) == len(expected))
            for q in expected:
                check(isomorphism(singles[analyze(q)[0]], q) is not None, n)
            check(all(len(orbits(q)) >= 2 for t, qs in fibres.items() if height(t) for q in qs))
            size = sum(map(len, fibres.values()))
            print(f"n={n} tables={count} tOS={size} trees={len(fibres)} "
                  f"deep={sum(height(t) >= 3 for t in fibres)} unique={len(singles)}")
            if n <= 8:
                totals = [a + b for a, b in zip(totals, (count, size, len(singles)))]
    check(totals == [1986, 1760, 23])
    print("PASS Section 6 through 8: 1986 tables, 1760 tOS, 23 unique, all T_n or T_m,n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--limit", type=int, default=8, choices=[8, 9])
    args = parser.parse_args()
    census(args.archive, args.limit)
