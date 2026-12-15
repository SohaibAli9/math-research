#!/usr/bin/env python3
"""Check large-run output files. This command does not recompute the large searches."""

import csv
import re
from argparse import ArgumentParser
from pathlib import Path

from reductions import exceptions, isomorphic
from replay import read_log
from verify import check, edges_of, graph6, unrestricted

ROOT = Path(__file__).parent


def hunter(small, last):
    ex = exceptions()
    total = witness = prisms = 0
    with (ROOT / "catalogue.tsv").open() as meta:
        rows = list(csv.DictReader(meta, delimiter="\t"))
    if last:
        rows.append({"n": 26, "total": 2094480864, "other": 0})
    for row in rows:
        n = int(row["n"])
        directory = last if n == 26 else small
        log = (directory / f"hunt{n}.log").read_text().splitlines()
        emitted = (directory / f"emitted{n}.g6").read_text()
        summary = [s for s in log if s.startswith("n=")]
        check(len(summary) == 1, ("missing record", n))
        check(f"All done, {row['total']} graphs generated with {n} vertices." in log, n)
        if n == 26:
            # No minimum-palette split was performed at order 26.
            m = re.fullmatch(
                r"n=26 total=(\d+) checked_witness=(\d+) prism=(\d+) remaining=0",
                summary[0],
            )
            check(
                m and int(m[2]) + int(m[3]) == int(row["total"]), "counts at order 26"
            )
            row.update(three=0, four_only=int(m[2]), prism=int(m[3]))
        read_log(n, row, summary[0], emitted, ex)
        total += int(row["total"])
        witness += int(row["three"]) + int(row["four_only"])
        prisms += int(row["prism"])
    check(total - witness - prisms == len(ex), "classification")
    print(
        f"PASS saved generator totals: {total:,} graphs, {witness:,} checked witnesses, {prisms:,} prism obstructions, {len(ex)} others"
    )


def edits(data):
    ex = exceptions()
    ng = nv = ne = 0
    for m, count in enumerate([1, 1, 2, 6, 15, 48, 215, 1140, 7376, 56025, 479741], 3):
        n = m * 2
        e = n * 3 // 2
        for mode, stem in [("single", "edits"), ("pair", "adjedits")]:
            log = (data / f"log{stem}{m}.txt").read_text().splitlines()
            negatives = (data / f"{stem}{m}.txt").read_text().splitlines()
            vertices = n * count if mode == "single" else 0
            name = "B" if mode == "single" else "A"
            expected = set()
            if mode == "single" and n == 8:
                expected = {("v", i, -1) for i in range(8)}
            if mode == "pair" and n == 6:
                expected = {("a", i, j) for i, j in edges_of(graph6("EFz_"))}
            check(
                log[-1]
                == f"n={n} graphs={count} edges={e * count} vertices={vertices} negative={len(expected)}",
                (m, mode),
            )
            for line in negatives:
                before, kind, i, j, after = line.split()
                check(len(graph6(before)) == n, "base order")
                a = (kind, int(i), int(j))
                check(a in expected, ("unexpected edit", a))
                expected.remove(a)
                g = graph6(after)
                check(
                    isomorphic(g, ex[name]) and unrestricted(g) is None, ("negative", g)
                )
            check(not expected, "missing exceptional edit")
        ng += count
        nv += n * count
        ne += e * count
    print(
        f"PASS saved bipartite edits: {ng:,} graphs, {ne:,} subdivisions, {nv:,} single and {ne:,} adjacent triangle expansions"
    )


def marks(data):
    ex = exceptions()
    checked = 0
    for n, count in zip(range(4, 15, 2), (1, 2, 4, 14, 57, 341)):
        total = count << ((3 * n) // 2)
        log = (data / f"alogmark{n}.txt").read_text().splitlines()
        bad = (data / f"amark{n}.txt").read_text().splitlines()
        check(log[-1] == f"n={n} cores={count} marked_graphs={total} bad={len(bad)}", n)
        names = {k for k in ("F0", "A", "B", "J") if len(ex[k]) == n}
        slots = set()
        for line in bad:
            before, mask, after, tag = line.split()
            h = graph6(before)
            g = graph6(after)
            check(tag == "impossible" and len(h) == n, "unrecognized marking case")
            if int(mask) == 0:
                matches = [k for k in names if isomorphic(g, ex[k])]
                check(
                    len(matches) == 1 and h == g and unrestricted(g) is None,
                    "bare core",
                )
                names.remove(matches[0])
            else:
                check(
                    n == 6 and int(mask).bit_count() == 1 and len(g) == 7, "subdivision"
                )
                (u,) = [i for i, row in enumerate(g) if len(row) == 2]
                a, b = g[u]
                check(u == 6 and b in h[a] and set(h[a]) & set(h[b]), "triangle edge")
                check(
                    set(edges_of(g))
                    == (set(edges_of(h)) - {(a, b)}) | {(a, u), (b, u)},
                    "subdivision structure",
                )
                slots.add((a, b))
        check(not names and len(slots) == (6 if n == 6 else 0), ("missing marks", n))
        checked += total
    print(f"PASS saved marked-core totals: {checked:,} cases through order 14")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument(
        "--through-24", action="store_true", help="skip the order-26 generator run"
    )
    parser.add_argument(
        "--generator-only",
        action="store_true",
        help="skip marked cores and bipartite edits",
    )
    args = parser.parse_args()
    hunter(args.data / "rebuild", None if args.through_24 else args.data / "huntbin")
    if not args.generator_only:
        edits(args.data)
        marks(args.data)


if __name__ == "__main__":
    main()
