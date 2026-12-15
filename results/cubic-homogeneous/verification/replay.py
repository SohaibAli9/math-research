#!/usr/bin/env python3
"""Replay the catalogue pass with an independent, witness-checking C++ solver."""

import argparse
import csv
import hashlib
import subprocess
import tempfile
from pathlib import Path

from reductions import exceptions, isomorphic
from verify import check, graph6, properties, unrestricted

HERE = Path(__file__).resolve().parent


def read_log(n, row, log, remainder, ex):
    expected = (
        f"n={n} total={row['total']} checked_witness={int(row['three']) + int(row['four_only'])}"
        f" prism={row['prism']} remaining={row['other']}"
    )
    check(log.splitlines()[-1] == expected, (log, expected))
    gs = [graph6(line) for line in remainder.splitlines()]
    names = {name for name, g in ex.items() if len(g) == n}
    for g in gs:
        check(
            properties(g)["bridgeless"] and unrestricted(g) is None, ("unexpected", g)
        )
        matches = [name for name in names if isomorphic(g, ex[name])]
        check(len(matches) == 1, ("unclassified", g))
        names.remove(matches[0])
    check(not names, names)
    print(expected, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "data", type=Path, help="directory holding c4.g6 through c24.g6.gz"
    )
    parser.add_argument("--through", type=int, choices=range(4, 25, 2), default=24)
    parser.add_argument(
        "--receipts-only",
        action="store_true",
        help="read lognegN.txt and negN.txt from a previous run, skip C++",
    )
    args = parser.parse_args()
    ex = exceptions()
    with tempfile.TemporaryDirectory(dir=args.data) as work:
        exe = Path(work) / "audit"
        if not args.receipts_only:
            subprocess.run(
                [
                    "g++",
                    "-std=c++20",
                    "-O3",
                    "-march=native",
                    str(HERE / "census.cpp"),
                    "-lz",
                    "-o",
                    str(exe),
                ],
                check=True,
            )
        total = 0
        with (HERE / "catalogue.tsv").open() as meta:
            for row in csv.DictReader(meta, delimiter="\t"):
                n = int(row["n"])
                if n > args.through:
                    break
                path = args.data / (f"c{n}.g6" + (".gz" if n == 24 else ""))
                with path.open("rb") as source:
                    check(
                        hashlib.file_digest(source, "sha256").hexdigest()
                        == row["sha256"],
                        f"wrong input digest at n={n}",
                    )
                if args.receipts_only:
                    log = (args.data / f"logneg{n}.txt").read_text()
                    remainder = (args.data / f"neg{n}.txt").read_text()
                else:
                    with path.open("rb") as source:
                        r = subprocess.run(
                            [str(exe)],
                            stdin=source,
                            capture_output=True,
                            text=True,
                            check=True,
                        )
                    log, remainder = r.stderr, r.stdout
                read_log(n, row, log, remainder, ex)
                total += int(row["total"])
    print(
        f"PASS {'saved receipts' if args.receipts_only else 'independent replay'} "
        f"through {args.through}, {total:,} graphs"
    )


if __name__ == "__main__":
    main()
