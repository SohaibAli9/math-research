#!/usr/bin/env python3
"""Run or check the 256 residue classes of snarkhunter at order 28."""

import hashlib
import re
import subprocess
from argparse import ArgumentParser
from pathlib import Path
from time import monotonic

from verify import check

MOD = 256
TOTAL = 40_497_138_011


def receipt(root, index):
    stem = f"part-{index:03}"
    log = (root / f"{stem}.log").read_text().splitlines()
    pending = (root / f"{stem}.g6").read_text().splitlines()
    check(f"./hunt 28 3 s o g m {index} {MOD} " in log, "wrong invocation")
    check("Splitlevel is 22" in log, "split level")
    lines = [line for line in log if line.startswith("n=")]
    check(len(lines) == 1, ("missing summary", stem))
    match = re.fullmatch(
        r"n=28 total=(\d+) checked_witness=(\d+) prism=(\d+) remaining=(\d+)", lines[0]
    )
    check(match is not None, ("invalid summary", stem))
    n, good, bad, other = map(int, match.groups())
    check(n > 0 and n == good + bad + other and other == len(pending), ("counts", stem))
    check(
        f"All done, {n} graphs generated with 28 vertices." in log,
        ("generator total", stem),
    )
    check(not pending, ("classify emitted graph6 cases", stem, len(pending)))
    return n, good, bad


def run(root, worker):
    exe = root / "hunt"
    digest = hashlib.sha256(exe.read_bytes()).hexdigest()
    print("executable", digest, flush=True)
    for index in range(worker, MOD, 2):
        stem = f"part-{index:03}"
        done = root / f"{stem}.log"
        if not done.exists():
            begin = monotonic()
            out = root / f"{stem}.g6"
            log = root / f"{stem}.running"
            # Interrupted and unclassified work stays in separate files.
            with out.open("xb") as f, log.open("xb") as err:
                subprocess.run(
                    ["./hunt", "28", "3", "s", "o", "g", "m", str(index), str(MOD)],
                    cwd=root,
                    stdout=f,
                    stderr=err,
                    check=True,
                )
            log.rename(done)
            print(stem, round(monotonic() - begin, 3), "seconds", flush=True)
        print(stem, receipt(root, index), flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument(
        "--worker",
        type=int,
        choices=(0, 1),
        help="generate the given parity of residues",
    )
    parser.add_argument(
        "--partial", action="store_true", help="summarize the finished residues only"
    )
    args = parser.parse_args()
    root = args.directory.resolve()
    if args.worker is not None:
        run(root, args.worker)
        return
    n = good = bad = m = 0
    for i in range(MOD):
        if args.partial and not (root / f"part-{i:03}.log").exists():
            continue
        row = receipt(root, i)
        print(i, *row, sep="\t")
        n += row[0]
        good += row[1]
        bad += row[2]
        m += 1
    if not args.partial:
        check(m == MOD and n == TOTAL, ("order 28", m, n))
    print(
        f"{m} of {MOD} output files, {n:,} graphs, {good:,} checked witnesses, {bad:,} prism obstructions"
    )


if __name__ == "__main__":
    main()
