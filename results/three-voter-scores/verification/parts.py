#!/usr/bin/env python3
"""Verify one order in resumable pieces. Completion requires all strict lists."""
import argparse
import os
from pathlib import Path
import subprocess
from receipts import count


def check(n, program, path, batch):
    total = count(n, False, False)
    strict = count(n, True, False)
    symmetric = count(n, True, True)
    direct = duals = fixed = nodes = largest = 0
    digest = 'cbf29ce484222325'

    def process(line):
        nonlocal direct, duals, fixed, nodes, largest, digest
        tag, *items = line.split()
        record = dict(s.split('=') for s in items)
        case, reflected, length = (int(record[s]) for s in ('profiles', 'reflected', 'length'))
        if (tag != 'PART' or int(record['m']) != n or int(record['first']) != direct+duals
                or record['initial'] != digest or min(case, reflected) < 0
                or case+reflected != length or not 1 <= length <= strict-direct-duals):
            raise ArithmeticError("invalid or discontinuous interval")
        direct += case
        duals += reflected
        fixed += int(record['fixed'])
        nodes += int(record['nodes'])
        largest = max(largest, int(record['max']))
        digest = record['digest']

    if path.exists():
        with path.open() as old:
            for line in old:
                if not line.endswith('\n'):
                    raise ArithmeticError("incomplete final checkpoint")
                process(line)
    while direct+duals < strict:
        start = direct+duals
        length = min(batch, strict-start)
        line = subprocess.check_output([str(program.resolve()),str(n),str(start),
                                        str(length),digest], text=True)
        process(line)
        with path.open('a') as out:
            out.write(line)
            out.flush()
            os.fsync(out.fileno())
    if direct+duals != strict or fixed != symmetric or direct-duals != symmetric:
        raise ArithmeticError('final counts disagree with independent enumeration')
    print(f"PASS m={n} profiles={direct} reflected={duals} tight={total-strict} "
          f"nodes={nodes} max={largest} digest={digest}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, choices=range(1,26))
    parser.add_argument('program', type=Path)
    parser.add_argument('path', type=Path)
    parser.add_argument('--batch', type=int, default=50000000)
    args = parser.parse_args()
    if args.batch < 1:
        parser.error('positive batch size required')
    check(args.n, args.program, args.path, args.batch)
