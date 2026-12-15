#!/usr/bin/env python3
"""Check all orders in the range separately at high and low Landau slack."""
import argparse
from functools import lru_cache
import os
from pathlib import Path
import subprocess

from receipts import count


def high(n, T, selfdual):
    """Count strict lists whose maximum slack exceeds T by step recurrence."""
    stop = n//2 if selfdual else n
    largest = (n-1)//2 if selfdual else n-1

    @lru_cache(None)
    def visit(i, last, h, found):
        if i == stop:
            return int(found and (selfdual or h == 0))
        ans = 0
        for e in range(last-1, largest-i+1):
            if h+e < (i+1 < n):
                continue
            ans += visit(i+1, e, h+e, found or h+e > T)
        return ans

    result = visit(0, 0, 0, False)
    visit.cache_clear()
    return result


def fields(line, tag):
    title, *items = line.split()
    if tag != title:
        raise ArithmeticError("wrong record type")
    return dict(item.split('=') for item in items)


def categories(n, T):
    total = count(n, False, False)
    strict = count(n, True, False)
    big = high(n, T, False)
    fixed = high(n, T, True)
    if fixed > big or (big-fixed) % 2:
        raise ArithmeticError("inconsistent reflections")
    return ((big+fixed)//2, (big-fixed)//2, strict-big, total-strict)


def run(n, T, binary, file, batch):
    expected = categories(n, T)
    projected, reversed_count, fixed, nodes, most = 0, 0, 0, 0, 0
    digest = 'cbf29ce484222325'
    big = sum(expected[:2])

    def add(line):
        nonlocal projected, reversed_count, fixed, nodes, most, digest
        rec = fields(line, 'RANGE')
        index = projected+reversed_count
        length, direct, rev = (int(rec[k]) for k in ('length', 'profiles', 'reflected'))
        if (int(rec['m']) != n or int(rec['bound']) != T or int(rec['high']) != big or
                int(rec['first']) != index or rec['initial'] != digest or
                min(direct, rev) < 0 or direct+rev != length or not 1 <= length <= big-index):
            raise ArithmeticError("invalid or discontinuous interval")
        projected += direct
        reversed_count += rev
        fixed += int(rec['fixed'])
        nodes += int(rec['nodes'])
        most = max(most, int(rec['max']))
        digest = rec['digest']

    if file.exists():
        with file.open() as old:
            for line in old:
                if not line.endswith('\n'):
                    raise ArithmeticError("incomplete record")
                add(line)
    while projected+reversed_count < big:
        start = projected+reversed_count
        length = min(batch, big-start)
        line = subprocess.check_output([str(binary.resolve()), str(n), str(T), str(start),
                                        str(length), digest], text=True)
        add(line)
        with file.open('a') as out:
            out.write(line)
            out.flush()
            os.fsync(out.fileno())
    if (projected, reversed_count) != expected[:2] or projected-reversed_count != fixed:
        raise ArithmeticError("bad final counts")
    print(f"PASS m={n} bound={T} profiles={projected} reflected={reversed_count} "
          f"bounded={expected[2]} tight={expected[3]} nodes={nodes} max={most} digest={digest}")


def audit(txt):
    here = Path(__file__).parent
    height = int(fields((here/'slack.txt').read_text(), 'PASS')['slack'])
    first = len((here/'reduced.txt').read_text().splitlines())+1
    total = 0
    for i, line in enumerate(txt.splitlines(), first):
        rec = fields(line, 'PASS')
        T = int(rec['bound'])
        if T > height or i != int(rec['m']):
            raise ArithmeticError("missing premise or gap in orders")
        got = tuple(int(rec[k]) for k in ('profiles', 'reflected', 'bounded', 'tight'))
        if categories(i, T) != got:
            raise ArithmeticError("count mismatch")
        total += sum(got)
    if not total:
        raise ArithmeticError("empty record")
    print(f"PASS independently counted orders {first}..{i}, {total} additional score lists")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int, nargs='?', choices=range(1,32))
    parser.add_argument('binary', type=Path, nargs='?')
    parser.add_argument('checkpoint', type=Path, nargs='?')
    parser.add_argument('--bound', type=int, default=36)
    parser.add_argument('--batch', type=int, default=25000000)
    parser.add_argument('--audit', type=Path)
    args = parser.parse_args()
    if args.n is None:
        audit((args.audit or Path(__file__).with_name('crest.txt')).read_text())
    elif not args.binary or not args.checkpoint or args.batch < 1 or args.bound < 0:
        parser.error('specify the order, binary, checkpoint and valid positive batch size')
    else:
        run(args.n, args.bound, args.binary, args.checkpoint, args.batch)
