#!/usr/bin/env python3
"""Compare the C++ receipts against an independent prefix-slack count."""

import sys
from functools import lru_cache
from pathlib import Path


def count(n, strict, selfdual):
    # For self-duality only the lower half is free. The middle entry is
    # fixed when n is odd, and the remaining prefix slacks are reflected.
    length = n//2 if selfdual else n
    max_entry = (n-1)//2 if selfdual else n-1

    @lru_cache(maxsize=None)
    def visit(i, previous, slack):
        if i == length:
            return int(selfdual or slack == 0)
        answer = 0
        for d in range(previous, max_entry+1):
            after = slack + d - i
            if after >= int(strict and i+1 < n):
                answer += visit(i+1, d, after)
        return answer

    answer = visit(0, 0, 0)
    visit.cache_clear()
    return answer


def check(lines):
    direct = reduced = covered = 0
    for m, line in enumerate(lines, 1):
        tag, *items = line.split()
        record = dict(i.split('=') for i in items)
        if tag != 'PASS' or int(record['m']) != m:
            raise ValueError(f"gap in orders at {m}")
        total = count(m, False, False)
        strict = count(m, True, False)
        fixed = count(m, True, True)
        if (strict-fixed) % 2:
            raise ValueError("duality count")
        expected = ((strict+fixed)//2, (strict-fixed)//2, total-strict)
        actual = tuple(int(record[key]) for key in ('profiles', 'reflected', 'tight'))
        if expected != actual:
            raise ValueError(f"size {m} expected {expected}, received {actual}")
        direct += actual[0]
        reduced += actual[1]+actual[2]
        covered += total
    if covered == 0:
        raise ValueError("empty receipt")
    print(f"PASS independently counted orders 1..{m}, "
          f"{direct} direct + {reduced} reduced = {covered}")


if __name__ == '__main__':
    source = sys.argv[1] if len(sys.argv) > 1 else Path(__file__).with_name('reduced.txt')
    with open(source) as stream:
        check(stream)
