#!/usr/bin/env python3
"""Replay and count the six-position extension's unresolved prefix classes."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from hashlib import sha256
import json
from pathlib import Path

from finite import H
from verify import landau


@lru_cache(maxsize=30000)
def options(n, r, k, Y, height, cap, bound, hit):
    """Count allowed endings groupwise. Optionally require slack above a bound."""
    m = n-k
    initial = H(Y)

    @lru_cache(None)
    def finish(i, last, slack, above):
        if i == m:
            return int(slack == height and above)
        # Sorted positions with enough remaining sum and slack at least height.
        high = min(cap, ((m-i)*(m+i-1)//2+height-slack)//(m-i))
        low = max(last, i+height-slack)
        total = 0
        for d in range(low, high+1):
            after = slack+d-i
            total += finish(i+1, d, after, above or after>bound)
        return total

    answer = finish(r-1, Y[-1], initial[-1], hit or max(initial)>bound) if Y[-1] <= cap else 0
    finish.cache_clear()
    return answer


def run(n, r, source, bound, export):
    counts = Counter()
    digest = sha256()
    out = sha256()
    length = Counter()
    with source.open('rb') as f:
        for record in f:
            if not record.endswith(b'\n'):
                raise ArithmeticError("truncated class")
            digest.update(record)
            lo, yy, height, cap = json.loads(record)
            D, Y = tuple(lo), tuple(yy)
            slacks = H(D)
            k = len(D)
            if slacks[-1] != height or len(Y) != r-1 or not r <= k <= n-r:
                raise ArithmeticError("invalid prefix")
            cap = min(cap, n-1-D[-1])
            counts['classes'] += 1
            total = options(n,r,k,Y,height,cap,bound,True)
            big = options(n,r,k,Y,height,cap,bound,max(slacks)>bound)
            if not 0 <= big <= total:
                raise ArithmeticError("inconsistent counts")
            counts['records'] += total
            counts['bounded'] += total-big
            counts['direct'] += big
            length[k] += big
            if export and big:
                from finite import arms
                found = 0
                for other in arms(n-k,Y,height,cap):
                    if max(max(slacks), max(H(other))) <= bound:
                        continue
                    d = D+tuple(n-1-x for x in reversed(other))
                    if not landau(d):
                        raise ArithmeticError("invalid residual")
                    row = bytes(d)
                    export.write(row)
                    out.update(row)
                    counts['exported'] += 1
                    found += 1
                if found != big:
                    raise ArithmeticError('class count mismatch')
    if export and counts['exported'] != counts['direct']:
        raise ArithmeticError("emitted record count mismatch")
    print(f"COUNTED m={n}, bound={bound}, classes SHA256 {digest.hexdigest()}")
    print(dict(counts), dict(length))
    if export:
        print(f"SHA256 {out.hexdigest()}")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('width', type=int)
    parser.add_argument('source',type=Path)
    parser.add_argument('--bound', type=int, default=36)
    parser.add_argument('--write',type=Path)
    args = parser.parse_args()
    if args.write:
        with args.write.open('wb') as stream:
            run(args.n, args.width, args.source, args.bound, stream)
    else:
        run(args.n, args.width, args.source, args.bound, None)
