#!/usr/bin/env python3
"""Stream the undecided prefix classes in a six-position finite reduction."""
from argparse import ArgumentParser
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
import time

from finite import groups, heads, orders, H
from marked import opposed
from search import sequences


def main(n, r, output):
    if not (2*r <= n and r in (5, 6) and n-r <= 27):
        raise ValueError("use width five or six and premise through at most 27")
    digest = hashlib.sha256()
    stats = Counter()
    for m in range(2, max((n-r)//3, (n-r-2)//2)+1):
        for d in sequences(m):
            for k in range(1, m):
                opposed(d, k)
                stats['opposed'] += 1
    stats['words'] = len(orders(r))
    count = len(heads(n, r))
    start = time.process_time()
    with output.open('wb') as out:
        for i in range(0, count, 50):
            for prefixes, args in groups(n, r, stats, True, (i, min(count, i+50))):
                m, tail, h, cap = args
                for d in prefixes:
                    if H(d)[-1] != h or len(d)+m != n or len(tail) != r-1:
                        raise ArithmeticError("wrong prefix class")
                    row = (json.dumps([d, tail, h, cap], separators=(',',':'))+'\n').encode('ascii')
                    out.write(row)
                    digest.update(row)
                    stats['classes'] += 1
            out.flush()
            print(min(count, i+50), count, round(time.process_time()-start, 1),
                  dict(stats), file=sys.stderr, flush=True)
    print(f"EXPORTED m={n}, X-ray premise through {n-r}, {dict(stats)}")
    print(f"SHA256 {digest.hexdigest()}")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("width", type=int)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    main(args.n, args.width, args.output)
