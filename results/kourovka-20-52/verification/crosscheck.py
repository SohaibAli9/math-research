#!/usr/bin/env python3
"""Read the optional GAP crosscheck.g stream and attack the sieve on known groups."""
from collections import Counter
import json
import sys

from verify import arrows, counts, factors, lift, passes_graph, require, sylow_counts
from math import gcd


def check(stream):
    per_order = Counter()
    pairs = None
    tests = Counter()
    for line in stream:
        row = json.loads(line)
        if row[0] == 0:
            pairs = row[1]
            continue
        n, i, k, normal, kernels = row
        per_order[n] += 1
        require(i == per_order[n] and k in counts(n), (n, i, k))
        graph = arrows(n, k)
        if gcd(n, k) == 1:
            require(passes_graph(n, k, graph), row)
            tests['coprime'] += 1
        for p, e in factors(n).items():
            if p not in normal:
                require(any(source == p for source, _ in graph), (row, graph))
                tests['nonnormal'] += 1
            elif e <= 2:
                require(k in sylow_counts(n, p), (row, graph))
                tests['small'] += 1
        for d, c in kernels:
            require(k in lift(n, d, c), (row, d, c))
            tests['cyclic'] += 1
    require(pairs is not None and pairs > 0, 'missing GAP completion record')
    require(per_order[729] == 504, 'incomplete order 729')
    print(f'PASS {per_order.total()} small groups of {len(per_order)} odd orders')
    print(f"PASS {tests['nonnormal']} nonnormal Sylow tests and {tests['small']} normal small Sylow tests")
    print(f"PASS {tests['coprime']} coprime tests and {tests['cyclic']} cyclic quotient triples")
    print(f'PASS {pairs} actual pairs of kernels for order 729 after GAP prefilters')


if __name__ == '__main__':
    check(sys.stdin)
