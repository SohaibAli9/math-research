#!/usr/bin/env python3
"""Independent verifier for Correia's Zenodo v1 certificate. Read JSON only."""

import argparse
import hashlib
import json
import tarfile
from collections import Counter
from functools import cache
from math import prod
from pathlib import Path

from verify import analyze, check, height, isomorphism, node, regular, validate

DIGEST = "2a99a56eca49bb9fafb87038a499888ad00eb50e8528004e4af7c778588097f6"


@cache
def primes(n):
    return frozenset(i for i in range(2, n + 1)
                     if n % i == 0 and not any(i % j == 0 for j in range(2, i)))


def tuples(limit, prefix=()):
    yield prefix
    for i in range(2, limit + 1):
        if not prefix or primes(i) <= primes(prefix[-1]):
            yield from tuples(limit // i, prefix + (i,))


def candidates(limit):
    """Enumerate multisets of admissible branches by leaf budget."""
    types = sorted((prod(b), b) for b in tuples(limit - 1))

    def search(first, remaining, taken):
        if len(taken) >= 2 and any(len(b) >= 2 for b in taken):
            yield tuple(sorted(taken))
        for index in range(first, len(types)):
            cost, branch = types[index]
            if cost > remaining:
                break
            yield from search(index, remaining - cost, taken + (branch,))

    yield from search(0, limit, ())


def excluded(bs):
    for i, b in enumerate(bs):
        if len(b) >= 2 and primes(b[1]) - primes(prod(prod(c) for j, c in enumerate(bs) if i != j)):
            return "support"
    deep = [b for b in bs if len(b) >= 2]
    if len(deep) == 1 and len(deep[0]) == 2 and deep[0][0] == 2 and deep[0][1] > 2:
        return "two-block"
    return None


def canonical(obj):
    return node(canonical(x) for x in obj)


def getpairs(path):
    check(hashlib.sha256(path.read_bytes()).hexdigest() == DIGEST, "wrong archive")
    with tarfile.open(path, "r:gz") as tg:
        for n in range(1, 16):
            if n <= 13:
                raw = json.load(tg.extractfile(f"data/order-{n:02d}.json"))
                for item in raw["trees"]:
                    shape = canonical(item["shape"])
                    if height(shape) >= 3:
                        yield n, shape, [w["table"] for w in item["witnesses"]]
            else:
                for item in json.load(tg.extractfile(f"data/extension-{n}.json")):
                    if "witnesses" in item:
                        yield n, node(regular(*b) for b in item["branches"]), item["witnesses"]


def replay(path):
    counts, expected = Counter(), set()
    for bs in candidates(15):
        reason = excluded(bs)
        counts[reason] += 1
        if reason is None:
            expected.add((sum(map(prod, bs)), node(regular(*b) for b in bs)))
    check(counts == {"support": 137, "two-block": 26, None: 275}, counts)
    check(len(expected) == 275)
    for n, tree, pair in getpairs(path):
        expected.remove((n, tree))
        a, b = map(validate, pair)
        check(len(a) == len(b) == n)
        check(analyze(a) == analyze(b) == (tree, True), n, tree)
        check(isomorphism(a, b) is None, n, tree)
    check(not expected)
    print("PASS Correia through 15: 438 candidates, 137 support, 26 two-block, 275 pairs (550 tables)")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    replay(parser.parse_args().archive)
