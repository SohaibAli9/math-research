#!/usr/bin/env python3
"""Certify a triangular factor matrix using stream.cpp and python-flint."""
from argparse import ArgumentParser
from array import array
from fractions import Fraction
from hashlib import blake2b
from math import factorial
from pathlib import Path
from struct import Struct
from subprocess import Popen, PIPE
from time import monotonic

from flint import ctx, fmpz_poly

from verify import TREE_COUNTS, parse, record_counts, require
from factors import combine

ctx.threads = 1


def decode(x):
    return parse(bin(x)[2:].replace("1", "(").replace("0", ")"))


def key(factor):
    # Higher degree first. Prefer t+j with larger j among linear factors.
    # Among other factors, prefer the lexicographically least low-first tuple.
    degree = factor.degree()
    if degree == 1:
        return degree, tuple(map(int, factor.coeffs()))
    return degree, tuple(-int(x) for x in factor.coeffs())


def factor_column(code, counts):
    polynomial = fmpz_poly([0, *counts])
    content, factors = polynomial.factor()
    recomposed = fmpz_poly([content])
    for h, e in factors:
        recomposed *= h ** e
    require(recomposed == polynomial, code)
    column = {key(h): int(e) for h, e in factors}
    lead = max(column)
    if lead[0] <= 8:
        return 0, column
    digest = int.from_bytes(blake2b(repr(lead).encode("ascii"),
                                    digest_size=8).digest(), "little")
    require(digest, ("zero digest", code))
    return digest, None


def columns(binary, n, cache):
    """Checkpoints are optional. A fresh audit should use the default, no cache."""
    record = Struct(f"={n+1}Q")
    with Popen([str(binary), str(n), "only"], stdout=PIPE, bufsize=1 << 20) as p:
        stream = p.stdout
        chunk = 25000
        tag = Path(__file__).read_bytes()
        for start in range(0, TREE_COUNTS[n], chunk):
            length = min(chunk, TREE_COUNTS[n] - start)
            raw = stream.read(record.size * length)
            require(len(raw) == record.size * length, (n, start))
            path = cache / f"order-{n}-{start}.bin" if cache else None
            saved = None
            if path and path.exists():
                block = path.read_bytes()
                require(len(block) == 32 + 8 * length and
                        block[:32] == blake2b(tag + raw + block[32:], digest_size=32).digest(),
                        ("invalid checkpoint", path))
                saved = array("Q")
                saved.frombytes(block[32:])
            result = array("Q")
            for j, (code, *counts) in enumerate(record.iter_unpack(raw)):
                require(code.bit_length() == 2*n, code)
                require(sum(counts) == factorial(n) and counts[0] == factorial(n-1), code)
                if saved and saved[j]:
                    digest, column = saved[j], None
                else:
                    digest, column = factor_column(code, counts)
                result.append(digest)
                yield code, counts, digest, column
            if path and saved is None:
                payload = result.tobytes()
                tmp = path.with_suffix(".new")
                tmp.write_bytes(blake2b(tag + raw + payload, digest_size=32).digest()
                                + payload)
                tmp.replace(path)
        require(not stream.read(1) and p.wait() == 0, "C++ generator")


def insert(table, value):
    """Only certify distinctness. A digest collision also triggers failure."""
    mask = len(table) - 1
    pos = value & mask
    while table[pos]:
        if table[pos] == value:
            return False
        pos = (pos + 1) & mask
    table[pos] = value
    return True


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--through", default=15, type=int)
    parser.add_argument("--checkpoints", type=Path, help="optional resumable local data folder")
    args = parser.parse_args()
    if args.checkpoints:
        args.checkpoints.mkdir(parents=True, exist_ok=True)
    require(1 <= args.through <= 20, args.through)
    expected = sum(TREE_COUNTS[:args.through + 1])
    table = array("Q", [0]) * (1 << (expected * 3 // 2).bit_length())
    start = monotonic()
    seen = [0] * (args.through + 1)
    small = set()
    failures = steps = 0
    low = {}
    i = 0
    for size in range(1, args.through + 1):
        n = size
        for code, counts, digest, column in columns(args.binary.resolve(), n, args.checkpoints):
            i += 1
            seen[n] += 1
            if n <= 10:
                f = decode(code)
                require(f not in small and len(f) == 1 and
                        (0, *counts) == record_counts(f), (n, code))
                small.add(f)
            if digest:
                if not insert(table, digest):
                    failures += 1
                    print("REPEATED PIVOT OR DIGEST", code, digest, flush=True)
            else:
                relation = {code: 1}
                while column:
                    lead = max(column)
                    if lead not in low:
                        low[lead] = column, relation
                        break
                    steps += 1
                    prev, witness = low[lead]
                    ratio = Fraction(column[lead], prev[lead])
                    column = combine(column, prev, ratio)
                    relation = combine(relation, witness, ratio)
                else:
                    print("DEPENDENCE", relation, flush=True)
                    failures += 1
            if i % 100000 == 0:
                print(f"processed={i} elapsed={monotonic() - start:.1f}s", flush=True)
        require(seen[size] == TREE_COUNTS[size], size)
        print(f"order={size} cumulative={i} low_rank={len(low)} "
              f"eliminations={steps} unresolved={failures}", flush=True)
    require(failures == 0, "pivot collisions require separate elimination")
    require(tuple(seen) == TREE_COUNTS[:args.through + 1], seen)
    print(f"PASS {expected} distinct pivots after elimination through order {args.through}")
    print(f"PASS full column rank, arbitrary multiplicities, checked {len(small)} "
          "small polynomials independently")


if __name__ == "__main__":
    main()
