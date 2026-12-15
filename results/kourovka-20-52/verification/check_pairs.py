#!/usr/bin/env python3
"""Compare the C++ segmented sieve with direct enumeration on a smaller range."""
from collections import Counter
from math import isqrt
from pathlib import Path
import re
import subprocess
import sys


def primes(n):
    flags = bytearray(b'\x01')*(n+1)
    flags[0:2] = b'\x00\x00'
    for i in range(2, isqrt(n)+1):
        if flags[i]:
            flags[i*i::i] = bytes((n-i*i)//i+1)
    return flags


def direct(n):
    upper = min(40_000_000, max(8192, n*53))
    flags = primes(upper)
    basis = [p for p in range(3, isqrt(n*8192)+1, 2) if flags[p]]
    choices = [p for p in range(3, 8192, 2) if flags[p]]
    totals = Counter()
    first = {}
    for t in range(5, n+1, 2):
        if t % 3 == 0:
            continue
        for p in choices:
            if p >= t:
                raise AssertionError(t)
            q = p*(t-p)+1
            if q <= upper:
                good = flags[q]
            else:
                good = True
                for d in basis:
                    if d*d > q:
                        break
                    if q % d == 0:
                        good = False
                        break
            if good:
                totals[p] += 1
                first.setdefault(p, t)
                break
        else:
            raise AssertionError(t)
    return totals, first


def check(path, n):
    counts, first = direct(n)
    out = subprocess.check_output([path, str(n)], text=True)
    left = counts.total()
    last = 0
    for line in out.splitlines():
        if line.startswith('p '):
            p, add, rem = map(int, re.findall('[0-9]+', line))
            if counts[p] != add or left-add != rem:
                raise AssertionError((line, counts[p], left))
            left = rem
            last = p
        elif line.startswith('tail '):
            tail, largest, arg = map(int, re.findall('[0-9]+', line))
            if tail != left or largest != max(counts) or arg != (first[largest] if tail else 0):
                raise AssertionError((line, left, last, max(counts)))
        elif not (line.startswith('PASS ') and f'targets {counts.total()} unresolved 0' in line):
            raise AssertionError(line)
    print(f'PASS dense prime table and trial division to {n}, {counts.total()} targets, max p {max(counts)}')


def limiting_pair():
    def prime(n):
        return n > 1 and (n == 2 or (n % 2 == 1 and
            all(n % d for d in range(3, isqrt(n)+1, 2))))

    t = 7784282725
    p = next(p for p in range(3, 3434, 2) if prime(p) and prime(1+p*(t-p)))
    q = 1+p*(t-p)
    if (p, q, p*q) != (3433, 26723430809437, 91741537968797221):
        raise AssertionError((t, p, q))
    print('PASS least prime complement by direct trial division', t, p, q)


if __name__ == '__main__':
    executable = str(Path(sys.argv[1]).resolve())
    limiting_pair()
    for test in (5, 6, 9, 127, 128, 5999, 6001, 6005, 1000001, 2097151, 2097257, 4200017):
        check(executable, test)
