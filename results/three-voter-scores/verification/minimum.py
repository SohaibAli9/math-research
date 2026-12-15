#!/usr/bin/env python3
"""Positive certificates for the minimum-upsets strengthening in smaller sizes.

Zeros do not affect the order constraints. Within each consecutive run of
sources or of sinks, labels may be permuted. Only the resulting sorted runs
are retained as cache keys. Every output is checked on the original labels.
"""

import argparse
from functools import lru_cache
from itertools import groupby

from paths import ballots_from_intervals
from search import COUNTS, sequences
from verify import labelled_scores


def signature(d):
    entries = ((x-i, i) for i, x in enumerate(d) if x != i)
    runs, labels = [], []
    for _, run in groupby(entries, key=lambda a: a[0] > 0):
        batch = sorted(run, key=lambda a: -abs(a[0]))
        runs.append(tuple(x for x, _ in batch))
        labels.extend(i for _, i in batch)
    return tuple(runs), labels


@lru_cache(maxsize=50000)
def diagram(runs):
    e = sum(runs, ())
    sources = tuple(i for i, x in enumerate(e) if x > 0)
    sinks = tuple(i for i, x in enumerate(e) if x < 0)
    width = len(sinks)
    rows, order = [], []

    def next_row(pending, active, remaining, left, stop):
        # Active entries record the degree and latest source of each
        # unfinished column in [left, stop).
        if not pending:
            if stop < width:
                return False
            last = len(order)
            if close(active, remaining) == () and len(order) == width:
                return True
            del order[last:]
            return False
        for j, src in enumerate(pending):
            if j and src == pending[j-1]+1 and e[src] == e[src-1]:
                continue
            size = e[src]
            for start in range(max(left, stop-size), min(stop, width-size)+1):
                old = len(order)
                avail = close(active[:start-left], remaining)
                if avail is not None:
                    new = tuple((degree+1, max(latest, src)) for degree, latest in active[start-left:])
                    new += ((1, src),) * (start+size-stop)
                    rest = pending[:j] + pending[j+1:]
                    rows.append((start, start+size-1, src))
                    if next_row(rest, new, avail, start, start+size):
                        return True
                    rows.pop()
                del order[old:]
        return False

    def close(columns, available):
        for degree, last in columns:
            for j, sink in enumerate(available):
                if sink > last and -e[sink] == degree:
                    order.append(sink)
                    available = available[:j]+available[j+1:]
                    break
            else:
                return None
        return available

    if next_row(sources, (), sinks, 0, 0):
        return tuple(order), tuple(rows)
    return None


def construct(d):
    sig, labels = signature(d)
    layout = diagram(sig)
    if layout is None:
        return None
    cols, intervals = layout
    sinks = [labels[i] for i in cols]
    rows = [(l, r, labels[s]) for l, r, s in intervals]
    # Check the particular certificate, including every chronological edge
    # and all counts. Search completeness is unnecessary for positive cases.
    if any(i >= sinks[j] for l, r, i in rows for j in range(l, r+1)):
        raise ArithmeticError("wrong edge direction")
    if sum(r-l+1 for l, r, _ in rows) != sum(max(0, x-i) for i, x in enumerate(d)):
        raise ArithmeticError("wrong upset count")
    result = ballots_from_intervals(len(d), sinks, rows)
    if labelled_scores(result) != tuple(d):
        raise ArithmeticError(f"wrong labelled scores {d}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", default=15, type=int, choices=range(1, 17))
    args = parser.parse_args()
    from obstruction import counterparts
    exceptions = dict(counterparts())
    for m in range(1, args.through+1):
        checked = special = 0
        for d in sequences(m):
            if d in exceptions:
                special += 1
                continue
            if construct(d) is None:
                raise RuntimeError(f"no minimum-upset certificate at {d}")
            checked += 1
        if checked+special != COUNTS[m] or special != (6 if m == 16 else 0):
            raise ArithmeticError("wrong sequence count")
        print(f"PASS m={m:2d} lower bound attained {checked}, excess-one profiles {special}", flush=True)


if __name__ == '__main__':
    main()
