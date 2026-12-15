#!/usr/bin/env python3
"""Exhaustive negative check for eliminating candidates in score order."""
from functools import lru_cache
from itertools import permutations

from verify import labelled_scores, landau


def solve(scores):
    """Place each candidate at one remaining minimum and one maximum.

    A tuple of the unused ranks in each ballot is a complete state. The
    sorted triple of columns identifies states up to voter relabelling.
    """
    n = len(scores)
    if not landau(scores):
        raise ValueError("use nondecreasing score order")
    ranks = tuple(range(n))

    @lru_cache(None)
    def visit(columns):
        i = n-len(columns[0])
        if i == n:
            return ()
        for x, y, z in permutations(range(3)):
            low, high, free = columns[x], columns[y], columns[z]
            t = scores[i]+n-1-low[0]-high[-1]
            if t not in free:
                continue
            new = [None]*3
            new[x] = low[1:]
            new[y] = high[:-1]
            new[z] = tuple(value for value in free if value != t)
            order = sorted(range(3), key=new.__getitem__)
            rest = visit(tuple(new[v] for v in order))
            if rest is not None:
                triple = [0]*3
                triple[x], triple[y], triple[z] = low[0], high[-1], t
                return (tuple(triple),)+tuple(tuple(row[order.index(j)] for j in range(3))
                                              for row in rest)
        return None

    result = visit((ranks, ranks, ranks))
    count = visit.cache_info().misses
    visit.cache_clear()
    if result is None:
        return None, count
    for i, row in enumerate(result):
        remaining = list(zip(*result[i:]))
        if (all(x != min(col) for x, col in zip(row, remaining)) or
                all(x != max(col) for x, col in zip(row, remaining))):
            raise ArithmeticError("opposite-end condition")
    votes = [[i+1 for i in sorted(ranks, key=lambda x: result[x][r], reverse=True)]
             for r in range(3)]
    if labelled_scores(votes) != scores:
        raise ArithmeticError("wrong labelled scores")
    return votes, count


def example(d, strict):
    n = len(d)
    if all(sum(d[:k]) > k*(k-1)//2 for k in range(1,n)) != strict:
        raise ArithmeticError("proper slack")
    v, count = solve(d)
    if v is not None:
        raise ArithmeticError("purported obstruction has a solution")
    print(f"PASS n={n}, no low-to-high opposite-end elimination, {count} distinct states")
    dual = tuple(n-1-x for x in reversed(d))
    other, states = solve(dual)
    w = [[n+1-i for i in reversed(row)] for row in other]
    if labelled_scores(w) != d:
        raise ArithmeticError("invalid dual witness")
    print(f"PASS high-to-low elimination gives a checked unit profile, {states} states")


def main():
    example((6,)*12+(11,)*3+(15,), False)
    example((8,)*15+(12,)+(13,)*3, True)


if __name__ == '__main__':
    main()
