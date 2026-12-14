"""Only anchor sets with no tight triple can survive a strict improvement."""

from itertools import combinations

import local
from overlap import P, check


def main():
    if not __debug__:
        raise RuntimeError("Assertions required")
    local.solve(16)
    edges = set()
    for i, j, k in combinations(range(16), 3):
        x, y, _ = P[i]
        u, v, _ = P[j]
        a, b, _ = P[k]
        area = abs((x - a) * (v - b) - (u - a) * (y - b))
        assert area >= 42
        if area == 42:
            edges.add((i, j, k))
    assert len(edges) == 64
    for keep in (8, 7):
        choices = [
            ids
            for ids in combinations(range(16), keep)
            if edges.isdisjoint(combinations(ids, 3))
        ]
        print(keep, len(choices), flush=True)
        for ids in choices:
            print(ids, *check(ids), flush=True)


if __name__ == "__main__":
    main()
