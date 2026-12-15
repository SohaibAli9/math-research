#!/usr/bin/env python3
"""Check an exact 25 versus 26 obstruction to the minimum-upsets approach."""

from itertools import combinations
from verify import landau, labelled_scores

TARGET = (5, 6) + (7,) * 8 + (8,) + (9,) * 5
ROWS = (5, 5, 5, 4, 3, 2, 1)
COLS = (1, 2, 2, 2, 3, 4, 5, 6)

# Labels here (only) are zero based. Each row lists the stronger opponents
# beaten by that row. Every other game follows the transitive order.
PLAIN = ((15, 14, 13, 12, 9), (15, 14, 13, 10, 11), (15, 14, 12, 13, 8),
         (15, 14, 9, 10), (15, 11, 12), (13, 14), (15,))
# Ballots in the checker's conventional one-based labels, highest first.
UNIT = (tuple(range(16, 0, -1)),
        (8, 7, 6, 12, 9, 3, 2, 11, 1, 13, 4, 14, 5, 15, 10, 16),
        (5, 4, 1, 10, 2, 3, 16, 15, 14, 13, 11, 6, 9, 7, 12, 8))


def diagrams(rest, width, left=0, stop=0, heights=None):
    """Enumerate every monotone interval diagram with no unused column.

    Endpoints are half-open. The next interval has to meet or abut the
    columns covered so far, as no later left endpoint could fill a gap.
    """
    if heights is None:
        heights = (0,) * width
    if not rest:
        if stop == width:
            yield tuple(sorted(heights))
        return
    for i, size in enumerate(rest):
        if i and size == rest[i-1]:
            continue
        for start in range(max(left, stop-size), min(stop, width-size)+1):
            new = tuple(h + int(start <= j < start+size) for j, h in enumerate(heights))
            yield from diagrams(rest[:i]+rest[i+1:], width, start, start+size, new)


def counterparts():
    """All three orders of this signature and their tournament duals."""
    from paths import dual
    base = tuple(x-i for i, x in enumerate(TARGET))
    for last in range(13, 16):
        rotations = list(range(10, last-3)) + [12, 13, 14, 15] + list(range(last-3, 12))
        # Ranks 0..9 are fixed, including one demand of two. Place the
        # remaining two demands of two before or after the 3,4,5,6 run.
        order = list(range(10)) + rotations
        if sorted(order) != list(range(16)):
            raise ArithmeticError("wrong relabelling")
        d = tuple(i+base[x] for i, x in enumerate(order))
        v = (UNIT[0],) + tuple(tuple(1+order.index(i-1) for i in row) for row in UNIT[1:])
        if not landau(d) or labelled_scores(v) != d:
            raise ArithmeticError("incorrect relabelled profile")
        for scores, ballots in ((d, v), (dual(d), tuple(
                tuple(17-x for x in reversed(row)) for row in v))):
            if labelled_scores(ballots) != scores or ballots[0] != UNIT[0]:
                raise ArithmeticError("dual mismatch")
            count = sum(sum(b.index(i) < b.index(j) for b in ballots) >= 2
                        for i, j in combinations(range(1, 17), 2))
            if count != 26:
                raise ArithmeticError("incorrect exception count")
            yield scores, ballots


def main():
    e = tuple(x-i for i, x in enumerate(TARGET))
    if (not landau(TARGET) or tuple(x for x in e if x > 0) != ROWS or
            tuple(-x for x in e if x < 0) != COLS):
        raise ArithmeticError("wrong input")
    games = {(i, j) for i, row in enumerate(PLAIN) for j in row}
    degree = [0]*16
    for i, j in combinations(range(16), 2):
        degree[i if (i, j) in games else j] += 1
    if tuple(degree) != TARGET or len(games) != sum(ROWS):
        raise ArithmeticError("ordinary witness failed")
    print(f"PASS ordinary tournament, minimum {len(games)} upsets")
    shapes = list(diagrams(ROWS, len(COLS)))
    if COLS in shapes:
        raise ArithmeticError("a diagram evades the claimed obstruction")
    if len(shapes) != 2216 or len(set(shapes)) != 50:
        raise ArithmeticError("diagram count mismatch")
    print(f"PASS {len(shapes)} interval diagrams, {len(set(shapes))} degree lists, 0 matches")

    if labelled_scores(UNIT) != TARGET or UNIT[0] != tuple(range(16, 0, -1)):
        raise ArithmeticError("unit witness failed")
    upset = sum(sum(b.index(i) < b.index(j) for b in UNIT) >= 2
                for i, j in combinations(range(1, 17), 2))
    if upset != sum(ROWS)+1:
        raise ArithmeticError("upset count mismatch")
    print(f"PASS unit profile with voter 1 in decreasing score order, minimum {upset} upsets")
    cases = dict(counterparts())
    if len(cases) != 6 or TARGET not in cases:
        raise ArithmeticError("unexpected exception family")
    print("PASS 26 upsets on all six variants")


if __name__ == '__main__':
    main()
