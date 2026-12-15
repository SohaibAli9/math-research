#!/usr/bin/env python3
"""Standalone certificate checker for three strict ballots listed from best to worst.

Run without arguments for self-tests. Pass a JSON object or a JSON-lines file
(with keys 'scores' and 'ballots') on stdin with '-' or as a file argument.
No solver, imported project code, floating point or optional dependencies.
"""

import argparse
import json
import sys
from itertools import combinations, permutations, product


def landau(scores):
    """Test sorted nonnegative integral outdegrees, including all prefix bounds."""
    if not scores:
        return False
    last = -1
    total = 0
    for k, value in enumerate(scores, 1):
        if type(value) is not int or value < 0 or value < last or value >= len(scores):
            return False
        total += value
        if total < k * (k - 1) // 2:
            return False
        last = value
    return total == len(scores) * (len(scores) - 1) // 2


def labelled_scores(ballots):
    """Count outdegrees by candidate 1,...,m. Raise ValueError on any invalidity."""
    if not isinstance(ballots, (tuple, list)) or len(ballots) != 3:
        raise ValueError("need exactly three ballots")
    if any(not isinstance(b, (tuple, list)) or not b for b in ballots):
        raise ValueError("need nonempty ballot lists")
    m = len(ballots[0])
    positions = []
    for voter, ballot in enumerate(ballots, 1):
        if (len(ballot) != m or any(type(x) is not int for x in ballot)
                or sorted(ballot) != list(range(1, m + 1))):
            raise ValueError(f"ballot {voter} is not a permutation of 1,...,{m}")
        pos = [0] * m
        for rank, x in enumerate(ballot):
            pos[x - 1] = rank
        positions.append(pos)

    degree = [0] * m
    for i, j in combinations(range(m), 2):
        votes = sum(p[i] < p[j] for p in positions)
        if votes not in (1, 2):
            raise ValueError(f"unanimous pair {i + 1}, {j + 1} ({votes} to {3 - votes})")
        degree[i if votes == 2 else j] += 1

    # Equation (3) is a cross-check only. Every pair was inspected directly.
    for i, d in enumerate(degree):
        if sum(m - p[i] for p in positions) != m + 2 + d:
            raise ArithmeticError("Borda inconsistency")
    if not landau(sorted(degree)):
        raise ArithmeticError("Landau inconsistency")
    return tuple(degree)


def verify(scores, ballots):
    if not isinstance(scores, (list, tuple)) or not landau(scores):
        raise ValueError("target fails Landau's conditions or is not sorted")
    actual = tuple(sorted(labelled_scores(ballots)))
    if actual != tuple(scores):
        raise ValueError(f"got {actual}, expected {tuple(scores)}")
    return actual


def self_test():
    good = [(0,), (0, 1), (1, 1, 1), (0, 2, 2, 2), (1, 1, 2, 2)]
    bad = [(), (0, 0), (1, 0), (-1, 2), (0, 0, 3, 3), (0, True), (0, 1.0)]
    if not all(map(landau, good)) or any(map(landau, bad)):
        raise ArithmeticError("Landau control failed")
    cycle = ((1, 2, 3), (2, 3, 1), (3, 1, 2))
    verify((1, 1, 1), cycle)
    forward = (1, 2, 3)
    backward = forward[::-1]
    transitive = (forward, forward, backward)
    if labelled_scores(transitive) != (2, 1, 0):
        raise ArithmeticError("orientation control failed")
    for ballots in [(forward,) * 3, (backward,) * 3, cycle[:2], transitive,
                    (forward, (2, 2, 1), backward), (forward, (True, 2, 3), backward),
                    (forward, (2, 3), backward), (forward, (4, 2, 3), backward)]:
        try:
            verify((1, 1, 1), ballots)
        except ValueError:
            continue
        raise ArithmeticError(f"bad certificate accepted: {ballots}")

    checked = 0
    for m in range(1, 6):
        base = tuple(range(1, m + 1))
        pairs = set(combinations(base, 2))
        inv = {p: {(i, j) for i, j in pairs if p.index(i) > p.index(j)}
               for p in permutations(base)}
        for p, q in product(inv, repeat=2):
            checked += 1
            unit = inv[p] | inv[q] == pairs
            try:
                result = labelled_scores((base, p, q))
            except ValueError:
                if unit:
                    raise
                continue
            if not unit:
                raise ArithmeticError("accepted a non-unit profile")
            wins = [0] * m
            for i, j in pairs:
                winner = i if (i, j) in (inv[p] ^ inv[q]) else j
                wins[winner - 1] += 1
            if tuple(wins) != result:
                raise ArithmeticError("inversion check failed")
    print(f"PASS verifier controls and {checked} normalized triples (m=1..5)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificates", nargs="?", type=argparse.FileType("r"))
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--landau", nargs="+", type=int, help="check a sorted list alone")
    modes.add_argument("--compute", action="store_true", help="read one JSON array of ballots, print sorted scores")
    args = parser.parse_args()
    if args.landau is not None:
        if args.certificates is not None:
            parser.error("--landau takes no certificate file")
        if not landau(args.landau):
            sys.exit("FAIL Landau conditions")
        print(f"PASS Landau {args.landau}")
        return
    if args.compute:
        try:
            raw = json.load(args.certificates or sys.stdin)
            print(json.dumps(sorted(labelled_scores(raw))))
        except (ValueError, TypeError) as exc:
            sys.exit(f"FAIL {exc}")
        return
    if args.certificates is None:
        self_test()
        return
    count = 0
    for lineno, line in enumerate(args.certificates, 1):
        try:
            record = json.loads(line)
            result = verify(record["scores"], record["ballots"])
            if count == 0:
                first = result
            count += 1
        except (KeyError, ValueError, TypeError) as exc:
            sys.exit(f"FAIL line {lineno}: {exc}")
    if not count:
        sys.exit("FAIL no certificates")
    print(f"PASS {count} certificates" if count != 1 else f"PASS {list(first)}")


if __name__ == "__main__":
    main()
