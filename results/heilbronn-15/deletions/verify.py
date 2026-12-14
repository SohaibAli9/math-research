"""Exact scoring on a 10^15 grid. Standard library only."""

import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 10**15
TRIPLES = list(combinations(range(16), 3))


def score(p):
    if len(p) != 16 or any(
        len(row) != 2 or any(type(x) != int or not 0 <= x <= SCALE for x in row)
        for row in p
    ):
        raise ValueError("invalid points")

    def determinant(i, j, k):
        x, y = p[i]
        u, v = p[j]
        a, b = p[k]
        return abs((u - x) * (b - y) - (a - x) * (v - y))

    return min(determinant(*t) for t in TRIPLES)


if __name__ == "__main__":
    sys.path.insert(0, str(HERE.parent))
    from verification.verify import score as independent

    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = [json.loads(line) for line in (HERE / "runs.jsonl").read_text().splitlines()]
    assert len(TRIPLES) == 560 and score([[i, i] for i in range(16)]) == 0
    assert [(row["source"], row["removed"]) for row in rows if "source" in row] == [
        (n, list(t)) for n in (17, 18, 19) for t in combinations(range(n), n - 16)
    ]
    assert len(rows) == 1619
    for name in ("runs", "crossings"):
        rows = [
            json.loads(line)
            for line in (HERE / (name + ".jsonl")).read_text().splitlines()
        ]
        print(name)
        for row in rows:
            assert score(row["points"]) == row["value"]
        best = max(rows, key=lambda r: r["value"])
        exact = Fraction(best["value"], 2 * SCALE**2)
        assert (
            min(
                independent(
                    [
                        [Fraction(x, SCALE), Fraction(y, SCALE)]
                        for x, y in best["points"]
                    ],
                    16,
                )
            )[0]
            == exact
        )
        print(
            len(rows),
            rows.index(best),
            exact,
            float(exact),
            float(exact / Fraction(7, 341) - 1),
        )

    # Recognize permutations and square symmetries of the reference basin.
    from extension.witnesses import grid, sym

    def in_box(points):
        for reference in sym(grid(16)):
            labels = set()
            for a, b in points:
                for x, y in reference:
                    if (
                        158 * abs(a * x.denominator - SCALE * x.numerator)
                        <= SCALE * x.denominator
                        and 158 * abs(b * y.denominator - SCALE * y.numerator)
                        <= SCALE * y.denominator
                    ):
                        labels.add((x, y))
                        break
                else:
                    break
            if len(labels) == 16:
                return True
        return False

    outside = [r for r in rows if not in_box(r["points"])]
    top = max(outside, key=lambda r: r["value"])
    print("crossings inside a reference box", len(rows) - len(outside))
    print("best outside", rows.index(top), float(Fraction(top["value"], 2 * SCALE**2)))
