"""Verify the corner theorem by direct integer corner tests and a quadratic certificate."""

import json
import sys
from collections import Counter
from itertools import product
from pathlib import Path

from verify import BITS, area, image

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[0] / "heilbronn-15" / "neon-search"))
import quadratic as q

CORNERS = list(product(range(2), repeat=4))


def local():
    mass = q.check(
        q.contacts(), json.loads((q.HERE / "quadratic-weights.json").read_text())
    )
    assert q.AREA == (181, -24) and q.D == 308
    r = q.Q(1, 250)
    assert 2 * mass * r < q.Q(999, 1000)
    assert q.sign(q.sub(q.AREA, (q.D * (2 * r + 2 * r * r), 0))) > 0
    assert q.sign(q.sub(q.times(2, q.AREA), (q.D * q.Q(4076, 100000), 0))) > 0
    return q.points()


def close(x, den, points):
    # Match each label to one fixed quadratic vertex for the whole box.
    used = set()
    for bit in BITS:
        vertices = [
            image(bit, tuple(i + j for i, j in zip(x, h)), False, den) for h in CORNERS
        ]
        for j, p in enumerate(points):
            if all(
                q.sign(
                    q.sub(
                        q.absolute(q.sub(z, (q.Q(v * q.D, den), 0))), (q.Q(q.D, 250), 0)
                    )
                )
                <= 0
                for pt in vertices
                for v, z in zip(pt, p)
            ):
                used.add(j)
                break
    return len(used) == 16


def replay(tokens):
    points = local()
    counts = Counter()

    def visit(x, den):
        code = next(tokens)
        counts["nodes"] += 1
        if code == "+":
            for h in CORNERS:
                visit(tuple(2 * i + j for i, j in zip(x, h)), den * 2)
        elif code == "X":
            assert x[0] + x[1] > den or x[2] + x[3] > den
            counts["outside"] += 1
        elif code == "L":
            assert close(x, den, points) or close(x[2:] + x[:2], den, points)
            counts["local"] += 1
        else:
            tri = [BITS[int(c, 16)] for c in code]
            assert len(tri) == len(set(tri)) == 3
            for h in CORNERS:
                y = tuple(i + j for i, j in zip(x, h))
                det = area(*(image(b, y, False, den) for b in tri))
                assert 100000 * abs(det) < 4076 * den * den
            counts["triangle"] += 1

    visit((0, 0, 0, 0), 1)
    assert next(tokens, None) is None
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    print(replay(iter((HERE / "corner.txt").read_text().split())))
