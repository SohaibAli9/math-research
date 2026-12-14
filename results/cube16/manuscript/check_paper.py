"""Check the printed minor ratios and the four displayed generators exactly."""

from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from corner_check import q
from verify import CENTERS, local


def check():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    pts = q.points()
    cols = [pts[i] for i in [8, 4, 2, 1]]
    assert cols[:3] == [((714, -70), q.Z), (q.Z, (352, -22)), ((224, -28), (-143, 33))]
    for j in (0, 1):
        assert tuple(map(sum, zip(*(v[j] for v in cols)))) == q.ONE
    # Twice the normalized minors, encoded as a + b sqrt(53).
    ratios = [(13, 1), (3, 1), (2, 0), (-2, 0), (-1, -1), (-4, 0)]
    for ((x, y), (a, b)), ratio in zip(combinations(cols, 2), ratios, strict=True):
        det = q.sub(q.mul(x, b), q.mul(y, a))
        assert det == q.times(q.D, q.mul(q.AREA, ratio))
    assert q.mul((13, 1), (154, 0)) == q.times(2, q.mul(q.AREA, q.mul((8, 1), (9, 1))))
    assert len(local(CENTERS[0])) == 16
    print("Both witnesses and the six signed minor ratios checked.")


if __name__ == "__main__":
    check()
