"""Rescore all saved candidates against the full coordinates of both references."""

import json
import sys
from pathlib import Path
from fractions import Fraction as Q

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from verification.verify import score


def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    source = (HERE.parent / "inputs/points.txt").read_text()
    ref = [
        [Q(z) for z in line.split()]
        for line in source.splitlines()
        if line.strip() and not line.startswith("#")
    ]
    for n, record in [(15, min(score(ref))[0]), (16, Q(7, 341))]:
        files = sorted(HERE.glob(f"n{n}_*.json"))
        count = 0
        for path in files:
            if path.name.endswith("summary.json"):
                continue
            data = json.loads(path.read_text(), parse_float=Q)
            assert data["n"] == n
            values = list(score(data["points"], n))
            area = min(values)[0]
            assert 0 < area <= record
            count += 1
            if "verified" in path.name:
                assert area == Q(data["exact_area_fraction"])
            print(path.name, float(area), float(area - record))
        assert count == 9


if __name__ == "__main__":
    check()
