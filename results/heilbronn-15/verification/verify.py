"""Independent exact scorer. Decimal literals are read without a float round trip."""
import json
import sys
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SEED = ROOT / "inputs/config_n15.json"
DISPLAYED = Q("0.0212105410054906282998648191905")


def read(path):
    data = json.loads(Path(path).read_text(), parse_float=Q)
    if type(data.get("n")) is not int or data["n"] != 15:
        raise ValueError("expected n=15")
    return data["points"]


def score(points, n=15):
    if len(points) != n or any(len(row) != 2 for row in points):
        raise ValueError("wrong shape")
    if any(type(x) not in (int, Q) or not 0 <= x <= 1 for row in points for x in row):
        raise ValueError("need exact coordinates in the unit square")
    p = [tuple(map(Q, row)) for row in points]
    if len(set(p)) != n:
        raise ValueError("duplicate points")
    for i, j, k in combinations(range(n), 3):
        (x,y),(a,b),(c,d) = p[i],p[j],p[k]
        yield abs((a-x)*(d-y)-(c-x)*(b-y))/2, (i,j,k)


if __name__ == "__main__":
    published = [[Q(z) for z in row.split()] for row in (ROOT/"inputs/points.txt").read_text().splitlines()
                 if row.strip() and not row.startswith("#")]
    reference = min(score(published))[0]
    print("full coordinates minus displayed score", float(reference-DISPLAYED))
    for path in sys.argv[1:] or [SEED, ROOT/"refined.json", ROOT/"search-best.json"]:
        areas = list(score(read(path)))
        value, triple = min(areas)
        print(Path(path).name, len(areas), triple, "exact minimum", value, "approximate delta vs full coordinates", float(value-reference))
