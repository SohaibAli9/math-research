"""Finite integer certificate for the one tight 13-point subconfiguration."""

from cells import P, pairs_of, det, ROOT
import json

FIXED = (0, 2, 3, 4, 6, 7, 11)
FREE = (13, 12, 10, 8, 1, 5)
FILE = ROOT / "relocation/stress.json"
SCALE = 10**9


def rows():
    p = [P[i] for i in FIXED + FREE]
    for i, j, k in pairs_of(range(13), 3):
        value = det(p[i], p[j], p[k])
        if abs(value) == 62:
            r = [0] * 12
            for a, b, c in [(i, j, k), (j, k, i), (k, i, j)]:
                if a >= 7:
                    r[2 * a - 14] = p[b][1] - p[c][1]
                    r[2 * a - 13] = p[c][0] - p[b][0]
            yield [x * (1 if value > 0 else -1) for x in r]
    for i, idx in enumerate(FREE):
        for j, h in enumerate((45, 33)):
            x = P[idx][j]
            if x in (0, h):
                r = [0] * 12
                r[2 * i + j] = 1 if x == 0 else -1
                yield r


def check():
    a = list(rows())
    weights = json.loads(FILE.read_text())
    assert len(weights) == 24
    for i, w in enumerate(weights):
        assert len(w) == len(a) and all(type(x) == int and x >= 0 for x in w)
        assert 10 * sum(w) <= 7 * SCALE
        row = [sum(t * x for t, x in zip(w, col)) for col in zip(*a)]
        row[i % 12] -= SCALE if i < 12 else -SCALE
        assert 4 * sum(map(abs, row)) <= SCALE


def excluded(ids, polys):
    if ids != FIXED:
        return False
    used = set()
    for poly in polys:
        for i in FREE:
            x, y, _ = P[i]
            if all(8 * max(abs(a - x * c), abs(b - y * c)) <= c for a, b, c in poly):
                used.add(i)
                break
    return len(used) == len(FREE) == len(polys)


if __name__ == "__main__":
    import numpy as np
    from scipy.optimize import linprog

    a = np.array(list(rows()))
    weights = []
    for target in np.vstack((np.eye(12), -np.eye(12))):
        result = linprog(np.ones(len(a)), A_eq=a.T, b_eq=target)
        if not result.success:
            raise RuntimeError(result.message)
        weights.append(np.rint(result.x * SCALE).astype(int).tolist())
    FILE.write_text(json.dumps(weights) + "\n")
    check()


def isolate(ids, polys):
    if ids != FIXED:
        return None
    cuts = []
    used = set()
    for i, poly in enumerate(polys):
        for j in FREE:
            if j in used:
                continue
            faces = []
            for axis in (0, 1):
                for sign in (-1, 1):
                    line = [0, 0, 1 - sign * 8 * P[j][axis]]
                    line[axis] = sign * 8
                    v = [sum(t * w for t, w in zip(p, line)) for p in poly]
                    if max(v) <= 0:
                        break
                    if min(v) < 0:
                        faces.append((i, line))
                else:
                    continue
                break
            else:
                used.add(j)
                cuts.extend(faces)
                break
        else:
            return None
    return cuts[0] if cuts else None
