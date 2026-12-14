"""Reproduce the 12-point lower witness by a first-order search."""

from cells import P, anchors, pairs_of, det, enough
import numpy as np
from scipy.optimize import linprog

for ids in anchors(7):
    for free in pairs_of(sorted(set(range(15)) - set(ids)), 5):
        p = np.array([P[i][:2] for i in ids + free])

        def vals(p):
            return np.array(
                [det((*a, 1), (*b, 1), (*c, 1)) for a, b, c in pairs_of(p.tolist(), 3)]
            )

        v = vals(p)
        j = np.array(
            [vals(p + e.reshape(-1, 2)) - v for e in np.eye(24, dtype=int)[14:]]
        ).T
        tight = abs(v) == 62
        r = linprog(
            np.zeros(10),
            -j[tight] * np.sign(v[tight, None]),
            -np.ones(tight.sum()),
            bounds=[
                (0 if x == 0 else None, 0 if x == h else None)
                for row in p[7:]
                for x, h in zip(row, [45, 33])
            ],
        )
        if r.success:
            z = np.rint(r.x * 100).astype(int).reshape(-1, 2)
            q = [
                (a * 100000 + int(c), b * 100000 + int(d), 100000)
                for (a, b), (c, d) in zip(p[7:].tolist(), z)
            ]
            if all(enough(*t) for t in pairs_of([P[i] for i in ids] + q, 3)):
                print(ids, free, q)
                raise SystemExit
