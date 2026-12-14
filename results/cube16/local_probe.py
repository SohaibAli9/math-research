from fractions import Fraction as Q
from itertools import combinations, product

import numpy as np
from scipy.optimize import linprog


def values(u, v, s, t):
    return [
        ((1 - u - v) * a + c * u + d * v, (1 - s - t) * b + c * s + (1 - d) * t)
        for a, b, c, d in product((0, 1), repeat=4)
    ]


def det(p, tri):
    (x, y), (a, b), (c, d) = [p[i] for i in tri]
    return (a - x) * (d - y) - (c - x) * (b - y)


r = (Q(2, 31), Q(8, 31), Q(10, 33), Q(2, 33))
p = values(*r)
gr = {}
for tri in combinations(range(16), 3):
    d = det(p, tri)
    if abs(d) != Q(14, 341):
        continue
    g = tuple(
        (det(values(*(x + int(i == j) for j, x in enumerate(r))), tri) - d)
        * (1 if d > 0 else -1)
        for i in range(4)
    )
    gr.setdefault(g, tri)
print(len(gr))
for target in np.vstack((np.eye(4), -np.eye(4))):
    lp = linprog(np.ones(len(gr)), A_eq=np.array(list(gr), float).T, b_eq=target)
    print(
        lp.fun,
        [
            (list(gr.values())[i], str(Q(x).limit_denominator(10**6)))
            for i, x in enumerate(lp.x)
            if x > 1e-8
        ],
    )
