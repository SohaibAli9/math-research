"""Explore the finite-state terminal approach to the low-modulus problem."""

from collections import Counter, deque
from functools import cache
from itertools import permutations, product, combinations
from math import gcd
from frontier import (
    patterns,
    endpoints,
    indices,
    rotations,
    pt,
    triangle,
    hits,
    evaluate,
    describe,
    sat_loss,
)


@cache
def rename(n, order):
    ids = indices(n)
    return tuple(
        ids[
            tuple(sorted(pt(order[i], order[j]) for i, j in p)),
            sum(1 << j for i, j in enumerate(order) if z >> i & 1),
        ]
        for p, z in patterns(len(order))
    )


def project(q, order):
    d, a, r = q
    return (
        tuple(d[i] for i in order),
        tuple(a[i] for i in order),
        tuple(r[j] for j in rename(len(d), order)),
    )


@cache
def permorders(d):
    return tuple(
        p
        for p in permutations(range(len(d)))
        if tuple(d[i] for i in p) == tuple(sorted(d))
    )


@cache
def times(k, u):
    return tuple(
        sum(1 << (u * i % k) for i in range(k) if m >> i & 1) for m in range(1 << k)
    )


def normalized(k, q):
    d, a, r = q
    rot = rotations(k)
    for u in range(1, k):
        if gcd(u, k) > 1:
            continue
        mu = times(k, u)
        for h in range(gcd(k, 2)):
            options = [
                tuple(y for y in range(k) if (u * x + 2 * y + h) % k < gcd(2, k))
                for x in a
            ]
            options[0] = options[0][:1]
            for f in product(*options):
                b = tuple((u * x + 2 * y + h) % k for x, y in zip(a, f))
                s = tuple(
                    rot[(sum(f[i] for i in endpoints(p)) + len(p) * h) % k][mu[mask]]
                    for mask, (p, z) in zip(r, patterns(len(d)))
                )
                yield d, b, s


def canon(k, q):
    return min(project(qq, p) for qq in normalized(k, q) for p in permorders(q[0]))


def triangle_sub(k, q):
    d, a, r = q
    n = len(d)
    m = indices(n)
    for t in combinations((i for i in range(n) if d[i] <= 2), 3):
        edges = tuple(pt(t[i - 2], t[i - 1]) for i in range(3))
        masks = [r[m[(ij,), 1 << i]] for i, ij in zip(t, edges)]
        allm = [r[m[(ij,), 0]] for ij in edges]
        for c in product(
            *(tuple(y for y in range(k) if mask >> y & 1) for mask in masks)
        ):
            vals = []
            for j, i in enumerate(t):
                x = (sum(c) - 2 * c[j] - a[i]) % k
                opts = tuple(
                    y
                    for y in range(k)
                    if (allm[j] if y == x else masks[j]) >> ((c[j] + y) % k) & 1
                )
                vals.append(opts)
            if any(sum(s) % k for s in product(*vals)):
                return True
    return False


def walk3():
    k = 3
    states = {}
    work = deque()
    for t in product(range(k), repeat=3):
        if not sum(t) % k:
            continue
        s = canon(k, triangle(k, t))
        if s not in states:
            states[s] = [t]
            work.append(s)
    stats = Counter()
    while work:
        q = work.popleft()
        for h in hits(k, q):
            for u in evaluate(k, q, h):
                if not u[0]:
                    raise ValueError("immediate loss")
                if min(u[0]) == k:
                    stats["sat"] += 1
                    fail = sat_loss(k, u)
                    if fail is not None:
                        print("Loss", states[q], describe(q), h, describe(u), fail)
                        return
                elif triangle_sub(k, u):
                    stats["triangle"] += 1
                else:
                    s = canon(k, u)
                    if s in states:
                        stats["known"] += 1
                    else:
                        states[s] = states[q] + [(h, describe(u))]
                        work.append(s)
                        stats["new"] += 1
                        if len(states) > 1000:
                            print("limit", stats, len(states))
                            return
        if not len(work) % 10:
            print("pending", len(work), "known", len(states), stats, flush=True)
    print("CLOSED", len(states), stats)
    for x in states:
        print(describe(x))


if __name__ == "__main__":
    walk3()
