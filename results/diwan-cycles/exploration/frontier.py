"""Experimental reverse-deletion states. Used to diagnose limits of local rules."""

from functools import cache
from itertools import combinations, product, permutations
from collections import Counter
import sys


@cache
def pairs(m):
    return tuple(combinations(range(m), 2))


def pt(x, y):
    return (x, y) if x < y else (y, x)


@cache
def patterns(n):
    if not n:
        return (((), 0),)
    out = []
    x = n - 1
    for p, z in patterns(x):
        out += [(p, z), (p, z | 1 << x)]
        for y in range(x):
            if z >> y & 1:
                out.append((tuple(sorted(p + ((y, x),))), z ^ (1 << y)))
    return tuple(set(out))


@cache
def indices(n):
    return {p: i for i, p in enumerate(patterns(n))}


def endpoints(p):
    return tuple(i for edge in p for i in edge)


def calc(k, a, edges):
    """Brute force all path systems of an all-terminal small graph."""
    n = len(a)

    def systems(p, z):
        if not p:
            return 1
        (x, y), *q = p
        forbidden = z
        for i in endpoints(q):
            forbidden |= 1 << i

        def dfs(u, cost, used):
            if u == y:
                c = systems(q, z | used)
                return ((c << cost) | (c >> (k - cost))) & ((1 << k) - 1)
            mask = 0
            for v in range(n):
                if (used | forbidden) >> v & 1 or pt(u, v) not in edges:
                    continue
                mask |= dfs(v, (cost + a[v] + edges[pt(u, v)]) % k, used | 1 << v)
            return mask

        return dfs(x, a[x], 1 << x)

    return tuple(systems(p, z) for p, z in patterns(n))


def triangle(k, t):
    # Direct paths weigh zero, alternate path via j weighs t[j].
    a = tuple(-x % k for x in t)
    e = {(i, j): (t[i] + t[j]) % k for i, j in pairs(3)}
    return (2, 2, 2), a, calc(k, a, e)


@cache
def rotations(k):
    return tuple(
        tuple((((m << i) | (m >> (k - i))) & ((1 << k) - 1)) for m in range(1 << k))
        for i in range(k)
    )


@cache
def pairids(n):
    return tuple(indices(n)[((ij,), 0)] for ij in pairs(n))


def matrix(state):
    d, a, r = state
    return {ij: r[i] for ij, i in zip(pairs(len(d)), pairids(len(d)))}


def hits(k, state):
    d, _, r = state
    n = len(d)
    m = matrix(state)
    for num in range(min(n, k + 1), 1, -1):
        for hit in combinations(range(n), num):
            b = tuple(x + int(i in hit) for i, x in enumerate(d))
            h = min(b)
            if h < num:
                continue
            remain = tuple(i for i, x in enumerate(b) if x <= k)
            dn = tuple(b[i] for i in remain) + ((h,) if h <= k else ())
            for g in range(k):
                f = [0] * n

                def gen(j):
                    if j == num:
                        yield tuple(f)
                        return
                    x = hit[j]
                    for s in range(k):
                        if any(m[y, x] >> ((g - s - f[y]) % k) & 1 for y in hit[:j]):
                            continue
                        f[x] = s
                        yield from gen(j + 1)

                for ff in gen(1):
                    yield hit, remain, dn, g, ff


@cache
def transitions(n, hit, remain):
    """Per output pattern, list disjoint decompositions after removing the new vertex."""

    def decode(p, z):
        return tuple(sorted(pt(remain[i], remain[j]) for i, j in p)), sum(
            1 << remain[i] for i in range(len(remain)) if z >> i & 1
        )

    def add(p, z, ends, attach):
        q = list(p)
        forbidden = z
        single = []
        for i, j in zip(ends, attach):
            if i == j:
                single.append(i)
                forbidden |= 1 << i
            else:
                q.append(pt(i, j))
        q = tuple(sorted(q))
        used = endpoints(q)
        if len(set(used)) != len(used) or any(forbidden >> i & 1 for i in used):
            return
        yield q, forbidden, tuple(single), tuple(attach)

    def emit(p, z):
        v = len(remain)
        if any(j == v for i, j in p):
            ((i, _),) = tuple(ij for ij in p if ij[1] == v)
            q, m = decode(tuple(edge for edge in p if edge[1] != v), z)
            for x in hit:
                yield from add(q, m, (remain[i],), (x,))
        else:
            q, m = decode(p, z)
            yield q, m, (), ()
            if z >> v & 1:
                return
            for i, j in q:
                for x, y in permutations(hit, 2):
                    yield from add(
                        tuple(t for t in q if t != (i, j)), m, (i, j), (x, y)
                    )

    def resolve(p, z):
        options = []
        for q, m, s, t in emit(p, z):
            ix = indices(n)
            v = sum(1 << i for i in s)
            # If a terminal is extended by a leg, its old location need not be avoided.
            ids = (
                tuple(ix[q, m & ~(v & mask)] for mask in range(1 << n))
                if s
                else (ix[q, m],)
            )
            options.append((ids, s, t))
        return options

    return tuple(resolve(p, z) for p, z in patterns(len(remain) + 1))


def evaluate(k, state, h):
    d, a, r = state
    hit, rem, dn, g, f = h
    if not dn:
        yield (), (), ()
        return
    keep = tuple(i for i in hit if i in rem)
    tr = transitions(len(d), hit, rem)
    rot = rotations(k)
    full = (1 << k) - 1

    def val(ops, leg, b):
        ans = 0
        for ix, s, t in ops:
            y = r[ix[leg] if s else ix[0]]
            if not y:
                continue
            u = sum(b[i] for i in s) + sum(f[i] for i in t) - g * (len(t) == 2)
            ans |= rot[u % k][y]
            if ans == full:
                break
        return ans

    for weights in product(range(k), repeat=len(keep)):
        b = list(a)
        leg = 0
        for i, y in zip(keep, weights):
            if b[i] != y:
                leg |= 1 << i
            b[i] = y
        if any(val(tr[i], leg, b) == full for i in pairids(len(dn))):
            continue
        an = tuple(b[i] for i in rem) + (g,)
        yield dn, an, tuple(val(ops, leg, b) for ops in tr)


def describe(q):
    d, a, r = q
    return d, a, tuple(hex(x)[2:] for x in matrix(q).values()) if d else ()


def sat_loss(k, q):
    """Can an adversary remove all remaining degree-k terminals?"""
    if not q[0]:
        return []
    for h in hits(k, q):
        for u in evaluate(k, q, h):
            tail = sat_loss(k, u)
            if tail is not None:
                return [(h, describe(u))] + tail
    return None


def inspect(k, t):
    q = triangle(k, t)
    count = Counter()
    for h in hits(k, q):
        for u in evaluate(k, q, h):
            count[u[0]] += 1
            if min(u[0]) == k:
                tail = sat_loss(k, u)
                if tail is not None:
                    print("LOSS", k, t, h, describe(u), tail, flush=True)
                    return
    print(k, t, count, flush=True)


if __name__ == "__main__":
    k = int(sys.argv[1])
    for t in product(range(k), repeat=3):
        if t == tuple(sorted(t)) and sum(t) % k:
            inspect(k, t)
