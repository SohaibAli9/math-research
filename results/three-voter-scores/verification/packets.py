#!/usr/bin/env python3
"""Check the weighted groups and ballot exchanges used in PACKETS.md.

The path builder is deterministic, and the large tests check multiplicities
without expanding voters. The small tests expand them and check every pair.
The proof of the existence of a sparse decomposition is mathematical.
"""
from collections import Counter
from itertools import product
from math import gcd
from random import Random

from walks import Stock, check, confirm, mass, subwalks, votes


def divide_up(n, d):
    return (n+d-1)//d


def weights(count, d, g):
    """Split count into admissible weights in [1,g], all 1 mod d."""
    cap = g-d+1
    k = divide_up(count, cap)
    k += (count-k) % d
    budget = count-k
    check(0 <= budget <= k*(cap-1) and not budget % d, "weight split")
    for _ in range(k):
        inc = min(cap-1, budget)
        yield 1+inc
        budget -= inc
    check(not budget, "unspent multiplicities")


def weighted_path(values, B, p, q, reverse):
    """Open or closed path for residual counts, with extra +p,-q changes."""
    R = mass(values)
    L = values.total()
    check(0 < L and 0 <= R <= 2*B and 1 <= min(p, q) <= max(p, q) <= B,
          "path input")
    d, g = gcd(p, q), p+q
    m = g//d
    inverse = pow(p//d, -1, m)
    groups = [(t, w) for t, count in sorted(values.items())
              for w in weights(count, d, g)]
    P = len(groups)
    check(g*P <= 2*L+d*g*len(values), "packet count")
    unweighted = sum(t for t, _ in groups)
    check((R-unweighted) % d == 0, "target residue")
    final = (P+((R-unweighted)//d)*inverse) % m
    even = bool(R and reverse)
    origin = final+int(even)
    height = 0
    path = []

    def step(t):
        nonlocal height
        i = len(path)//2+1
        height += t
        check(0 <= height <= 4*B, "height")
        path.extend((1+((i-origin)*p) % g, height))

    def normal(r, y):
        """End at y after r normal steps, never leaving [0,4B]."""
        a, rem = divmod(y-height+r*q, g)
        b = r-a
        check(not rem and min(a, b) >= 0, "normal step counts")
        for _ in range(r):
            if a and (height < B or not b):
                step(p)
                a -= 1
            else:
                step(-q)
                b -= 1
        check(height == y and a == b == 0, "normal step endpoint")

    floor = divide_up(4*B, d)
    for t, w in groups:
        j = len(path)//2+1
        r = floor+(origin+(w-1)//d*inverse-j-floor) % m
        y = B+(height+r*p-B) % g
        normal(r, y)
        step(t)
        check(path[-2] == w, "wrong multiplicity")
    r = floor+(final-len(path)//2-floor) % m
    normal(r, R)
    if not even:
        check(path[-2] == 1, "incorrect odd ending")
        path.pop()
    check(d*sum(path) <= 42*B*B*(P+1), "path cost")
    return tuple(path)


def bounded_path(values, B, p, q, reverse):
    """Use the cheaper asymptotic method in the corresponding parameter range."""
    if (p+q)**2 <= B:
        word = [z for w in subwalks(values, B) for z in w]
        stock = Stock(p, q, 1000*B**5*(p+q))
        path = stock.absorb(word, reverse)
        check(path is not None, "small-period absorption")
    else:
        path = weighted_path(values, B, p, q, reverse)
    L, k = values.total(), len(values)
    # Equivalent to cost <= 42 B^2 (k+1) + 84 B^(3/2) L.
    diff = max(0, sum(path)-42*B*B*(k+1))
    check(diff**2 <= 84**2*B**3*L**2, "uniform cost")
    return path


def read_path(path, values, B, p, q, reverse):
    """Read the actual group contributions without using the builder's phases."""
    R = mass(values)
    if not R:
        tail = 0
    elif reverse:
        check(path[-1] == R, "even virtual boundary")
        tail = 1
    else:
        check(path[-1] == 1, "odd virtual boundary")
        tail = R
    result = Counter()
    for x, y, z in zip((0,)+path, path, path[1:]+(tail,)):
        check(0 <= y and y+z <= 6*B, "group size or span")
        if y:
            result[z-x] += y
    check(not (values-result), "missing requested changes")
    extra = result-values
    check(set(extra) <= {p, -q} and mass(extra) == 0, "unbalanced extras")
    check(not extra.total() % ((p+q)//gcd(p, q)), "residue of extra population")
    return result


def examples():
    total = expanded = same = different = 0
    for B in range(1, 21):
        for p, q in product(range(1, B+1), repeat=2):
            d = gcd(p, q)
            for u in (1, d, p+q, 2*B+1, B*B+17):
                vals = tuple(weights(u, d, p+q))
                check(sum(vals) == u and all(0 < x <= p+q and (x-1) % d == 0
                                           for x in vals), "multiplicity controls")
            for c in (0, 1, 2*B):
                a = Counter({-B: 1, 1: B+c})
                if B == 1:
                    a = Counter({-1: 1, 1: 1+c})
                for reverse in (False, True):
                    for solver in (weighted_path, bounded_path):
                        w = solver(a, B, p, q, reverse)
                        read_path(w, a, B, p, q, reverse)
                        total += 1
            same += d > 1
            different += d == 1
    print(f"PASS {total} endpoint and residue checks ({same} noncoprime, "
          f"{different} coprime parameter triples)", flush=True)

    rng = Random(261215764)
    for _ in range(2000):
        B = rng.randint(1, 50)
        length = rng.randint(1, 3*B)
        a = Counter()
        height = 0
        for _ in range(length):
            low, high = max(-B, -height), min(B, 2*B-height)
            z = rng.randint(low, high)
            if z == 0:
                z = 1 if high else -1
            height += z
            a[z] += 1
        p, q = rng.randint(1, B), rng.randint(1, B)
        reverse = rng.randrange(2)
        for solver in (weighted_path, bounded_path):
            w = solver(a, B, p, q, reverse)
            read_path(w, a, B, p, q, reverse)
    print("PASS 4000 randomized weighted and bounded paths", flush=True)

    for B in (1, 2, 3):
        for p in range(1, B+1):
            for q in range(1, B+1):
                for R in (0, 1, 2*B):
                    a = Counter({1: R+B, -B: 1})
                    lhs = weighted_path(a, B, p, q, False)
                    rhs = weighted_path(a, B, q, p, True)
                    left = read_path(lhs, a, B, p, q, False)
                    right = read_path(rhs, a, B, q, p, True)
                    for parity in (0, 1):
                        h = max(6*B, left.total(), right.total())
                        n = 2*h+parity
                        lp, rp = n-h-left.total(), h-right.total()
                        target = Counter()
                        for z, count in left.items():
                            target[h+z] += count
                        for z, count in right.items():
                            target[(n-1)//2-z] += count
                        target[h] += lp
                        target[(n-1)//2] += rp
                        paths = [((1,), lp)] if lp else []
                        if R:
                            paths.append((lhs+rhs[::-1], 1))
                        else:
                            paths.extend(((lhs, 1), (rhs[::-1], 1)))
                        if rp:
                            paths.append(((1,), rp))
                        confirm(n, paths, target)
                        votes(tuple(sorted(target.elements())), paths)
                        expanded += 1
    print(f"PASS {expanded} actual profiles with both parities and endpoint choices")


if __name__ == '__main__':
    examples()
