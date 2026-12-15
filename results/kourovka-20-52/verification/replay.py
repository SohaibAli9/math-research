#!/usr/bin/env python3
"""Second implementation of PROOF.md section 4, using relations, not lifts.

This file imports no code or data from the first verifier. Build a relation
of (total classes, kernel classes) for all kernels of a given cyclic index.
Compose prime-index relations to get the composite-index ones. For the
order scan use only the least possible dimension of a nontrivial action.
"""
from functools import lru_cache
from math import gcd, isqrt

memo = lru_cache(maxsize=None)


@memo
def prime_powers(order):
    result = []
    m = order
    for p in range(3, isqrt(order)+1, 2):
        if p*p > m:
            break
        if m % p:
            continue
        x = p
        m //= p
        while m % p == 0:
            x *= p
            m //= p
        result.append((p, x))
    if m > 1:
        result.append((m, m))
    return tuple(result)


@memo
def divisors(order):
    return frozenset(y for x in range(1, isqrt(order)+1)
                     if order % x == 0 for y in (x, order//x))


def max_nonabelian(t, p):
    return (t * p*p + (p-1)*t) // p**3


def endpoints(t, k):
    source, target = set(), set()
    for p, _ in prime_powers(t):
        for q, x in prime_powers(t):
            if p == q:
                continue
            v = q
            while v <= x and v % p != 1:
                v *= q
            # The right side in the probability bound decreases with v.
            if v <= x and (k*p*p-t)*v <= (p*p-1)*t:
                source.add(p)
                target.add(q)
    return source, target


@memo
def spectrum(t):
    if t == 1:
        return frozenset([1])
    sources, _ = endpoints(t, 0)
    pp = prime_powers(t)
    for p, x in reversed(pp):
        if p not in sources and x <= p*p:
            return action_profile(t//x, x, p)
    candidates = range(t-16, 0, -16)
    limit = max_nonabelian(t, pp[0][0])
    if len(pp) == 1:
        return frozenset([t, *(v for v in candidates if v <= limit)])
    result = {1}
    for _, x in pp:
        result = {a*b for a in result for b in spectrum(x)}
    result.update(v for v in candidates if v <= limit and endpoints(t, v)[0])
    return frozenset(result)


@memo
def relation(t, index):
    # Return all possible pairs (classes upstairs, classes downstairs).
    if index == 1:
        return frozenset((a, a) for a in spectrum(t))
    primes = prime_powers(index)
    if len(primes) == 1 and primes[0][0] == index:
        r = index
        u = t//r
        allowed = None
        if gcd(r, u) == 1:
            allowed = {k for a in divisors(u) if (u-a) % r == 0 for k in spectrum(a)}
        result = set()
        for b in spectrum(u):
            # Inverse class pairs outside the fixed locus give orbits of size 2r.
            for moved in range(0, b, 2*r):
                f = b-moved
                if allowed is not None and f not in allowed:
                    continue
                a = f*r + moved//r
                if a in spectrum(t):
                    result.add((a, b))
        return frozenset(result)
    choices = []
    for r, _ in primes:
        first = relation(t, r)
        second = relation(t//r, index//r)
        join = {}
        for middle, bot in second:
            join.setdefault(middle, set()).add(bot)
        choices.append({(top, bot) for top, middle in first for bot in join.get(middle, ())})
    return frozenset(set.intersection(*choices))


@memo
def action_profile(h, x, p):
    total = set()
    for d in divisors(h):
        if (x-1) % d:
            continue
        for top, bot in relation(h, d):
            total.add(top + (x-1)*bot//d)
    if x == p:
        return frozenset(total)

    # Work down from H, not up from the intersection.
    for d in divisors(h) & divisors(p-1):
        for e in divisors(h) & divisors(p-1):
            for z in divisors(h) & divisors(d*e):
                if z % d or z % e:
                    continue
                lower_a = relation(h//d, z//d)
                lower_b = relation(h//e, z//e)
                for w, a in relation(h, d):
                    for other, b in relation(h, e):
                        if other != w:
                            continue
                        for c in spectrum(h//z):
                            if (a, c) in lower_a and (b, c) in lower_b:
                                total.add(w+(p-1)*(a*(z//d)+b*(z//e)+(p-1)*c)//z)
    return frozenset(total)


def replay(delta):
    start = middle = 0
    survivors = []
    for t in range(delta+1, 2*delta, 2):
        k = t-delta
        if t % 3 or k > max_nonabelian(t, 3):
            continue
        start += 1
        source, target = endpoints(t, k)
        pp = prime_powers(t)
        if any(p not in source | target and
               (x < p**3 or k > max_nonabelian(t, p)) for p, x in pp):
            continue
        middle += 1
        if all(k in action_profile(t//x, x, p) for p, x in pp
               if x <= p*p and p not in source):
            survivors.append(t)
    return start, middle, survivors


if __name__ == '__main__':
    data = replay(262144)
    expected = (30037, 1727, [263169, 263655, 264627, 266625,
                              268119, 269325, 273375, 299475])
    if data != expected:
        raise ValueError(data)
    print('PASS independent relation calculation', data)
