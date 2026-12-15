#!/usr/bin/env python3
"""Compare the two sieve implementations at every state visited by verify.py."""
from hashlib import sha256
import replay
import verify as v


def compare():
    orders, sylows, quotients = set(), set(), set()
    original_counts = v.counts
    original_sylows = v.sylow_counts
    original_lift = v.lift

    def track_counts(n):
        orders.add(n)
        return original_counts(n)

    def track_sylows(n, p):
        sylows.add((n, p))
        return original_sylows(n, p)

    def track_lift(n, d, c):
        quotients.add((n, d, c))
        return original_lift(n, d, c)

    v.counts, v.sylow_counts, v.lift = track_counts, track_sylows, track_lift
    try:
        v.require(v.sieve(v.D)[2] == v.EXPECTED)
    finally:
        v.counts, v.sylow_counts, v.lift = original_counts, original_sylows, original_lift

    for n in orders:
        v.require(v.counts(n) == replay.spectrum(n), ('spectrum', n))
    for n,p in sylows:
        x = p**v.factors(n)[p]
        v.require(v.sylow_counts(n, p) == replay.action_profile(n//x, x, p),
                  ('Sylow', n, p))
    for h,d,c in quotients:
        rows = {x for x,y in replay.relation(h, d) if y == c}
        v.require(v.lift(h, d, c) == rows, ('lift', h, d, c))

    digest = sha256()
    for n in range(v.D+1, 2*v.D, 2):
        k = n-v.D
        if n%3 or k > v.bound(n,3):
            continue
        graph = v.arrows(n,k)
        src, dst = replay.endpoints(n,k)
        v.require(src == {p for p,_ in graph} and dst == {q for _,q in graph}, ('arrows', n))
        isolated = [p for p,x in replay.prime_powers(n)
                    if p not in src|dst and (x<p**3 or k>replay.max_nonabelian(n,p))]
        v.require(bool(isolated) != v.passes_graph(n,k,graph), ('isolated',n))
        if isolated:
            reason = 'isolated '+str(min(isolated))
        else:
            failures = [p for p,x in replay.prime_powers(n)
                        if x <= p*p and p not in src and k not in replay.action_profile(n//x,x,p)]
            v.require(bool(failures) != v.passes_sylow(n,k,graph), ('Sylow pass',n))
            reason = 'Sylow '+str(min(failures)) if failures else 'residual'
        digest.update(f'{n} {reason}\n'.encode('ascii'))
    print(f'PASS {len(orders)} spectra, {len(sylows)} Sylow profiles, {len(quotients)} cyclic lifts')
    print('PASS every order, SHA256', digest.hexdigest())


if __name__ == '__main__':
    compare()
