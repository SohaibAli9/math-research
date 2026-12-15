#!/usr/bin/env python3
"""Verify the finite assertion in LOW.md, supplementing verify.py."""
from pathlib import Path
import json

from extensions import check_profile
from verify import exact, require

# The target is 2^18 times the key. An even key 4,16,64 represents exponent
# 16,18,20 in a multiplier. The other keys are odd primes.
CYCLIC = {
    3: (5,163841),
    5: (9,147457),
    7: (3,688129),
    16: (3,524289),
    19: (3,622593),
    23: (3,2260993),
    31: (3,3047425),
    43: (3,1409025),
    47: (3,4620289),
    61: (3,1998849),
    64: (3,2097153),
    67: (3,6586369),
    79: (3,7766017),
    83: (3,8159233),
    89: (3,8749057),
    97: (3,9535489),
}
# (profile, first module ratio, second module ratio). Zero means omit the latter.
EXTENDED = {
    4: ((243,83,33,33,27),337,13),
    11: ((1701,149,55,55,29),81,7),
    13: ((225,33,11,11,25),313,49),
    17: ((81,17,11),19209,0),
    29: ((9,9,3,3,1),813,117),
    37: ((2187,155,105,105,99),91,49),
    41: ((9,9,3,3,1),1213,997),
    53: ((63,15,5,5,7),11761,19),
    59: ((81,17,11,27,9),27751,7),
    71: ((81,17,11,27,9),139,1675),
    73: ((9,9,3,3,1),3037,709),
}


def powers(n):
    p = 2
    while p*p <= n:
        if n % p == 0:
            q = 1
            while n % p == 0:
                n //= p
                q *= p
            yield p, q
        p += 1
    if n > 1:
        yield n, n


def action(x, d=3):
    require(x > 1 and x % 2 == 1 and d > 1 and d % 2 == 1)
    f = 1
    for p,q in powers(x):
        if p == d == 3:
            f = 3
        else:
            require((q-1) % d == 0, (x,d,p,q))
    return f*x, f, exact(f*(x-1), d)


def test(profiles):
    for r,(d,x) in CYCLIC.items():
        n,f,z = action(x,d)
        require(n*d-(f*d+z) == r << 18)
    for r,(base,x,y) in EXTENDED.items():
        require(base in profiles)
        h,w,a,*rest = base
        n,f,z = action(x)
        if y:
            b,c = rest
            m,g,v = action(y)
        else:
            require(not rest)
            m,g,v,b,c = 1,1,0,0,0
        k = f*g*w+z*g*a+v*f*b+z*v*c
        require(n*m*h-k == r << 18, (r,n,m,h,k))
    keys = set(CYCLIC) | set(EXTENDED)
    expected = {p for p in range(3,101,2) if list(powers(p)) == [(p,p)]}
    require(keys == expected | {4,16,64})
    # Any odd d in (1,101) has a prime divisor in the table.
    require(all(any(d % p == 0 for p in expected) for d in range(3,101,2)))
    print("PASS 24 odd primes below 101, plus exponents 16, 18, 20")
    print("PASS combined with PROOF.md, only m=16384 missing for 0<m<1654784")


if __name__ == "__main__":
    profiles = json.loads(Path(__file__).with_name("extensions.json").read_text())["profiles"]
    used = {row[0] for row in EXTENDED.values()}
    test({check_profile(p,{}) for p in profiles if tuple(p[0]) in used})
