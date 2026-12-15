#!/usr/bin/env python3
"""Verify the finite list extending the range of attainable 2-adic valuations."""
from math import gcd
from pathlib import Path
import sys

from construct import Shape, Witness, base_counts
from verify import exact, require


def read_weights(spec):
    entries = tuple(map(int, spec.split(',')))
    require(all(entries))
    return tuple((2 if x>0 else 3, abs(x)) for x in entries)


def certificate(line):
    power, left, right, padding, lt, rt, U, V = line.split()
    trees = tuple(None if t == '-' else t for t in (lt,rt))
    shape = Shape(read_weights(left), read_weights(right), int(padding), trees)
    j, U, V = int(power), int(U), int(V)
    s = U*U + 3*V*V
    require(s>1 and gcd(s,6)==1 and shape.pad>=0)
    # Confirm that every digit position has its own grid vector.
    vectors = set()
    for k in range(shape.span+1):
        x = shape.digits(k)
        require(len(x) == len(shape.coords) and x not in vectors)
        vectors.add(x)
        nullity = 0
        for v,(d,w) in zip(x, shape.coords):
            require(0 <= v < d)
            nullity += w*(v==0) + 2*w*(d==3 and v==1)
        require(nullity==k)
    a,b = base_counts(shape)
    T = 3**(len(shape.coords)+7)*9**shape.size-a
    delta = 16<<j
    D = exact(s*T-8*b-delta,16)
    i = D*pow(8,-1,s)%s
    k = exact(D-i*(s+8),s)
    bound = 9**(shape.span+1)
    if k>=bound:
        carry = (k-bound)//(s+8)+1
        i += carry*s
        k -= carry*(s+8)
    require(0<=i<bound and 0<=k<bound,(j,i,k))
    witness = Witness(shape,U,V,i,k)
    require(len(witness.table())==shape.span+1)
    require(witness.order()-witness.class_count()==delta)
    return j, witness


def verify(binary=None, path=None):
    if binary:
        from selector import recount
    data = path or Path(__file__).with_name('powers.txt')
    powers = set()
    assignments = 0
    for line in data.read_text().splitlines():
        if line.startswith('#'):
            continue
        j,witness = certificate(line)
        require(j%2==0 and j not in powers)
        powers.add(j)
        if binary:
            assignments += recount(str(Path(binary).resolve()),16<<j,defect=True,
                                   params=witness,quiet=True)
    require(set(range(280,628,2)) <= powers)
    low = 626
    while low in powers:
        low -= 2
    print(f'PASS {len(powers)} even-power certificates, all even j from {low+2} through 626')
    if binary:
        print(f'PASS {assignments} assignments by literal matrix enumeration')
    return powers


if __name__ == '__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else None)
