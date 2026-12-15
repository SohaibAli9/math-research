#!/usr/bin/env python3
"""Check endpoints, residues and representative explicit constructions."""
from itertools import product
from math import gcd
from fractions import Fraction as Q
from verify import require
from construct import construct, construct_defect, dimensions, interval, residues


def check_sizes():
    for defect, endpoints in ((False,144),(True,199)):
        profiles = [] if defect else [(6,0,i) for i in range(4)]+[(3,2,0)]
        profiles += [(5,1,0)]+[(b,0,0) for b in range(7,201)]
        high = endpoints-1
        for args in profiles:
            row = interval(*args,defect=defect)
            require(row[-2] <= high+1 <= row[-1], (args,row,high))
            high = row[-1]
    for N in range(144,40001):
        s = dimensions(N)
        require(0 < s.span <= 2**15 or N == 40000)
        if N >= 199:
            dimensions(N,True)
    for N in (40000,40001,51031,100000,1000000,10**12,10**36):
        s = dimensions(N)
        require(s.size*8 <= 9*s.span)
        require(9*3**(len(s.coords)+5) <= 70000*N)
    for r in range(1,16,2):
        X,Y = residues(r)
        require(all((x*x+3*y*y-r)%16 == 0 and x%3 != 0 for x in X for y in Y))
        require(max(min((i-x)%24 for x in X) for i in range(24)) <= 9)
        require(max(min((i-y)%8 for y in Y) for i in range(8)) <= 5)
    require(36**2*22 < 3*100**2 and 100*3 < 16*27)
    require(36*11**3*10 < 19*35*9**3)
    require(Q(19,10)*Q(11,9)**2*Q(83,81)*Q(6563,6561) + Q(162*19,10*9**36) < 3)
    require(2**630 < 9**199 < 2**631)
    print('PASS size ranges, switches between regimes and norm estimates')


def check_instances():
    cases = 0
    for N in (144,145,162,163,164,165,166,184,185,235,236,306,307,578,579,1122,1123):
        for r in range(1,16,2):
            t = 9**N
            t += (r-t) % 16
            family = construct(t)
            require(family.class_count() == t and family.order()%16 == t%16)
            require(len(family.table()) == family.shape.span+1)
            cases += 1
    for N in (199,200,241,242,313,314,585,586,1130,1131,2198,2199):
        for d in (9**N,9**(N+1)-16):
            delta = 16*((d+15)//16)
            family = construct_defect(delta)
            require(family.order()-family.class_count() == delta)
            require(len(family.table()) == family.shape.span+1)
            cases += 1
    for N in (39999,40000,40001):
        t = 9**N
        family = construct(t)
        require(family.class_count() == t)
        cases += 1
    print('PASS', cases, 'constructed examples, including all odd residues and both cutoffs')


def check_prime_extension():
    for p in (2,3,5,7,11,13,17,19):
        q = p*p
        rho = Q(q+p-1,q*q)
        lo = 1+Q(p-1,q*q)/(1-rho)
        hi = 1+Q(p-1,q)/(1-rho)
        require(lo < hi and q*rho**2 < 1 and p*(q+p-1) < q**4)
        require(gcd(p,q+p-1) == 1)
        for s in (1,2,3):
            for mask in product((0,1), repeat=s):
                value = 0
                for a in product(range(p), repeat=s):
                    nz = [i for i,x in enumerate(a) if x]
                    r = (nz[-1]+1-mask[nz[-1]]) if nz else 0
                    value += q**(4*s-r-len(nz))
                predicted=1+sum(Q(p-1,q*q)*(1+(q-1)*bit)*rho**i
                                  for i,bit in enumerate(mask))
                require(value == q**(4*s)*predicted)
    print('PASS high-block rank sums and inequalities at eight primes')


if __name__ == '__main__':
    check_sizes()
    check_instances()
    check_prime_extension()
