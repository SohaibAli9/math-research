#!/usr/bin/env python3
"""Independent counts for BANDS.md using annihilators and segment factorization."""
from functools import cache
from itertools import product
from math import gcd, isqrt
import subprocess
import sys

from bands import full_matrix, regions, witness
from chain import coefficients
from verify import exact, require


def annihilators(length):
    n = 1 << length
    values = [0]*(1 << n)
    for c in product(range(3), repeat=length+1):
        m = 0
        for color in range(n):
            value = c[0]+sum(a*(-1 if color & (1<<i) else 1)
                             for i,a in enumerate(c[1:]))
            if value%3 == 0:
                m |= 1<<color
        values[m] += 1
    # Sum over supersets so each slot counts the functionals vanishing
    # on the indicated colors. Their number is 3^(ambient dimension - rank).
    for i in range(n):
        bit = 1<<i
        for m in range(1<<n):
            if not (m & bit):
                values[m] += values[m|bit]
    return values


@cache
def supports(L):
    n = L+1
    # Count x whose descents are confined to S by cutting at S, then invert.
    segments = [sum(9**i*2**(j-i) for i in range(j+1)) for j in range(n+1)]
    weights = []
    for S in range(1<<L):
        back = 0
        count = 1
        for i in range(L):
            if S & (1<<i):
                count *= segments[i+1-back]
                back = i+1
        weights.append(count*segments[n-back])
    for i in range(L):
        for S in range(1<<L):
            if S & (1<<i):
                weights[S] -= weights[S^(1<<i)]
    require(min(weights)>=0 and sum(weights)==11**n)
    return [(tuple(i for i in range(L) if S&(1<<i)),w)
            for S,w in enumerate(weights) if S and w]


def alternate_gaps():
    # Separate direct marking in the original integer scale, one byte per odd
    # number. Recover u bounds from v, instead of v bounds from u.
    limit = 280000000
    present = bytearray(limit//2)
    for v in range(isqrt(limit//3)+1):
        c = 3*v*v
        for u in range(1+v%2,isqrt(limit-c)+1,2):
            if u%3:
                present[(c+u*u)//2] = 1
    maxima = []
    for start in range(0,24,3):
        part = present[start::24]
        k = 1
        while k<25 and bytes(k) in part:
            k += 1
        require(k<=24)
        maxima.append(48*k)
    print("PASS independent norm-gap bounds",maxima)
    # Instead of a linear sieve for each f, sieve *all* odd integers through
    # the largest candidate q, and then read back the needed progressions.
    start, stop = 3300001,36000000
    valid = present[(start-1)//2:stop//2:3]
    del present
    high = 1+17*stop
    prime = bytearray([1])*((high+1)//2)
    prime[0] = 0
    for r in range(3,isqrt(high)+1,2):
        if prime[r//2]:
            i = r*r//2
            prime[i::r] = bytes((len(prime)-1-i)//r+1)
    for f in (5,7,11,13,17):
        begin = (1+f*(start+8-9*f))//2
        line = prime[begin:begin+3*f*len(valid):3*f]
        require(len(line)==len(valid))
        bad = next(i for i in range(f) if (start+6*i+8)%f==0)
        line[bad::f] = bytes((len(line)-1-bad)//f+1)
        valid = bytearray((int.from_bytes(valid)|int.from_bytes(line)).to_bytes(len(line)))
    maxima = []
    for r in range(8):
        part = valid[r::8]
        k = 1
        while k<11 and bytes(k) in part:
            k += 1
        require(k<=10)
        maxima.append(48*k)
    print("PASS independent combined coefficient bounds",maxima)


def literal_cutoff(binary, target=9**27, example=None):
    L,s,f,_,i,j,p,word = example or witness(target)
    colors = tuple(int(c,16) for c in word)
    table = coefficients(L,i,j)
    width = L+10
    variables = L+4
    data = [width,0,variables]
    for k in range(variables):
        basis = [int(i==k) for i in range(variables)]
        mat = full_matrix(basis[3:],basis[:3],table,p,colors)
        data.extend(a for row in mat for a in row)
    raw = subprocess.check_output([binary],text=True,input=' '.join(map(str,data)))
    rows = [list(map(int,r.split())) for r in raw.splitlines()]
    require(len(rows) == 2 and all(len(r) == width+1 for r in rows))
    require(sum(map(sum,rows)) == 3**variables)
    part = [sum(n*9**k for k,n in enumerate(row)) for row in rows]
    require((s+8*f)*part[0]+s*part[1] == target)
    print("PASS",3**variables,"literal matrix ranks for the target",target)


def independent_coefficients():
    from lower import coefficients_sieve
    start,table = coefficients_sieve()
    require(start == 479005 and len(table)==661833)
    primes=[]
    for r in range(2,51000):
        if all(r%d for d in range(2,isqrt(r)+1)):
            primes.append(r)
    norms = ordinary = 0
    for i,f in enumerate(table):
        e = start+6*i
        s = e-8*(f-1)
        require(0<f<=571 and f%6 in (1,5) and 1000*f<=s and gcd(s,8*f)==1)
        if f==1:
            # Independently test the Eisenstein prime-exponent criterion.
            m = e
            for r in primes:
                if r*r>m:
                    break
                if m%r:
                    continue
                m //= r
                parity = 1
                while m%r==0:
                    m //= r
                    parity ^= 1
                require(parity==0 or r%3==1)
            require(m%3==1)
            norms += 1
        else:
            q = 1+f*(s-f)
            require(1<q<51000**2 and (q-1)%(3*f)==0)
            for r in primes:
                if r*r>q:
                    break
                if q%r==0:
                    raise ArithmeticError((e,f,q,r))
            ordinary += 1
    print("PASS by trial division",norms,"norms and",ordinary,"auxiliary primes")


def main():
    from lower import interval
    H = annihilators(4)
    V = annihilators(2)
    tab = [(L,data[-1]) for L,data in regions().items()]
    tab.append((10,interval()[-1]))
    count = 0
    for L,rows in tab:
        for p,colors,a,b in rows:
            x,y = divmod(p-1,4)
            states = [1<<i for i in colors]
            if p:
                seen = [1 << ((i>>x&1)+2*(i>>y&1)) for i in colors]
            zero = other = 0
            for positions, weight in supports(L):
                m = v = 0
                for i in positions:
                    m |= states[i]
                    if p:
                        v |= seen[i]
                zero += weight*(9**7-9**3*H[m]**2)
                if p:
                    other += weight*(9**4-9**2*V[v]**2)
            require((exact(zero+2*other,16),exact(zero,16))==(a,b))
            count += 1
    require(count==37260+14276)
    print("PASS",count,"pairs of drops by independent annihilator calculation")
    alternate_gaps()
    independent_coefficients()
    if len(sys.argv)>1:
        literal_cutoff(sys.argv[1])


if __name__ == "__main__":
    main()
