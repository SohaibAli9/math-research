#!/usr/bin/env python3
"""Independent target population and direct checks for prime_targets.cpp."""
from array import array
from collections import Counter
from math import gcd, isqrt
from pathlib import Path
import subprocess
import sys

from verify import require


def prime_count(n):
    # Sieve only the numbers of survivors at integer quotients of n.
    root = isqrt(n)
    low = [i-1 for i in range(root+1)]
    high = [0]+[n//i-1 for i in range(1,root+1)]
    for p in range(2,root+1):
        a = low[p-1]
        if low[p]==a:
            continue
        top = min(root,n//(p*p))
        boundary = min(top,root//p)
        for i in range(1,boundary+1):
            high[i] -= high[i*p]-a
        z = n//p
        for i in range(boundary+1,top+1):
            high[i] -= low[z//i]-a
        for i in range(root,p*p-1,-1):
            low[i] -= low[i//p]-a
    return high[1]


def sieve(n):
    flag = bytearray(b'\x01')*(n+1)
    flag[0:2] = bytes(2)
    for p in range(2,isqrt(n)+1):
        if flag[p]:
            flag[p*p::p] = bytes((n-p*p)//p+1)
    return flag


def prime(q, basis):
    require(q>=2)
    for p in basis:
        if p*p>q:
            break
        if q%p==0:
            return False
    return True


def lines(raw, shard, shards, limit):
    wanted = [r for r in range(210) if gcd(r,210)==1][shard::shards]
    if shard==0:
        wanted.insert(0,0)
    content = raw.splitlines()
    require(len(content)==len(wanted)+1)
    found = {}
    total = 0
    for r,line in zip(wanted,content):
        a,b,c,d,e,f,g,h,i,j,k,l = line.split()
        require((a,c,e,g,i,k)==('class','targets','covered','sparse','max','example'))
        require(int(b)==r and d==f and 0<=int(h)<=int(f))
        found[r] = (int(f),int(j),int(l))
        total += int(f)
    require(content[-1]==f'PASS prime targets through {limit} shard {shard} of {shards} total {total}')
    return found


def best(t, small, basis):
    for p in basis:
        if p==2:
            continue
        if p>=8192 or p>=t:
            break
        q = p*(t-p)+1
        if (small[q] if q < len(small) else prime(q,basis)):
            return p
    raise ArithmeticError(t)


def compare_small(executable):
    limit = 10000001
    flags = sieve(50000000)
    basis = array('I',(p for p in range(2,1+isqrt(limit*8192+1)) if flags[p]))
    require(prime_count(limit)==sum(flags[:limit+1]))
    counts, maxima, examples = Counter(), Counter(), Counter()
    for t in range(5,limit+1,2):
        if not flags[t]:
            continue
        key = 0 if t <= 2**20 else t%210
        counts[key] += 1
        p = best(t,flags,basis)
        if p>maxima[key]:
            maxima[key],examples[key] = p,t
    ref = {r:(counts[r],maxima[r],examples[r]) for r in counts}
    for size in (1,2,7):
        output = {}
        for idx in range(size):
            text = subprocess.check_output([executable,str(limit),str(idx),str(size)],text=True)
            data = lines(text,idx,size,limit)
            require(not (output.keys()&data.keys()))
            output.update(data)
        require(output==ref)
    print("PASS independent prime-target counts and maxima through",limit,"with 1, 2 and 7 shards")


def check_receipt():
    n = 100000000000
    base = Path(__file__).parent
    records = {}
    for shard in range(2):
        raw = (base/f'prime_targets_{shard}.txt').read_text()
        data = lines(raw,shard,2,n)
        require(not (records.keys() & data.keys()))
        records.update(data)
    expected = prime_count(n)-2
    require(len(records)==49 and sum(c for c,p,t in records.values())==expected)
    max_p = max(p for c,p,t in records.values())
    require(max_p < 8192)
    flags = sieve(isqrt(8192*n+1)+1)
    primes = array('I',(v for v,x in enumerate(flags) if x))
    for r,(count,p,t) in records.items():
        require(count>0 and 5<=t<=n and prime(t,primes))
        require((r==0 and t<=2**20) or (r!=0 and t>2**20 and t%210==r))
        require(best(t,flags,primes)==p)
    example = min(t for c,p,t in records.values() if p==max_p)
    print("PASS independent prime population",expected,"and every class maximum witness")
    print("PASS largest least prime complement",max_p,"first target",example)


if __name__=="__main__":
    if len(sys.argv)>1:
        compare_small(str(Path(sys.argv[1]).resolve()))
    if len(sys.argv)==1 or "--small" not in sys.argv:
        check_receipt()
