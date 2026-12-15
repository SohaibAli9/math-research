#!/usr/bin/env python3
"""Match one-hole rank sets using Wu's four-column theorem.

The constructive pairing lemma follows the proof of Theorem 2.1 in
https://aixiv.online/pdf/2612.04430 . Everything is checked on return.
"""
from argparse import ArgumentParser
from itertools import chain
from math import comb

from verify import landau, labelled_scores


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def four_columns(rows):
    """Match two pairs of columns, obtaining precisely the sums 0,...,n-1."""
    left = [set(x) for x,y in rows]
    right = [set(y) for x,y in rows]
    n = sum(map(len,left))
    check(len(left)==2 and all(len(x)==len(y) and min(x|y,default=0)>=0
                               for x,y in zip(left,right)), "column dimensions")
    check(sum(map(sum,left+right))==comb(n,2), "tight budget")
    result = [[],[]]

    def choices(row,t):
        return [(row,x,t-x) for x in sorted(left[row]) if t-x in right[row]]

    while n:
        i,j = sorted([0,1],key=lambda r:len(left[r]))
        p,q = len(left[i]),len(left[j])
        moves = []
        if n==1 or q!=p+1:
            moves = choices(j,n-1)[:1]
            if not moves and p==q:
                moves = choices(i,n-1)[:1]
        elif choices(i,n-1):
            moves = choices(i,n-1)[:1]
        elif choices(i,n-2):
            moves = choices(j,n-1)[:1]+choices(i,n-2)[:1]
        else:
            a,b = choices(j,n-1),choices(j,n-2)
            moves = next(([e,f] for e in a for f in b if e[1]!=f[1] and e[2]!=f[2]),[])
        if not moves:
            raise ValueError("blocked four-column instance")
        for r,x,y in moves:
            check(x+y==n-1,"wrong deleted sum")
            result[r].append((x,y))
            left[r].remove(x)
            right[r].remove(y)
            n -= 1
    for (x,y),pairs in zip(rows,result):
        check(sorted(x)==sorted(i for i,j in pairs) and sorted(y)==sorted(j for i,j in pairs),
              "incorrect endpoint coverage")
    return result


def even_sums(X,Y,subtract_left):
    """Match columns to 2,4,...,2*len(X) by splitting into parity classes."""
    data = []
    for r in range(2):
        a,b = (int(subtract_left),int(not subtract_left)) if not r else (0,0)
        data.append(({x//2-a for x in X if x%2==r},
                     {y//2-b for y in Y if y%2==r}))
    ans = {}
    for r,pairs in enumerate(four_columns(data)):
        a,b = (int(subtract_left),int(not subtract_left)) if not r else (0,0)
        for v,w in pairs:
            x,y = 2*(v+a)+r,2*(w+b)+r
            ans[(x+y)//2] = (x,y)
    check(sorted(ans)==list(range(1,len(X)+1)), "incomplete even progression")
    check(sorted(x for x,y in ans.values())==sorted(X) and
          sorted(y for x,y in ans.values())==sorted(Y), "parity conversion")
    return ans


def puncture(p,q,h):
    """Two rank permutations on [0,g] minus h, g=p+q, shifts +p and -q."""
    g = p+q
    if not (p>0 and q>0 and p%2==q%2==0 and 0<=h<=g):
        raise ValueError("positive even shifts and one valid hole required")
    if h>q:
        return {g-x:(g-a,g-b) for x,(a,b) in puncture(q,p,g-h).items()}
    if not h:
        return {i:(i,1+(i-1+p)%g) for i in range(1,g+1)}
    D = {}
    if h<=p:
        D[0] = (h-1,p+1-h)
        for x in range(1,h):
            D[x] = (x-1,p+x+1)
        for x in range(h+1,q+1):
            D[x] = (x,p+x)
        couples = even_sums(set(range(1,p+1)),set(range(p+2))-{h,p+1-h},True)
        for i,(a,b) in couples.items():
            D[q+i] = (q+a,b)
    else:
        D[0] = (p,0)
        couples = even_sums(set(range(h))-{p},set(range(1,h+1))-{h-p},False)
        for i,(a,b) in couples.items():
            D[i] = (a,p+b)
        for x in range(h+1,q+1):
            D[x] = (x,p+x)
        for x in range(q+1,g+1):
            D[x] = (x,x-q)
    return D


def check_puncture(p,q,h):
    D = puncture(p,q,h)
    X = sorted(set(range(p+q+1))-{h})
    a,b = zip(*(D[x] for x in X))
    check(sorted(a)==sorted(b)==sorted(D)==X, "missing rank")
    check(sorted(a[i]+b[i]-2*x for i,x in enumerate(X))==[-q]*p+[p]*q, "shifts")
    check(not any(a[i]>a[j] and b[i]>b[j] for i in range(len(X))
                  for j in range(i+1,len(X))), "shared inversion")


def xray(d):
    """The two-interval special case for distinct displacements."""
    n = len(d)
    if not landau(d):
        raise ValueError("invalid score list")
    lam = [i+x-(n-1) for i,x in enumerate(d)]
    k = sum(x<0 for x in lam)
    p = n-k
    if lam[0] < -p:
        return None
    cols = [(set(lam[k:]),set(range(p))),({x+p for x in lam[:k]},set(range(k)))]
    a,b = [None]*n,[None]*n
    for r,pairs in enumerate(four_columns(cols)):
        offset = (0,p)[r]
        for x,y in pairs:
            i = lam.index(x-offset)
            a[i] = n-1-y-offset
            b[i] = x+y
    v = [list(range(1,n+1))]+[[i+1 for i in sorted(range(n),key=V.__getitem__,reverse=True)]
                              for V in (a,b)]
    check(labelled_scores(v)==tuple(d),"two-interval profile")
    return v


def tests(limit):
    from search import sequences
    requests = 0
    for g in range(4,limit+1,2):
        for p in range(2,g,2):
            for h in range(g+1):
                check_puncture(p,g-p,h)
                requests += 1
    print(f"PASS {requests} single-hole requests through {limit}",flush=True)
    tested = 0
    for n in range(1,13):
        for d in sequences(n):
            if xray(d):
                tested += 1
    print(f"PASS {tested} two-interval X-ray profiles through 12")


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through",type=int,default=42)
    args = parser.parse_args()
    tests(args.through)
