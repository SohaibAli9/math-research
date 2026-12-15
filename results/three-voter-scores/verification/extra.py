"""Additional positive cuts after seeing one complete side of a minimum."""
from functools import lru_cache
from itertools import permutations
from math import comb

from finite import H, arms, groups
from marked import fixed
from verify import labelled_scores, landau


def accept(n, D, Y, y, p):
    """High candidates in Y[:y] beat every member of the unexposed middle."""
    k = len(D)
    m = n-k-y
    if not p or min(p) < 0 or max(p) > m:
        return None
    d = H(D)[-1]
    h = H(Y)
    if sum(p)+h[y] != d:
        return None
    if any(h[y+t]-h[y] < sum(min(z, t) for z in p) for t in range(1, len(Y)+1-y)):
        return None
    ids = sorted(range(k), key=lambda i:(-p[i], D[i]-p[i]))
    # Higher original scores first, followed by the other rows in winning order.
    top = tuple(k+y-1-z for z in Y[:y])
    word = top+tuple(D[i]-p[i] for i in ids)
    if min(word) < 0 or not landau(sorted(word)):
        return None
    v = fixed(word)
    if v is not None:
        if v[0] != list(range(1, k+y+1)) or labelled_scores(v) != word:
            raise ArithmeticError('order check')
        return y, tuple(ids), word
    return None


def near(D, total, cap, direction):
    """Make internal degrees or cross wins as even as their limits permit."""
    a = [max(0, v-cap) for v in D] if direction else [0]*len(D)
    b = list(D) if direction else [min(cap, v) for v in D]
    if total < sum(a) or total > sum(b):
        return None
    for _ in range(total-sum(a)):
        i = min((i for i in range(len(a)) if a[i] < b[i]), key=lambda x:(a[x],x))
        a[i] += 1
    return tuple(v-z for v,z in zip(D,a)) if direction else tuple(a)


@lru_cache(maxsize=30000)
def extra(n,D,Y):
    k = len(D)
    for y in range(len(Y)+1):
        m = n-k-y
        top = H(Y)[y]
        p_total = H(D)[-1]-top
        if p_total < 0 or max(Y[:y], default=0) >= k+y:
            continue
        for direction,total in ((True,comb(k,2)+top),(False,p_total)):
            p = near(D,total,m,direction)
            if p is not None and (hit:=accept(n,D,Y,y,p)):
                return hit
    return None
