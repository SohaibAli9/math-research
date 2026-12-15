#!/usr/bin/env python3
"""A construction in the central interval n >= 15000*K*B^2, K score values.

Use counters for large multisets. The tests also expand the rank pairs,
join the two open ends, insert the omitted candidate and check actual votes.
"""
from collections import Counter
from itertools import chain, product
from math import gcd
from random import Random

from punctures import check
from reservoirs import actual, compressed
from two_levels import divide, flip, pair
from verify import verify
from walks import mass, stocks, subwalks


def balance(word,p,q):
    """Leave fewer than gcd(p,q) requests open and balance the others with stock."""
    d,g = gcd(p,q),p+q
    h = [0]
    rest,subset = [],[]
    for x in word:
        y = (h[-1]+x)%d
        if y in h:
            k = h.index(y)
            rest.extend(subset[k:]+[x])
            del subset[k:]
            del h[k+1:]
        else:
            h.append(y)
            subset.append(x)
    w = sum(rest)
    check(w%d==0 and len(subset)<d, "residue split")
    length = next(i for i in range(abs(w)//d,abs(w)//d+g//d) if (i*p+w)%g==0)
    up = (length*q-w)//g
    check(0<=up<=length, "filler counts")
    closed = rest+[p]*up+[-q]*(length-up)
    check(sum(closed)==0, "closed sum")
    return closed,subset


def tip(subset,R,M,p,q,reverse):
    """A height walk with different prescribed output sum and unweighted sum."""
    d,g = gcd(p,q),p+q
    m = g//d
    total = sum(subset)
    check(0<R<=2*M and (R-total)%d==0 and len(subset)<d, "open input")
    final = (len(subset)+(R-total)//d*pow(p//d,-1,m))%m
    origin = final+int(reverse)
    height = 0
    sizes = []

    def step(v):
        nonlocal height
        i = len(sizes)//2+1
        height += v
        check(0<=height<=4*M, "open height")
        sizes.extend((1+((i-origin)*p)%g,height))

    def ordinary(z,y):
        plus,rem = divmod(y-height+z*q,g)
        minus = z-plus
        check(not rem and min(plus,minus)>=0, "ordinary interval")
        for _ in range(z):
            if plus and (height<M or not minus):
                step(p)
                plus -= 1
            else:
                step(-q)
                minus -= 1
        check(height==y, "ordinary endpoint")

    floor = (4*M+d-1)//d
    for t in subset:
        j = len(sizes)//2+1
        z = floor+(origin-j-floor)%m
        ordinary(z,M+(height+z*p-M)%g)
        step(t)
        check(sizes[-2]==1, "wrong special size")
    z = floor+(final-len(sizes)//2-floor)%m
    ordinary(z,R)
    check(len(sizes)//2<=8*M and sum(sizes)<=48*M*M, "open size bound")
    if not reverse:
        check(sizes[-2]==1, "wrong first tip")
        sizes.pop()
    return tuple(sizes)


def path_counts(path,terminal=0):
    c = Counter()
    for x,y,z in zip((0,)+path,path,path[1:]+(terminal,)):
        if y:
            c[z-x] += y
    return c


def by_zeros(word,reverse):
    height = 0
    steps = []
    for x in word:
        height += x
        check(height>=0,"zero supply walk")
        steps.extend((1,height))
    if not reverse or not height:
        steps.pop()
    return tuple(steps)


def consume(word,M,p,q,reverse):
    """Return small rank problems plus the needed number of extra candidates."""
    R = sum(word)
    check(0<=R<=2*M and len(word)<=(2 if R else 4)*M, "group bounds")
    if not p:
        trail = by_zeros(word,reverse)
        pieces,end = ([],trail) if R else ([('path',trail)],())
        used = path_counts(trail,1 if R and reverse else R)
    else:
        if R:
            closed,subset = balance(word,p,q)
            end = tip(subset,R,M,p,q,reverse)
            used = path_counts(end,1 if reverse else R)
        else:
            closed,end,used = list(word),(),Counter()
        check(len(closed)<=6*M, "closed length bound")
        pieces = []
        if closed:
            pieces.append(('gap',(tuple(closed),p,q)))
            used += compressed(closed,p,q)
    delta = used.copy()
    delta.subtract(word)
    check(not mass(delta) and 0<=delta.total()<=360*M*M and
          all(v==0 or (v>0 and t in (p,-q)) for t,v in delta.items()), "bad debit")
    return pieces,end,delta


def small_groups(remaining,M):
    """Greedily group small cycles and keep the open remainder separate."""
    current = []
    chunks = []
    for word in subwalks(remaining,M):
        if sum(word):
            chunks.append(word)
        else:
            if len(current)+len(word)>4*M:
                chunks.append(tuple(current))
                current = []
            current.extend(word)
    if current:
        chunks.append(tuple(current))
    return chunks


def side(values,M,reverse):
    K = len(values)
    remaining,bins = stocks(values,M)
    chunks = small_groups(remaining,M)
    check(remaining.total()<=4*K*M and len(bins)<=2*K+1 and len(chunks)<=2*K+2,
          "reserve count")
    pieces = []
    tail = ()
    used = Counter()
    for word in chunks:
        bank = max(bins,key=lambda v:v.length)
        moves,end,delta = consume(word,M,bank.p,bank.q,reverse)
        if bank.length < delta.total()+bank.p+bank.q:
            check(values.total()<2600*K*M*M, "capacity theorem")
            raise ValueError("outside the sufficient reserve bound")
        if end:
            check(not tail,"two open paths")
            tail = end
        bank.length -= delta.total()
        pieces.extend(moves)
        used.update(word)
        used.update(delta)
    for bank in bins:
        p,q,length = bank.p,bank.q,bank.length
        if length==0:
            continue
        if p:
            a,r = divmod(length*q,p+q)
            check(not r and a>=q and length-a>=p,"incomplete supply")
            pieces.append(('pair',(a,length-a,p,q)))
            used[p] += a
            used[-q] += length-a
        else:
            pieces.append(('zero',length))
            used[0] += length
    check(used==values,"incorrect side budget")
    return pieces,tail


def cases(values,singleton=None):
    """At even order, remove one candidate and determine the two sides."""
    n = values.total()
    if not values or min(values.values())<1 or mass(values)!=n*(n-1)//2:
        raise ValueError("invalid input")
    h = n//2
    if n%2:
        return Counter({2*(x-h):c for x,c in values.items()}),Counter(),None
    s = min(values) if singleton is None else singleton
    check(values[s]>0 and 0<s<n-1,"singleton")
    left = Counter()
    total = values-Counter({s:1})
    m = n-1-s
    room = m
    for x in sorted(total):
        left[x] = min(room,total[x])
        room -= left[x]
        if not room:
            break
    right = total-left
    need = h*m-mass(left)
    while need>0:
        u,v = min(left),max(right)
        check(u<v,"impossible crossing")
        count = min(left[u],right[v],(need+v-u-1)//(v-u))
        left[v] += count
        left[u] -= count
        right[u] += count
        right[v] -= count
        if not left[u]:
            del left[u]
        if not right[v]:
            del right[v]
        need -= count*(v-u)
    x = Counter({2*(z-h):c for z,c in left.items()})
    y = Counter({2*(h-1-z):c for z,c in right.items()})
    check(mass(x)==mass(y)==-2*need and x.total()==m, "unbalanced sides")
    return x,y,s


def make_plan(values,singleton=None):
    n = values.total()
    B = max(1,n//2-min(values),max(values)-(n-1)//2)
    M = 2*B
    x,y,s = cases(values,singleton)
    check(0<=mass(x)<=2*M and max(map(abs,chain(x,y)))<=M,"size assumptions")
    lhs,a = side(x,M,False)
    rhs,b = side(y,M,True) if y else ([],())
    check((a and b and a[-1]==1 and b[-1]==mass(x)) or (not a and not b and not mass(x)),
          "cut endpoints")
    return lhs,a,b,rhs,s


def expand(moves):
    a,b = [],[]
    for tag,obj in moves:
        if tag=='zero':
            x,y = range(obj),range(obj)
        elif tag=='pair':
            x,y = pair(*obj)
        elif tag=='gap':
            x,y = actual(*obj)
        elif tag=='path':
            n = sum(obj)
            x,y = list(range(n)),list(range(n))
            start = 0
            for i,(l,r) in enumerate(zip(obj,obj[1:])):
                row = (x,y)[i%2]
                row[start:start+l+r] = list(range(start+r,start+r+l))+list(range(start,start+r))
                start += l
        else:
            raise ValueError("unknown construction")
        offset = len(a)
        a.extend(offset+j for j in x)
        b.extend(offset+j for j in y)
    return a,b


def votes(plan):
    lhs,a,b,rhs,s = plan
    x,y = expand(lhs+[('path',a+b[::-1])])
    u,v = map(flip,expand(rhs))
    l = len(x)
    x.extend(l+j for j in u)
    y.extend(l+j for j in v)
    ans = divide(x,y,2)
    if s is not None:
        n = len(x)+1
        ans[0].insert(0,n)
        ans[1].append(n)
        ans[2].insert(n-1-s,n)
    return ans


def tests():
    rng = Random(261215764)
    plans = expanded = tips = 0
    for M in range(2,32,2):
        for p,q in product(range(2,M+1,2),repeat=2):
            for R in (2,2*M):
                for reverse in (False,True):
                    word = (2,)*((R+M)//2)+(-M,)
                    if len(word)>2*M:
                        word = (M,)*(R//M)+(2,)*((R%M)//2)
                    consume(word,M,p,q,reverse)
                    tips += 1
        for parity in (0,1):
            for k in range(1,21):
                # Each side of an exactly sized instance has plenty of stock.
                h = 15000*(2*M+1)*M*M//8
                n = 2*h+parity
                vals = Counter()
                for j in range(1,M//2+1):
                    number = rng.randrange(1,1000)
                    vals[h+j-1+parity] += number
                    vals[h-j] += number
                if parity:
                    vals[h] += n-vals.total()
                else:
                    amount = h-vals.total()//2
                    vals[h-1] += amount
                    vals[h] += amount
                make_plan(vals,rng.choice(list(vals)) if not parity else None)
                plans += 1
    for h in range(1,20):
        d = (h,)*(2*h+1)
        verify(d,votes(make_plan(Counter(d))))
        expanded += 1
    for h in range(2,25):
        d = (h-1,)*h+(h,)*h
        verify(d,votes(make_plan(Counter(d))))
        expanded += 1
    for p,q in product((2,4,6),repeat=2):
        for R in (0,2,4,6):
            def construct(s,t,reverse):
                req = (2,)*((R+4)//2)+(-4,)
                moves,tip,more = consume(req,6,s,t,reverse)
                counts = Counter(req)+more
                return moves,tip,counts
            l,a,x = construct(p,q,False)
            r,b,y = construct(q,p,True)
            h = max(x.total()+1,y.total())
            # The singleton wins h games, leaving h-1 other winners.
            l += [('zero',h-1-x.total())]
            r += [('zero',h-y.total())]
            d = [h]+[h+t//2 for t in x.elements()]+[h-1-t//2 for t in y.elements()]
            d += [h]*(h-1-x.total())+[h-1]*(h-y.total())
            verify(sorted(d),votes((l,a,b,r,h)))
            expanded += 1
    print(f"PASS {tips} open groups, {plans} large plans, {expanded} actual profiles")


if __name__=='__main__':
    tests()
