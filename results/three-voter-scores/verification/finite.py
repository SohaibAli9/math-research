#!/usr/bin/env python3
"""Check or emit the residual lists in the finite extension by 3 to 6 ranks."""
import argparse
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from itertools import accumulate, combinations, permutations
from math import comb

from lift import profile
from marked import ferrers, fixed, opposed
from search import sequences
from verify import labelled_scores, landau


def heads(n, r):
    """All possible initial r-1 scores with positive proper slacks."""
    def visit(d, slack):
        if len(d) == r-1:
            yield d
            return
        i = len(d)
        lo = max(d[-1] if d else 1, i-slack+1)
        hi = (comb(n, 2)-comb(i, 2)-slack)//(n-i)
        for x in range(lo, hi+1):
            yield from visit(d+(x,), slack+x-i)
    return list(visit((), 0))


@lru_cache(maxsize=5000)
def H(d):
    return (0,)+tuple(accumulate(x-i for i, x in enumerate(d)))


@lru_cache(maxsize=8)
def orders(r):
    """Verify every prescribed first-ballot score word that is used as a small block."""
    words = []
    for d in sequences(r):
        group = sorted(set(permutations(d)))
        for w in group:
            votes = fixed(w)
            if votes is None:
                if r <= 5:
                    raise ArithmeticError(f"unverified small word {w}")
                break
            if (votes[0] != list(range(1, r+1)) or labelled_scores(votes) != w):
                raise ArithmeticError(f"incorrect small word {w}")
        else:
            words.extend(group)
    return tuple(sorted(words))


@lru_cache(maxsize=32)
def menu(r, x):
    # Low-side wins over high-side members in the small profile decrease
    # the threshold. Larger internal totals for the low side are tried first.
    return tuple(sorted(orders(r), key=lambda w: -sum(w[:x])))


@lru_cache(maxsize=12000)
def table(n, r, x, X, right):
    """Bit i denotes permission to use internal score word i from the menu."""
    rows = []
    for index, w in enumerate(menu(r, x)):
        v = tuple(r-1-i for i in reversed(w)) if right else w
        p = tuple(a-b for a, b in zip(X, v))
        if min(p) >= 0 and max(p) <= n-r:
            rows.append((p, 1 << index))
    valid = sum(bit for _, bit in rows)
    masks = []
    for j in range(1, len(X)):
        allowed = [0]*(j*len(X)+1)
        for p, bit in rows:
            allowed[sum(min(z, j) for z in p)] |= bit
        for t in range(1, len(allowed)):
            allowed[t] |= allowed[t-1]
        masks.append(allowed)
    return valid, masks


@lru_cache(maxsize=40000)
def allow(n, r, x, X, right, requirements):
    # Larger entries can only give saturated clipping terms here.
    # An overly restrictive choice would just forgo a sufficient test.
    if max(X) <= n-r:
        stop = r+len(X)-2
        if X[-1] > stop:
            X = tuple(min(v, stop) for v in X)
    valid, masks = table(n, r, x, X, right)
    for cap, options in zip(requirements, masks):
        if cap < 0:
            return 0
        if cap < len(options):
            valid &= options[cap]
    return valid


@lru_cache(maxsize=20000)
def caps(d, i):
    a = H(d)
    return tuple(v-a[i] for v in a[i+1:])


def height(n, r, A, B):
    """Find a mixed split, then verify the winning choice without bit masks."""
    a, b = H(A), H(B)
    best = n*n
    selected = None
    for x in range(1, r):
        y = r-x
        c = a[x]+b[y]
        if c-x*y >= best:
            continue
        valid = allow(n, r, x, A[:x], False, caps(B, y))
        if not valid:
            continue
        valid &= allow(n, r, x, B[:y], True, caps(A, x))
        if valid:
            w = menu(r, x)[(valid & -valid).bit_length()-1]
            threshold = c+comb(x, 2)-sum(w[:x])
            if threshold < best:
                best = threshold
                selected = (x, y, w)
    if selected is not None:
        x, y, w = selected
        p = tuple(A[i]-w[i] for i in range(x))
        q = tuple(B[i]-(r-1-w[r-1-i]) for i in range(y))
        if (min(p+q) < 0 or max(p+q) > n-r or best != a[x]+sum(q)
                or best != b[y]+sum(p)
                or any(a[x+j]-a[x] < sum(min(t, j) for t in q) for j in range(1, y))
                or any(b[y+j]-b[y] < sum(min(t, j) for t in p) for j in range(1, x))):
            raise ArithmeticError("invalid mixed split")
    return best


@lru_cache(maxsize=50000)
def shape(A, B, k, m):
    """Find a feasible Ferrers diagram. Optimality is not required."""
    a, b = H(A), H(B)
    r = len(a)
    best = ()
    for start in range(1, min(m, a[1])+1):
        p, caps = [], list(b)
        w = start
        for i in range(k):
            if i+1 < r:
                w = min(w, a[i+1]-sum(p))
            for j in range(1, r):
                if caps[j] < j:
                    w = min(w, caps[j])
            if w <= 0:
                break
            p.append(w)
            for j in range(1, r):
                caps[j] -= min(j, w)
        if (sum(p) > sum(best) and
                all(sum(p[:j]) <= a[j] and sum(min(t, j) for t in p) <= b[j]
                    for j in range(1, r))):
            best = tuple(p)
    return best


@lru_cache(maxsize=5000)
def detach(A, m):
    """Options for a transitive block cut out of the known lower head."""
    out = []
    for x in range(len(A)+1):
        for ids in combinations(range(len(A)), x):
            scores = tuple(z-x for i, z in enumerate(A) if i not in ids)
            slack = H(scores)
            if min(slack) < 0:
                continue
            bound = x-1+max(j-t for j, t in enumerate(slack))
            extreme = tuple(range(x-1, -1, -1))
            candidates = ([extreme] if all(0 <= A[i]-v <= m for i, v in zip(ids, extreme))
                          else permutations(range(x)))
            for ranks in candidates:
                p = tuple(A[i]-v for i, v in zip(ids, ranks))
                if any(t < 0 or t > m for t in p):
                    continue
                cols = tuple(sum(min(t, j) for t in p) for j in range(1, len(A)+1))
                out.append((sum(p), bound, cols, ids, ranks, p))
    return out


def star_options(A, B, k, m, h):
    """The final entry must exceed the bound for a candidate star to work."""
    b = H(B)
    for weight, bound, cols, ids, ranks, p in detach(A, m):
        q = h-weight
        if not 0 <= q <= m:
            continue
        if all(w+min(j, q) <= b[j] for j, w in enumerate(cols, 1)):
            yield bound+q, ids, ranks, p, q


def starcap(A, B, k, m, h, stop=0):
    best = k+m-1
    for value, *_ in star_options(A, B, k, m, h):
        if value < stop:
            return value
        best = min(best, value)
    return best


def arms(k, D, h, cap):
    """Sorted prefixes ending at the required slack and respecting the star cap."""
    if D[-1] > cap:
        return
    def visit(d, t):
        i = len(d)
        if i == k:
            if t == h:
                yield d
            return
        lo = max(d[-1], i+h-t)
        hi = min(cap, (comb(k, 2)-comb(i, 2)+h-t)//(k-i))
        for x in range(lo, hi+1):
            yield from visit(d+(x,), t+x-i)
    yield from visit(D, H(D)[-1])


def fits(p, B):
    return all(sum(min(v, j) for v in p) <= H(B)[j] for j in range(1, len(B)+1))


def covered(n, D, B, h):
    """Try a directly verified first-ballot order on the smaller side."""
    k = len(D)
    m = n-k
    if k <= 5:
        for w in orders(k):
            p = tuple(x-z for x, z in zip(D, w))
            if min(p) >= 0 and max(p) <= m and fits(p, B):
                return True  # every permutation of w has been checked
    for p in ferrers(k, m, h):
        if not fits(p, B):
            continue
        residual = tuple(x-y for x, y in zip(reversed(D), p))
        v = fixed(residual)
        if v:
            if v[0] != list(range(1, k+1)) or labelled_scores(v) != residual:
                raise ArithmeticError("wrong order or degrees")
            return True
    return False


def smallest_final(A, k, h):
    """Lower bound on the final entry from the required remaining mean."""
    return max(A[-1], 1+(comb(k, 2)+h-sum(A)-1)//(k-len(A)))


def one_recipient(n, X, Y, h):
    """Cut one position earlier, with just one designated large-side donor."""
    t = len(X)
    s = H(X)[-1]
    if s > min(h, t) or max(X) > t:
        return False
    m = n-t
    if smallest_final(Y, m, s) < s+max(j-v for j, v in enumerate(H(Y))):
        return False
    # These are degrees in the small block after removing one cross
    # victory from each of its s highest original scores.
    internal = tuple(v-int(i < s) for i, v in enumerate(reversed(X)))
    votes = fixed(internal)
    return (votes is not None and votes[0] == list(range(1, t+1))
            and labelled_scores(votes) == internal)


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


def check_extra(n, D, args, data):
    """For one compatible tail, replay the sufficient test on actual ballots."""
    m, Y, h, cap = args
    other = next(arms(m, Y, h, min(cap,n-1-D[-1])), None)
    if other is None:
        return False
    y, ids, word = data
    k = len(D)
    from lift import join
    target = D+tuple(n-1-x for x in reversed(other))
    labels = tuple(range(n-1,n-1-y,-1))+ids
    rest = tuple(range(k,n-y))
    p = tuple(target[i]-s for i,s in zip(labels,word))
    sub = tuple(target[i]-k-y+sum(z>=n-y-i for z in p) for i in rest)
    if not landau(target) or not landau(sub):
        raise ArithmeticError("invalid extra split")
    v = join(fixed(word),profile(sub),p)
    order = labels+rest
    votes = [[order[i-1]+1 for i in row] for row in v]
    if labelled_scores(votes) != target:
        raise ArithmeticError("incorrect extra profile")
    return True


def low_options(d, total, cap, length):
    allowed = []
    for mode in (False, True):
        v = near(d, sum(d)-total if mode else total, cap, mode)
        if v is not None and v not in allowed and max(t-p for t,p in zip(d,v)) < length:
            allowed.append(v)
    return allowed


def second_mix(n, r, A, B, budget):
    """Use more than r outer positions. Verify exactly the ordering needed."""
    a, b = H(A), H(B)
    for x in range(1, r):
        for y in range(r-x, r):
            width = x+y
            m = n-width
            first = max(a[x], b[y])
            if first > budget:
                continue
            for z in range(first, min(budget, first+2)+1):
                X = low_options(A[:x], z-b[y], m, width)
                Y = low_options(B[:y], z-a[x], m, width)
                for p in X:
                    if any(sum(min(w,t) for w in p) > b[y+t]-b[y] for t in range(1, r-y)):
                        continue
                    for q in Y:
                        if any(sum(min(w,t) for w in q) > a[x+t]-a[x] for t in range(1, r-x)):
                            continue
                        rows = [(m-w, width-1-u+w, n-1-i) for i,(w,u) in enumerate(zip(q,B))]
                        rows.extend((w, u-w, i) for i,(w,u) in enumerate(zip(p,A)))
                        for sign in (1, -1):
                            seq = sorted(rows,key=lambda t:(-t[0], sign*t[1]))
                            word = tuple(t[1] for t in seq)
                            v = fixed(word)
                            if v is None:
                                continue
                            if (v[0] != list(range(1,width+1)) or labelled_scores(v) != word
                                    or a[x]+sum(q)!=z or b[y]+sum(p)!=z or
                                    min(p+q)<0 or max(p+q)>m):
                                raise ArithmeticError("second mixed certificate")
                            return seq
    return None


def groups(n, r, stats, wider=False, interval=None):
    """Reduce all feasible full score lists to pairs of short and long prefixes."""
    ends = heads(n, r)
    stats['heads'] = len(ends)
    total = comb(n, 2)
    for i, A in enumerate(ends):
        if interval is not None and not interval[0] <= i < interval[1]:
            continue
        for B in ends[i:]:
            if A[-1]+B[-1] >= n or A[0] == B[0] == 1:
                continue
            if (sum(A)+(r-1)*(n-1)-sum(B)+A[-1]*(n-2*r+2) > total or
                    sum(B)+(r-1)*(n-1)-sum(A)+B[-1]*(n-2*r+2) > total):
                continue
            stats['endpoint pairs'] += 1
            ub = height(n, r, A, B)-1
            if ub < 1:
                continue
            for k in range(r, n-r+1):
                m = n-k
                if (k > r and A[-1] >= k) or (m > r and B[-1] >= m):
                    continue
                lo = max(1, sum(A)+A[-1]*(k-r+1)-comb(k, 2),
                         sum(B)+B[-1]*(m-r+1)-comb(m, 2))
                end = min(ub, k*m//2)
                if k > r:
                    end = min(end, H(A)[-1]+(k-r+1)//2)
                if m > r:
                    end = min(end, H(B)[-1]+(m-r+1)//2)
                if lo > end:
                    continue
                stats['cuts'] += 1
                X, Y, K, M = (A, B, k, m) if k <= m else (B, A, m, k)
                for h in range(end, lo-1, -1):
                    last = smallest_final(X, K, h)
                    other = smallest_final(Y, M, h)
                    if last+other >= n:
                        continue
                    cap = starcap(X, Y, K, M, h, last)
                    if cap < last:
                        stats['stars'] += 1
                        continue
                    cap2 = starcap(Y, X, M, K, h, other)
                    if cap2 < other:
                        stats['stars'] += 1
                        continue
                    if h <= sum(shape(A, B, k, m)) or h <= sum(shape(B, A, m, k)):
                        stats['diagrams'] += h-lo+1
                        break
                    if one_recipient(n, X, Y, h) or one_recipient(n, Y, X, h):
                        stats['one recipient'] += 1
                        continue
                    if wider and r >= 6 and second_mix(n,r,X,Y,h):
                        stats['second mixed'] += 1
                        continue
                    small = list(arms(K, X, h, min(cap, n-1-other)))
                    stats['short prefixes'] += len(small)
                    rest = [p for p in small if not covered(n, p, Y, h)]
                    if rest and wider:
                        unresolved = []
                        for d in rest:
                            data = extra(n, d, Y)
                            if data is None:
                                unresolved.append(d)
                                continue
                            stats['extra'] += 1
                            if stats['extra'] <= 25 or stats['extra'] % 100 == 0:
                                if check_extra(n, d, (M, Y, h, cap2), data):
                                    stats['extra replays'] += 1
                        rest = unresolved
                    if rest:
                        stats['uncovered short prefixes'] += len(rest)
                        yield rest, (M, Y, h, cap2)


def certify(n, r, out=None, wider=False, interval=None):
    if not 2*r <= n <= 33 or r not in (3, 4, 5, 6) or n-r > 27:
        raise ValueError("use 3 to 6 positions and a premise through at most 27")
    stats = Counter()
    digest = sha256()
    # The unmodified or earlier star may have n-r opponents. After
    # detaching at least one candidate, a double designation requires
    # opposed splits through half of n-r-2.
    for m in range(2, max((n-r)//3, (n-r-2)//2)+1):
        for d in sequences(m):
            for k in range(1, m):
                opposed(d, k)
                stats['opposed'] += 1
    for prefixes, args in groups(n, r, stats, wider, interval):
        for other in arms(*args):
            tail = tuple(n-1-x for x in reversed(other))
            for d in prefixes:
                if d[-1] > tail[0]:
                    continue
                candidate = d+tail
                data = bytes(candidate)
                if out is not None:
                    out.write(data)
                elif labelled_scores(profile(candidate)) != candidate:
                    raise ArithmeticError("unverified residual")
                digest.update(data)
                stats['residuals'] += 1
    stats.setdefault('residuals', 0)
    status = 'EXPORTED' if out is not None else 'PASS'
    if interval is not None:
        status = f"RANGE {interval[0]} {interval[1]} {status}"
    print(f"{status} m={n}, X-ray premise through {n-r}, {dict(stats)}")
    if stats["residuals"]:
        print(f"SHA256 {digest.hexdigest()}")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("r", type=int)
    parser.add_argument("--write")
    parser.add_argument("--wider", action="store_true")
    parser.add_argument("--interval", nargs=2, type=int)
    args = parser.parse_args()
    if args.write:
        with open(args.write, 'wb') as out:
            certify(args.n, args.r, out, args.wider, args.interval)
    else:
        certify(args.n, args.r, wider=args.wider, interval=args.interval)
