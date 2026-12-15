#!/usr/bin/env python3
"""Construct unit profiles using adjacent block exchanges in a regular profile.

For h=floor(n/2) and all target scores within integer distance B of both
central integers, h >= 350*B**4 suffices (B >= 1). The construction can also
succeed on smaller inputs. Every plan is checked as an integer identity.
"""
import argparse
from collections import Counter
from dataclasses import dataclass
import json
from math import gcd
from random import Random

from rotations import regular
from verify import landau, verify


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def mass(values):
    return sum(k*v for k, v in values.items())


def subwalks(values, B):
    """Split nonzero steps into bounded excursions, followed by at most one open path."""
    ups = [k for k in values if k > 0 for _ in range(values[k])]
    downs = [k for k in values if k < 0 for _ in range(values[k])]
    levels, steps = [0], []
    index = {0: 0}
    pieces = []
    while ups or downs:
        z = ups.pop() if ups and (not downs or levels[-1] < B) else downs.pop()
        v = levels[-1]+z
        check(0 <= v <= 2*B, "unbounded partial sum")
        if v not in index:
            index[v] = len(levels)
            levels.append(v)
            steps.append(z)
        else:
            start = index[v]
            circuit = steps[start:]+[z]
            j = levels.index(min(levels[start:]), start)-start
            pieces.append(tuple(circuit[j:]+circuit[:j]))
            for deleted in levels[start+1:]:
                del index[deleted]
            del levels[start+1:]
            del steps[start:]
    if steps:
        pieces.append(tuple(steps))
    check(all(len(piece) <= 2*B+1 for piece in pieces), "long component")
    return pieces


@dataclass
class Stock:
    p: int
    q: int
    length: int

    def complete(self):
        """Fill unused primary steps with a two-block exchange and at most one longer path."""
        if not self.length:
            return []
        p, q = self.p, self.q
        if not p:
            return [((1,), self.length)]
        g, d = p+q, gcd(p, q)
        m = g//d
        out = []
        size = self.length
        if size % g:
            t, rem = divmod(size, m)
            c = t % d
            check(not rem and c and t >= d*(m-1)+c, "incomplete primary residue")
            path = []
            for i in range(m):
                path.append(c+i*p % g)
                if i < m-1:
                    path.append((i+1)*p % g)
            size -= sum(path)
            out.append((tuple(path), 1))
        check(size >= 0 and not size % g, "primary remainder")
        if size:
            out.append(((q, p), size//g))
        return out

    def absorb(self, word, reverse):
        """Produce one path for an excursion or an open last piece if supplies permit."""
        p, q = self.p, self.q
        end = bool(sum(word))
        even = end and reverse
        if not p:
            path, height = [], 0
            for z in word:
                height += z
                path.extend([1, height])
            if not even:
                path.pop()
            if sum(path)-len(word) > self.length:
                return None
        else:
            g = p+q
            m = g//gcd(p, q)
            L = len(word)*(m+1)
            # When the last position has odd index its weight is one.
            # For the even ending, a virtual next weight must be one.
            origin = L+int(even)
            path = []
            height = used = normal = 0
            for i in range(1, L+1):
                u = 1+((i-origin)*p) % g
                if u == 1 and used < len(word):
                    height += word[used]
                    used += 1
                else:
                    height += (normal+1)*p % g-normal*p % g
                    normal += 1
                path.extend((u, height))
            check(used == len(word) and normal % m == 0 and height == sum(word),
                  "wrong primary walk")
            if not even:
                path.pop()
            remainder = self.length-(sum(path)-len(word))
            check(remainder % m == 0, "primary path count")
            if remainder < 0 or (remainder % g and remainder < g*(m-1)):
                return None
        self.length -= sum(path)-len(word)
        return tuple(path)


def stocks(values, B):
    """Set aside complete rotations, leaving at most 3B^2 nonzero steps."""
    counts = values.copy()
    bins = [Stock(0, 0, counts.pop(0, 0))]
    for sign in (1, -1):
        while True:
            x = min((k*sign for k, v in counts.items() if k*sign > 0 and v >= B), default=0)
            if not x:
                break
            y = min((-k*sign for k, v in counts.items() if k*sign < 0 and v >= x), default=0)
            if not y:
                break
            p, q = (x, y) if sign > 0 else (y, x)
            reps = min(counts[p]//q, counts[-q]//p)
            check(reps > 0, "empty rotation")
            counts[p] -= reps*q
            counts[-q] -= reps*p
            bins.append(Stock(p, q, reps*(p+q)))
    check(len(bins) <= 4*B+1 and counts.total() <= 3*B*B, "stock bound")
    return counts, bins


def half(values, B, reverse):
    """Return closed paths and an optional prescribed boundary edge."""
    remaining, bins = stocks(values, B)
    pieces = subwalks(remaining, B)
    closed, bridge = [], ()
    for word in sorted(pieces, key=lambda x: -len(x)):
        for stock in sorted(bins, key=lambda v: -v.length):
            path = stock.absorb(word, reverse)
            if path is not None:
                if sum(word):
                    check(not bridge, "multiple open pieces")
                    bridge = path
                else:
                    closed.append((path, 1))
                break
        else:
            check(values.total() < 350*B**4, "failed guaranteed size bound")
            return None
    for stock in bins:
        closed.extend(stock.complete())
    return closed, bridge


def split(values):
    """Separate the two halves with opposite total shifts of size at most 2B."""
    n = values.total()
    h = n//2
    cut = n-h
    left = Counter()
    room = cut
    for x in sorted(values):
        left[x] = min(room, values[x])
        room -= left[x]
        if not room:
            break
    right = values-left
    need = h*cut-mass(left)
    while need > 0:
        u, v = min(left), max(right)
        check(u < v, "cannot balance the two halves")
        t = min(left[u], right[v], (need+v-u-1)//(v-u))
        left[u] -= t
        left[v] += t
        right[u] += t
        right[v] -= t
        if not left[u]:
            del left[u]
        if not right[v]:
            del right[v]
        need -= t*(v-u)
    x = Counter({z-h: t for z, t in left.items()})
    y = Counter({(n-1)//2-z: t for z, t in right.items()})
    check(mass(x) == mass(y) == -need, "opposite shifts")
    return x, y


def confirm(n, paths, target):
    """Compressed exact check. Repetitions never need to be expanded."""
    h, cut = n//2, (n+1)//2
    pos = 0
    result = Counter()
    for path, reps in paths:
        check(min(path) >= 0 and reps > 0 and sum(path) > 0, "invalid block weights")
        if pos < cut < pos+reps*sum(path):
            check(reps == 1, "repeated path crosses boundary")
        for i, size in enumerate(path):
            if not size:
                continue
            before = path[i-1] if i else 0
            after = path[i+1] if i+1 < len(path) else 0
            check(not after or size+after <= h, "exchange spans too many positions")
            check(not pos < cut < pos+size, "cluster split by ballot break")
            base = h if pos < cut else (n-1)//2
            result[base+after-before] += size*reps
            pos += size
        pos += (reps-1)*sum(path)
    check(result == target and pos == n, "compressed score mismatch")


def plan(values):
    """Input Counter mapping scores to multiplicities. Return None outside successful cases."""
    n = values.total()
    if not values or min(values.values()) < 1 or mass(values) != n*(n-1)//2:
        raise ValueError("check the scores and multiplicities")
    B = max(n//2-min(values), max(values)-(n-1)//2)
    if not B:
        return [((1,), n)]
    if n//2 < 6*B:
        return None
    x, y = split(values)
    check(0 <= mass(x) <= 2*B, "boundary imbalance")
    a, b = half(x, B, False), half(y, B, True)
    if a is None or b is None:
        return None
    lhs, l = a
    rhs, r = b
    if mass(x):
        check(l[-1] == 1 and r[-1] == mass(x), "incompatible boundary")
        lhs.append((l+r[::-1], 1))
    out = lhs+[(w[::-1], c) for w, c in reversed(rhs)]
    confirm(n, out, values)
    return out


def votes(scores, paths):
    n = len(scores)
    h, cut = n//2, (n+1)//2
    ballots = regular(h)
    if n % 2 == 0:
        ballots = [[x-int(x > h) for x in row if x != h] for row in ballots]
    ranks = [[0]*n for _ in range(3)]
    for v, row in enumerate(ballots):
        for j, x in enumerate(reversed(row)):
            ranks[v][x] = j
    pos = 0
    for path, reps in paths:
        for _ in range(reps):
            endpoints = [pos]
            for w in path:
                endpoints.append(endpoints[-1]+w)
            # Ensure the unique possible edge across the break goes in ballot 1.
            pivot = endpoints.index(cut)-1 if pos < cut < endpoints[-1] else 0
            for i, (x, y) in enumerate(zip(path, path[1:])):
                if not x or not y:
                    continue
                a, b, c = endpoints[i:i+3]
                q = ranks[(i-pivot) % 2]
                for j in range(a, b):
                    q[j] += y
                for j in range(b, c):
                    q[j] -= x
            pos = endpoints[-1]
    result = [[i+1 for i in sorted(range(n), key=q.__getitem__, reverse=True)] for q in ranks]
    verify(scores, result)
    return result


def examples():
    # The large cases have deliberately awkward multiplicities and are
    # checked by compressed integer arithmetic, with no quadratic ballot list.
    rng = Random(261215764)
    count = 0
    for B in range(1, 21):
        for parity in (0, 1):
            h = 350*B**4
            n = 2*h+parity
            for _ in range(12):
                d = Counter()
                if not parity:
                    d[h] = d[h-1] = h
                else:
                    d[h] = n
                for _ in range(25):
                    i, j = rng.choice(list(+d)), rng.choice(list(+d))
                    if i == j and d[i] < 2:
                        continue
                    s = min(rng.randint(1, B), i-(h-B), (n-1)//2+B-j)
                    if s <= 0:
                        continue
                    mult = rng.randint(1, max(1, min(d[i],d[j])//2))
                    d[i] -= mult
                    d[j] -= mult
                    d[i-s] += mult
                    d[j+s] += mult
                paths = plan(+d)
                check(paths is not None, "large example failed")
                count += 1
    print(f"PASS {count} compressed near-mean constructions through B=20", flush=True)
    tested = bridges = odd = even = 0
    for n in range(24, 150):
        h = n//2
        for _ in range(16):
            vals = [h]*(n-h)+[(n-1)//2]*h
            for _ in range(n//2):
                i, j = rng.sample(range(n), 2)
                if vals[i] > h-4 and vals[j] < (n-1)//2+4:
                    vals[i] -= 1
                    vals[j] += 1
            d = tuple(sorted(vals))
            paths = plan(Counter(d))
            if paths is None:
                continue
            votes(d, paths)
            tested += 1
            bridges += bool(mass(split(Counter(d))[0]))
            odd += n % 2
            even += 1-n % 2
    print(f"PASS {tested} full profiles ({odd} odd, {even} even, {bridges} positive cut sums)")


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("scores", type=int, nargs="*")
    args = parser.parse_args()
    if args.scores:
        if not landau(args.scores):
            parser.error("not a score list")
        p = plan(Counter(args.scores))
        if p is None:
            parser.error("no path witness from this construction")
        print(json.dumps(dict(scores=args.scores, ballots=votes(args.scores, p))))
    else:
        examples()
