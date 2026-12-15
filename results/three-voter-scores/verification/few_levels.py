#!/usr/bin/env python3
"""A construction for scores near the mean using the number of distinct levels."""
import argparse
from collections import Counter
import json
from math import gcd
from random import Random

from packets import divide_up, weights
from walks import check, confirm, landau, mass, split, stocks, subwalks, votes


def short_path(values, B, p, q, reverse):
    """Use one periodic walk for all waits. Correct its drift in whole periods."""
    R = mass(values)
    L = values.total()
    k = len(+values)
    check(0 < L and 0 <= R <= 2*B and 1 <= min(p, q) <= max(p, q) <= B,
          "path input")
    d, g = gcd(p, q), p+q
    m = g//d
    inverse = pow(p//d, -1, m)
    groups = [(t, w) for t, count in sorted(values.items())
              for w in weights(count, d, g)]
    P = len(groups)
    check(g*P <= 2*L+d*g*k, "packet count")
    U = sum(t for t, _ in groups)
    check((R-U) % d == 0 and abs(R-U) <= (k*d+2)*B, "packet drift")
    final = (P+((R-U)//d)*inverse) % m
    even = bool(R and reverse)
    origin = final+int(even)
    height = 0
    path = []

    def step(t):
        nonlocal height
        i = len(path)//2+1
        height += t
        check(0 <= height <= 13*B, "height")
        path.extend((1+((i-origin)*p) % g, height))

    for _ in range(divide_up(4*B, p)):
        step(p)
    z = (R-U)//g
    groups.extend([(g if z > 0 else -g, 0)]*abs(z))
    pos = [(t, w) for t, w in groups if t > 0]
    neg = [(t, w) for t, w in groups if t < 0]
    total = wait = 0
    while pos or neg:
        t, w = pos.pop() if pos and (total <= 0 or not neg) else neg.pop()
        total += t
        check(-2*B <= total <= 2*B, "packet ordering")
        if w:
            j = len(path)//2+1
            r = (origin+(w-1)//d*inverse-j) % m
            for _ in range(r):
                step((wait+1)*p % g-wait*p % g)
                wait += 1
            step(t)
            check(path[-2] == w, "incorrect packet width")
        else:
            changed = False
            for i in range(m):
                x = (i+1)*p % g-i*p % g
                if not changed and x*t < 0:
                    x += t
                    changed = True
                step(x)
            check(changed, "correction period")
    check(total == U+z*g and height <= 9*B, "terminal drift")
    floor = divide_up(10*B, d)
    r = floor+(final-len(path)//2-floor) % m
    a, rem = divmod(R-height+r*q, g)
    b = r-a
    check(not rem and min(a, b) >= 0, "tail counts")
    for _ in range(r):
        if a and (height < B or not b):
            step(p)
            a -= 1
        else:
            step(-q)
            b -= 1
    check(a == b == 0 and height == R, "tail endpoint")
    check(len(path)//2*d <= 21*B+2*L+3*B*k*d, "step count")
    if not even:
        check(path[-2] == 1, "incorrect odd ending")
        path.pop()
    check(sum(path)*d <= 315*B*B+30*B*L+45*B*B*k*d, "path cost")
    return tuple(path)


def side(values, B, reverse):
    residual, supplies = stocks(values, B)
    K = len(+values)
    check(len(supplies) <= 2*K+1 and residual.total() <= 4*K*B, "few-level bounds")
    if not residual.total():
        return [w for s in supplies for w in s.complete()], ()
    closed, bridge = [], ()
    for s in sorted(supplies, key=lambda a: -a.length):
        if not s.length:
            continue
        if s.p:
            w = short_path(residual, B, s.p, s.q, reverse)
            g = s.p+s.q
            m = g//gcd(s.p, s.q)
            left = s.length-sum(w)+residual.total()
            check(left % m == 0, "remainder modulus")
            if left < 0 or left % g and left < g*(m-1):
                continue
            s.length = left
        else:
            word = [z for w in subwalks(residual, B) for z in w]
            w = s.absorb(word, reverse)
            if w is None:
                continue
        if mass(values):
            bridge = w
        else:
            closed.append((w, 1))
        break
    else:
        check(values.total() < 1500*K*K*B*B, "miss at proved size")
        return None
    closed.extend(w for s in supplies for w in s.complete())
    return closed, bridge


def plan(values):
    """Return a checked compressed plan. May also work outside the theorem."""
    n = values.total()
    if not values or min(values.values()) < 1 or mass(values) != n*(n-1)//2:
        raise ValueError("check scores and multiplicities")
    B = max(n//2-min(values), max(values)-(n-1)//2)
    if not B:
        return [((1,), n)]
    if n//2 < 15*B:
        return None
    x, y = split(values)
    a, b = side(x, B, False), side(y, B, True)
    if a is None or b is None:
        return None
    lhs, l = a
    rhs, r = b
    if mass(x):
        check(l[-1] == 1 and r[-1] == mass(x), "boundary")
        lhs.append((l+r[::-1], 1))
    out = lhs+[(w[::-1], c) for w, c in reversed(rhs)]
    confirm(n, out, values)
    return out


def audit(w, a, B, p, q, reverse):
    R = mass(a)
    tail = 1 if R and reverse else R
    check(w[-1] == (R if R and reverse else 1), "boundary")
    result = Counter()
    for x, y, z in zip((0,)+w, w, w[1:]+(tail,)):
        check(y >= 0 and y+z <= 15*B, "adjacent groups")
        if y:
            result[z-x] += y
    check(not a-result and set(result-a) <= {p, -q} and mass(result) == R,
          "decoded shifts")
    return result


def examples():
    rng = Random(261215764)
    count = full = big = 0
    for B in range(1, 21):
        for p in range(1, B+1):
            for q in range(1, B+1):
                for R in (0, 1, 2*B):
                    d = Counter({1: R+B*B, -B: B})
                    if (p+q+R) % 2:
                        d = Counter({-1: 3*B*B-R, B: 3*B})
                    for rev in (False, True):
                        w = short_path(d, B, p, q, rev)
                        audit(w, d, B, p, q, rev)
                        count += 1
    for _ in range(5000):
        B = rng.randint(1, 125)
        p, q = rng.randint(1, B), rng.randint(1, B)
        a = Counter()
        for _ in range(rng.randint(1, 30)):
            x, y = rng.randint(1, B), rng.randint(1, B)
            a[x] += y
            a[-y] += x
        a[1] += rng.randint(0, 2*B)
        a = +a
        rev = rng.randrange(2)
        audit(short_path(a, B, p, q, rev), a, B, p, q, rev)
        count += 1
    print(f"PASS {count} short schedules", flush=True)
    for B in range(1, 31):
        for epsilon in (0, 1):
            for K in range(4, 17):
                h = 1500*K*K*B*B
                d = Counter()
                d[h] += h+epsilon
                d[h-1+epsilon] += h
                for _ in range((K-2)//2):
                    i, j = rng.choice(list(+d)), rng.choice(list(+d))
                    t = min(rng.randint(1, B), i-(h-B), h-1+epsilon+B-j)
                    cap = min(d[i], d[j])//2
                    if t <= 0 or not cap:
                        continue
                    u = rng.randint(1, cap)
                    d[i] -= u
                    d[j] -= u
                    d[i-t] += u
                    d[j+t] += u
                check(len(+d) <= K and plan(+d), "bound test")
                big += 1
    print(f"PASS {big} compressed plans through B=30", flush=True)
    for B in range(1, 4):
        for p in range(1, B+1):
            for q in range(1, B+1):
                for R in (0, 1, 2*B):
                    a = Counter({1: R+B, -B: 1})
                    lhs = short_path(a, B, p, q, False)
                    rhs = short_path(a, B, q, p, True)
                    x = audit(lhs, a, B, p, q, False)
                    y = audit(rhs, a, B, q, p, True)
                    for parity in (0, 1):
                        h = max(15*B, x.total(), y.total())
                        n = 2*h+parity
                        lp, rp = n-h-x.total(), h-y.total()
                        target = Counter()
                        for z, count in x.items():
                            target[h+z] += count
                        for z, count in y.items():
                            target[(n-1)//2-z] += count
                        target[h] += lp
                        target[(n-1)//2] += rp
                        paths = [((1,), lp)] if lp else []
                        if R:
                            paths.append((lhs+rhs[::-1], 1))
                        else:
                            paths.extend(((lhs, 1), (rhs[::-1], 1)))
                        if rp:
                            paths.append(((1,), rp))
                        confirm(n, paths, target)
                        votes(tuple(sorted(target.elements())), paths)
                        full += 1
    print(f"PASS {full} directly checked profiles")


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
