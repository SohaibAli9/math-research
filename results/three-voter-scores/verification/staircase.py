#!/usr/bin/env python3
"""Binary X-ray with two equal staircases and an arbitrary zero plateau."""
from argparse import ArgumentParser
from collections import Counter
import json

from two_levels import check, flip
from verify import labelled_scores


def orient(n, edges):
    """Orient the cycles of a 2-regular multigraph, allowing loops."""
    incident = [[] for _ in range(n)]
    for h, (a, b) in enumerate(edges):
        check(0 <= min(a, b) <= max(a, b) < n, "endpoint range")
        incident[a].append((b, h))
        incident[b].append((a, h))
    check(len(edges) == n and all(len(v) == 2 for v in incident), "degree ledger")
    used = set()
    f = [-1]*n
    for i in range(n):
        while f[i] < 0:
            j, h = next((y, k) for y, k in incident[i] if k not in used)
            used.add(h)
            f[i] = j
            i = j
    check(sorted(f) == list(range(n)), "cycle orientation")
    return f


def border(a, j):
    """The lower a sums, with endpoint multiplicities dictated by a phase."""
    eta = 1-a % 2
    t = (a+eta-1)//2
    check(0 <= j <= t, "phase index")
    if not a:
        return []
    # Starting with the middle zero run, add the two deviations +1,-1
    # at the two ends of the word at each iteration.
    f = list(range(j+1-eta))
    for _ in range(t-j):
        m = len(f)
        f = orient(m+2, [(i, f[i]+2) for i in range(m)]+[(0, 1), (m, m+1)])
    f = list(range(j))+[i+j for i in f]
    check(len(f) == a, "auxiliary order")
    edges = [(i, a+f[a-1-i]-i) for i in range(a)]
    # Directly compare the endpoint counts with the periodic formula.
    h = a+eta
    S = set(range(0, 2*j+1, 2)) | set(range(2*j+1, 2*t, 2))
    wanted = Counter(range(a-eta))+Counter(range(a+eta))
    for x in S:
        wanted[x] -= 1
        wanted[x+a-eta] += 1
    check(Counter(x for e in edges for x in e) == +wanted, "lower endpoints")
    check(sorted(map(sum, edges)) == list(range(a, 2*a)), "lower sums")
    return edges


def staircase(a, u):
    """Return a permutation with deviations a,...,1, (u+1) zeros, -1,...,-a."""
    if a < 0 or u < 0:
        raise ValueError("use nonnegative a and u")
    n = 2*a+u+1
    eta = 1-a % 2
    h = a+eta
    t = (h-1)//2
    z = ((u-1)*(t+1)) % h
    j, k = min(z, t), max(0, z-t)
    check((2*(j+k)+1-u) % h == 0, "reflection phase")
    S = set(range(0, 2*j+1, 2)) | set(range(2*j+1, 2*t, 2))
    R = set(range(0, 2*k+1, 2)) | set(range(2*k+1, 2*t, 2))
    check({(u-v) % h for v in S} == R, "reflection of active residues")
    edges = border(a, j)
    for i in range(a, a+u+1):
        r = a if (i-a) % h in S else eta
        edges.append((i-r, i+r))
    edges.extend((n-1-x, n-1-y) for x, y in border(a, k))
    f = orient(n, edges)
    diagonal = sorted(i+v for i, v in enumerate(f))
    e = list(range(a, 0, -1))+[0]*(u+1)+list(range(-1, -a-1, -1))
    check(diagonal == [2*i+t for i, t in enumerate(e)], "staircase X-ray")
    return f


def ballots(a, u):
    f = staircase(a, u)
    n = len(f)
    order = sorted(range(n), key=lambda x: x+f[x])
    d = [x+f[x]-i for i, x in enumerate(order)]
    votes = [list(range(1, n+1))]+[[i+1 for i in sorted(range(n), key=r.__getitem__, reverse=True)]
                                      for r in (order, [f[x] for x in order])]
    check(labelled_scores(votes) == tuple(d), "staircase ballots")
    return d, votes


def regular_swap(p, q, z):
    """Regular odd profile with a q-block losing to an adjacent p-block, then flip."""
    n = p+q+z
    h = n//2
    a = p+q-h-1
    if not (n % 2 and a >= 0 and min(p, q) and z >= max(p, q)):
        raise ValueError("use odd total, p+q >= (n+1)/2, z >= max(p,q)")
    w = 2*a+1
    u, v = q-w, p-w
    check(min(u, v) >= 0 and z == w+u+v, "group parameters")
    Q, P = staircase(a, u), flip(staircase(a, v))
    R = list(range(u))+[u+(j+a) % w for j in range(w)]+list(range(u+w, z))
    X = list(range(n))
    Y = [z+x for x in Q]+[z+q+x for x in P]+R
    Z = [3*h-x-y for x, y in zip(X, Y)]
    check(sorted(Y) == sorted(Z) == X, "baseline ranks")
    check(min(Y[q:q+p]) > max(Y[:q]) and max(Z[q:q+p]) < min(Z[:q]), "crossing")
    A = list(range(p, p+q))+list(range(p))+list(range(p+q, n))
    return [[i+1 for i in sorted(range(n), key=r.__getitem__, reverse=True)] for r in (A, Y, Z)]


def test(through):
    count = covers = swaps = 0
    for a in range((through+1)//2):
        eta = 1-a % 2
        h = a+eta
        for j in range((h-1)//2+1):
            border(a, j)
            covers += 1
        for u in range(through-2*a):
            ballots(a, u)
            count += 1
    print(f"PASS {count} staircase profiles through {through}, {covers} boundary phases", flush=True)
    for n in range(3, through+1, 2):
        h = n//2
        for p in range(1, h+1):
            for q in range(max(1, h+1-p), h+1):
                z = n-p-q
                if z < max(p, q):
                    continue
                votes = regular_swap(p, q, z)
                check(labelled_scores(votes) == (h+p,)*q+(h-q,)*p+(h,)*z, "swapped degrees")
                swaps += 1
    print(f"PASS {swaps} three-level block swaps through {through}")


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=71)
    parser.add_argument("--example", type=int, nargs=2)
    args = parser.parse_args()
    if args.example:
        d, v = ballots(*args.example)
        print(json.dumps(dict(scores=d, ballots=v)))
    else:
        test(args.through)
