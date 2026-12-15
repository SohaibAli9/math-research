#!/usr/bin/env python3
"""Check the two-pruning coefficients and the four-block argument independently."""
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb

from patterns import connected, SCALE
from structural import nested_profile, subtree_sizes
from verify import R, forests, require


def parts(*items):
    return tuple(sorted(items, reverse=True))


def three_blocks(n, sizes, nested):
    counts = Counter()
    for i, j in combinations(sorted(sizes), 2):
        inc = sizes[i] * sizes[j] - nested[i, j]
        if inc:
            require(i+j < n, (i, j, n))
            counts[parts(i, j, n-i-j)] += (
                Q(inc, n-i-j) * (Q(1, n-i) + Q(1, n-j)))
        if nested[i, j]:
            counts[parts(i, j-i, n-j)] += Q(nested[i, j], (n-i)*(n-j))
    for i, freq in sizes.items():
        if freq > 1:
            counts[parts(i, i, n-2*i)] += Q(2*comb(freq, 2), (n-2*i)*(n-i))
    return counts


def check_three(bound):
    seen = 0
    for n in range(1, bound+1):
        for tree in forests(n-1):
            t = (tree,)
            sizes = Counter(subtree_sizes(t)[1:])
            got = three_blocks(n, sizes, nested_profile(t))
            want = {la: n*v for la, v in R(t).items() if len(la) == 3}
            require(got == want, (t, got, want))
            seen += 1
    print(f"PASS three-block coefficients on all {seen} trees through {bound}")


@cache
def moment(n, indices):
    """Integral of a product of H_i against the root weight."""
    if not indices:
        return Q(1, n)
    i = indices[0]
    return (moment(n-i, indices[1:]) - moment(n, indices[1:])) / i


def four_term(k, d, i, j, sign, result):
    n = 2*k+d
    # Integral of P_k(P) equals the integral of P divided by n-k.
    both = moment(n, (i, j)) / (n-k)
    neither = moment(n, (k, i, j))
    require(both > 0 and neither > 0, (i, j, k))
    result[parts(i, j, k-i-j, k+d)] += sign*both
    result[parts(i, j, k, k+d-i-j)] += sign*neither
    for u, v in ((i, j), (j, i)):
        single = (moment(n-u, (v,))/(n-u-k) - moment(n, (v,))/(n-k)) / u
        require(single > 0, (k, d, u, v))
        result[parts(u, v, k-v, k+d-u)] -= sign*single


def check_four(bound):
    count = 0
    for k in range(5, bound+1):
        for i in range(2, (k-1)//2+1):
            for j in range(i, k-i):
                column = connected((k, ((i, ()), (j, ()))))
                for d in range(1, k):
                    n = 2*k+d
                    expected = Counter()
                    for a, b, sign in ((i, j, 1), (i, 1, -1), (1, j, -1), (1, 1, 1)):
                        four_term(k, d, a, b, sign, expected)
                    got = Counter()
                    for part, poly in column.items():
                        w = sum(part)
                        val = sum(Q(int(c), n-u) for u, c in enumerate(poly))
                        got[parts(*part, n-w)] += val / SCALE**3
                    require(got == expected, (i, j, k, d))
                    count += 1
    print(f"PASS four-block identities for {count} choices through k={bound}")


def check_elimination(bound):
    """Eliminate by actual equal monomials, without using the reflection proof."""
    tests = 0
    for k in range(3, bound+1):
        for d in range(1, k):
            rows = defaultdict(set)
            cols = defaultdict(set)
            for i in range(1, (k-1)//2+1):
                for j in range(i, k-i):
                    c = (i, j)
                    for u, v in (c, c[::-1]):
                        row = parts(u, v, k-v, k+d-u)
                        if k not in row and k+d not in row:
                            rows[row].add(c)
                            cols[c].add(row)
            active = deque(r for r, choices in rows.items() if len(choices) == 1)
            while active:
                row = active.popleft()
                if not rows[row]:
                    continue
                require(len(rows[row]) == 1, row)
                c, = rows[row]
                for r in cols[c]:
                    rows[r].remove(c)
                    if len(rows[r]) == 1:
                        active.append(r)
            require(all(d in c for s in rows.values() for c in s), (k, d))
            tests += 1
    print(f"PASS direct monomial elimination for {tests} choices through k={bound}")


if __name__ == "__main__":
    check_three(11)
    check_four(12)
    check_elimination(50)
