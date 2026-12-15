#!/usr/bin/env python3
"""Check exact algebraic identities against verification/verify.py."""
from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod

from verify import (Q, R, encode, forests, order, parents, record_counts,
                    require, threshold_counts)


def subtree_sizes(f):
    par = parents(f)
    sizes = [1] * len(par)
    for i in reversed(range(len(par))):
        if par[i] >= 0:
            sizes[par[i]] += sizes[i]
    return sizes


def recover_profile(n, r):
    """Recover order counts of all fringe subtrees of one rooted tree."""
    require(n >= 1 and r.get((n,)) == Fraction(1, n), (n, r))
    result = Counter({n: 1})
    for i in range(1, n // 2 + 1):
        j = n - i
        value = n * r.get((j, i), 0)
        if i == j:
            mult = value * j
            require(mult in (0, 1), (i, n, mult))
            result[i] = int(mult)
            continue
        options = []
        for b in (0, 1):
            a = (value - Fraction(b, i)) * j
            if a == int(a) and 0 <= a <= (n - 1) // i:
                options.append((int(a), b))
        if len(options) == 2:
            require(n % i == 0 and options == [(n // i - 1, 0), (0, 1)], options)
            options = [options[0 if r.get((i,) * (n // i)) else 1]]
        require(len(options) == 1, (i, n, options))
        result[i], result[j] = options[0]
    return +result


def check_profiles(limit=10):
    trees = 0
    pairs = 0
    for n in range(1, limit + 1):
        groups = {}
        for children in forests(n - 1):
            f = (children,)
            sizes = Counter(subtree_sizes(f))
            r = R(f)
            require(recover_profile(n, r) == sizes, encode(f))
            key = tuple(sorted(sizes.items()))
            if key in groups:
                pairs += groups[key]
            groups[key] = groups.get(key, 0) + 1
            trees += 1
    print(f"PASS R -> fringe size counts through n={limit} trees={trees} "
          f"pairs sharing a profile={pairs}")


def path(k):
    f = ()
    for _ in range(k):
        f = (f,)
    return f


def fork(a, b, c):
    require(a >= 1 and b >= c >= 1, (a, b, c))
    f = tuple(sorted(path(b) + path(c)))
    for _ in range(a):
        f = (f,)
    return f


def rising(x, n):
    return prod(range(x, x + n))


def jacobi_formula(a, b, c, t):
    terms = []
    for k in range(c + 1):
        u = rising(1 - t, k) * rising(t + a + k, c - k)
        weight = Fraction((a + 2 * k) * comb(b, k) * comb(c, k)
                          * factorial(a + k - 1) ** 2,
                          factorial(a + b + k) * factorial(a + c + k))
        terms.append(weight * u**2)
    return (Fraction(rising(t, a), factorial(a - 1))
            * rising(t + a + c, b - c) * sum(terms))


def value(coeffs, t):
    out = 0
    for c in reversed(coeffs):
        out = out * t + c
    return out


def check_forks(limit=16):
    total = 0
    for n in range(3, limit + 1):
        for a in range(1, n - 1):
            for c in range(1, (n - a) // 2 + 1):
                b = n - a - c
                f = fork(a, b, c)
                h = record_counts(f)
                require(len(h) == n + 1 and h[-1] == comb(b + c, c), f)
                zeros = {j for j in range(n) if value(h, -j) == 0}
                require(zeros == set(range(a)) | set(range(a + c, a + b)), f)
                for t in range(1, n + 2):
                    exact = Fraction(value(h, t), factorial(n))
                    require(jacobi_formula(a, b, c, t) == exact, (f, t))
                    if c == 1:
                        twig = (b + 1) * t**2 + 2 * a * t + a * (a + b)
                        closed = Fraction(rising(t, n - 1) * twig,
                                          factorial(n) * (t + a))
                        require(exact == closed, ("leaf", f, t))
                total += 1
    print(f"PASS two-leaf formula and real-root pattern through n={limit} trees={total}")


def check_first_order(limit=9):
    count = 0
    for n in range(limit + 1):
        for f in forests(n):
            target = Counter()
            for s in subtree_sizes(f):
                target[n - s] += factorial(n) // s
                target[n] -= factorial(n) // s
            got = {i: c for (i, j), c in threshold_counts(f).items() if j == 1}
            require(got == dict(target), f)
            count += 1
    print(f"PASS threshold coefficient [t] through n={limit} forests={count}")


def nested_profile(f):
    sizes = subtree_sizes(f)
    par = parents(f)
    pairs = Counter()
    for v, small in enumerate(sizes):
        w = par[v]
        while w > 0:  # skip the root, whose index in a tree is 0
            pairs[small, sizes[w]] += 1
            w = par[w]
    return pairs


def infer_nested(n, r, sizes):
    limit = max((i for i in sizes if i < n), default=0)
    require(3 * limit < n, (n, limit))
    nested = Counter()
    for s in range(2 * limit, 2, -1):
        for i in range(max(1, s - limit), (s + 1) // 2):
            j = s - i
            k = n - s
            scaled = n * k * r.get((k, j, i), 0)
            x, y = Fraction(1, n - i), Fraction(1, n - j)
            independent = (scaled - x * nested[i, s] - y * nested[j, s]) / (x + y)
            require(independent == int(independent) and independent >= 0, (i, j))
            nested[i, j] = sizes[i] * sizes[j] - int(independent)
            require(nested[i, j] >= 0, (i, j))
    return +nested


def check_nested(limit=12):
    count = 0
    for n in range(1, limit + 1):
        for children in forests(n - 1):
            if any(3 * (1 + order(branch)) >= n for branch in children):
                continue
            tree = (children,)
            r = R(tree)
            got = infer_nested(n, r, recover_profile(n, r))
            require(got == nested_profile(tree), encode(tree))
            count += 1
    print(f"PASS three-block nesting counts for n>3K through n={limit} trees={count}")


def check_depth_bound(limit=11):
    count = 0
    for n in range(limit + 1):
        for f in forests(n):
            sizes = subtree_sizes(f)
            depth = []
            par = parents(f)
            paths = len(set(i for i in par if i >= 0)) == n - len(f)
            for p in par:
                depth.append(1 if p < 0 else depth[p] + 1)
            require(sum(sizes) == sum(depth), f)
            for k in range(1, n + 1):
                gap = sum(max(0, i-k) for i in sizes) - sum(max(0, i-k) for i in depth)
                require(gap >= 0 and (k != 2 or (gap == 0) == paths), (f, k))
            for shift in (0, 1, 5):
                major = sum(Fraction(1, shift+i) for i in sizes)
                actual = sum(Fraction(1, shift+i) for i in depth)
                require(actual <= major and (actual == major) == paths, f)
            count += 1
    print(f"PASS depth majorization and equality cases through n={limit} forests={count}")


if __name__ == "__main__":
    check_profiles()
    check_forks()
    check_first_order()
    check_nested()
    check_depth_bound()
