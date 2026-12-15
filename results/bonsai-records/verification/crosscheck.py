#!/usr/bin/env python3
"""Alternative checks of the screening and ancestor-pattern certificates."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import factorial, lcm, prod
from pathlib import Path

from branches import Branch, ZERO, X, join, scaled
from patterns import connected, internal, pattern, SCALE, leading, split
from stream_rank import decode
from structural import infer_nested, nested_profile, recover_profile, subtree_sizes
from verify import (R, encode, forests, order, parents, parse, record_counts, require,
                    threshold_counts)


def from_threshold(f):
    """Integrate the root explicitly, tagging its part before symmetrizing."""
    n = order(f)
    require(len(f) == 1, f)
    d = factorial(n-1)
    result = Counter()
    polys = scaled(f[0])
    require(sum(polys.values(), ZERO) == d * X**(n-1), f)
    for part, p in polys.items():
        new = (n-sum(part), *part)
        value = sum(Fraction(int(c), d*(n-i)) for i, c in enumerate(p))
        result[tuple(sorted(new, reverse=True))] += value
    return dict(result)


def check_root_and_nesting():
    extra = [
        # Root orders 17, 20 and 22, with repeated branch orders and differing shapes.
        "((" + "()()()()" + ")" + "((())(()))" + "("*5 + ")"*5 + "())",
        "(" + "(()(()())())" * 2 + "(((()))()())" + "())",
        "(" + "(()(()())()())" * 2 + "(((()))(()()))" + ")",
    ]
    ntrees = 0
    for m in range(10):
        for t in forests(m):
            require(from_threshold((t,)) == R((t,)), t)
            ntrees += 1
    bigger = []
    for s in extra:
        tree = parse(s)
        n = order(tree)
        r = from_threshold(tree)
        require(r == R(tree), encode(tree))
        sizes = recover_profile(n, r)
        require(sizes == Counter(subtree_sizes(tree)), tree)
        require(infer_nested(n, r, sizes) == nested_profile(tree), tree)
        bigger.append(n)
    print(f"PASS direct integration = pruning for {ntrees} trees and orders {bigger}")


def selected_pattern(p, mask):
    w, children = p
    subs = ()
    keep = mask & 1
    mask >>= 1
    for child in children:
        subs = join(subs, selected_pattern(child, mask))
        mask >>= internal(child)
    return ((w, subs),) if keep else subs


def realize(f, m):
    """Replace omitted vertices with leaves, preserving all selected weights."""
    trees = [realize(children, w-1) for w, children in f]
    left = m - sum(w for w, _ in f)
    require(left >= 0, (f, m))
    return tuple(sorted(trees + [()] * left))


@lru_cache(maxsize=256)
def log_part(f, h, unit):
    branch = Branch(f, unit)
    for j in range(1, h+1):
        layer = branch.next(j)
    return layer


def check_patterns(k=6):
    count = 0
    unit = factorial(k)
    for m in range(2, k+1):
        for t in forests(m-1):
            p = pattern(t)
            h = internal(p)
            full = selected_pattern(p, (1 << h) - 1)
            require(realize(full, m) == (t,), t)
            mixed = {}
            for mask in range(1 << h):
                collapsed = realize(selected_pattern(p, mask), m)
                sign = (-1)**(h - mask.bit_count())
                for part, poly in log_part(collapsed, h, unit).items():
                    mixed[part] = mixed.get(part, ZERO) + sign*poly
            mixed = {la: q*SCALE**h for la, q in mixed.items() if not q.is_zero()}
            predicted = {la: q*(h*unit**h) for la, q in connected(p).items()}
            require(mixed == predicted, ("pattern", p))
            count += 1
    print(f"PASS Boolean differences of full logarithms = {count} connected columns")


def harmonic_tables(h, m, bound):
    return [sum(c * (unit // (b+i)) for i, c in h.items())
            for b in range(1, bound+1)
            for unit in (lcm(*range(b, b+m+1)),)]


def check_placement_sieve(path, limit=11):
    """Rebuild the small output with integer arithmetic, no modular tests."""
    actual = Counter()
    with path.open() as file:
        for line in file:
            m, first, second, a, n = map(int, line.split())
            if m > limit:
                break
            key = tuple(sorted([decode(first)[0], decode(second)[0]]))
            actual[m, key, a, n] += 1
    expected = Counter()
    paired = 0
    for m in range(2, limit+1):
        bound = m*(m-1)**2 // 4
        groups = defaultdict(list)

        @lru_cache(maxsize=None)
        def values(coords):
            return harmonic_tables(Counter(coords), m, bound)

        for f in forests(m):
            q = record_counts(f)
            depths = []
            for p in parents(f):
                depths.append(1 if p < 0 else depths[p]+1)
            sizes = sorted(m-s for s in subtree_sizes(f))
            d = sum(depths)
            # [t^(m-1)]m!Q_F = m W_F - L D(F), without an enclosing root.
            w, rem = divmod(q[-2] + d*q[-1], m)
            require(rem == 0, f)
            groups[q[-1]].append((f, d, w, tuple(sorted(depths)), tuple(sizes)))
        for leading, group in groups.items():
            for (f, d, w, df, sf), (g, e, z, dg, sg) in combinations(group, 2):
                if set(f).intersection(g):
                    continue
                paired += 1
                key = tuple(sorted([f, g]))
                if d == e:
                    if w == z:
                        expected[m, key, 0, 0] += 1
                    continue
                if w == z:
                    continue
                ratio = Fraction(leading*(d-e), m*(w-z))
                if ratio <= 1:
                    continue
                left, right = values(df), values(dg)
                for a in range(1, bound // abs(d-e)+1):
                    if left[a-1] != right[a-1]:
                        continue
                    ss, tt = values(sf), values(sg)
                    for b in range(a, bound // abs(d-e)+1):
                        n = m + b
                        if (ss[b-1] == tt[b-1] and Fraction(n, n-a) <= ratio
                                <= Fraction(n*(m+a-1), m*(n-1))):
                            expected[m, key, a, n] += 1
        values.cache_clear()
    require(actual == expected, (actual-expected, expected-actual))
    print(f"PASS placement sieve m<= {limit} tied disjoint pairs={paired} "
          f"retained={sum(expected.values())}")


def specialize_log(f, y, variables):
    """Integer h (n!)^h [s^h] log V_f(y, p_i=s*variables[i])."""
    n = order(f)
    unit = factorial(n)
    v = [0] * (n + 1)
    for part, poly in scaled(f).items():
        v[len(part)] += int(poly(y)) * prod(variables[i] for i in part)
    require(v[0] == unit, "normalization")
    result = [0]
    for h in range(1, n):
        value = h * v[h] * unit**(h-1)
        for j in range(1, h):
            value -= result[j] * v[h-j] * unit**(h-j-1)
        result.append(value)
    return result


def specialized_patterns(k):
    count = 0
    for m in range(2, k+1):
        for y in (2, -3):
            values = [i**3 + y*i + 17 + (-1)**i * i**2 for i in range(m+1)]
            logs = {f: specialize_log(f, y, values) for f in forests(m)}
            for t in forests(m-1):
                p = pattern(t)
                h = internal(p)
                mixed = 0
                for mask in range(1 << h):
                    f = realize(selected_pattern(p, mask), m)
                    mixed += (-1)**(h-mask.bit_count()) * logs[f][h]
                got = sum(int(poly(y)) * prod(values[i] for i in part)
                          for part, poly in connected(p).items())
                require(mixed*SCALE**h == got*h*factorial(m)**h, (t, y))
                count += 1
        leading.cache_clear()
        connected.cache_clear()
        split.cache_clear()
    print(f"PASS {count} specialized Boolean differences through branch order {k}")


def three_records(f):
    """Compute [t^3] n! Q from two proper prunings in a preorder list."""
    size = subtree_sizes(f)
    n = len(size)
    count = 0
    for v in range(1, n):
        remaining = n - size[v]
        for w in range(1, n):
            if v <= w < v + size[v]:
                continue
            cut = size[w] - (size[v] if w < v < w + size[w] else 0)
            count += factorial(n-1) // (remaining * (remaining-cut))
    return count


def final_pairs():
    inputs = [
        (252896853504, 252543759872, (3, 1, 0, 0, 0, 0, 0, 0)),
        (1051758245760, 943249110368, (2, 7)),
        (1053906235840, 943173594304, (1, 0, 5, 0, 0)),
        (1055516844880, 939952367296, (1, 0, 5, 0, 0)),
        (1054979473152, 939952372480, (2, 0, 0, 0, 0, 0, 0, 0, 0)),
    ]
    tested = 0
    for x, y, orders in inputs:
        for sides in product(*(forests(h) for h in orders)):
            results = []
            for code in (x, y):
                f = decode(code)[0]
                for side in sides:
                    f = (tuple(sorted(f+side)),)
                require(order(f) == 30, f)
                coeff = three_records(f)
                require(coeff == record_counts(f)[3], (code, sides))
                results.append(coeff)
            require(results[0] != results[1], (x, y, sides))
            tested += 1
            if tested % 10 == 0:
                threshold_counts.cache_clear()
    print(f"PASS two-pruning check of [t^3] for {tested} order-30 pairs")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--placements", type=Path)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    check_root_and_nesting()
    check_patterns()
    if args.placements:
        check_placement_sieve(args.placements)
    if args.full:
        specialized_patterns(10)
        final_pairs()
