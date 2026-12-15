#!/usr/bin/env python3
"""Independent exact checks for records. Python 3.11+ standard library.

A forest is a sorted tuple of trees. Each tree is its own tuple of children.
The forest ((),) is one vertex, () is empty. Polynomials use low degree first.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import comb, factorial

# A000081, indexed by tree order. Forest counts at order n equal a(n+1).
TREE_COUNTS = (0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766,
               12486, 32973, 87811, 235381, 634847, 1721159, 4688676,
               12826228, 35221832, 97055181)


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


@cache
def order(f):
    return sum(1 + order(tree) for tree in f)


@cache
def forests(n):
    if n == 0:
        return ((),)
    values = tuple((tree,) + rest for a in range(1, n + 1)
                   for tree in forests(a - 1) for rest in forests(n - a)
                   if not rest or tree <= rest[0])
    require(len(values) == len(set(values)) == TREE_COUNTS[n + 1], n)
    return values


def encode(f):
    return "".join("(" + encode(tree) + ")" for tree in f)


def parse(s):
    stack = [[]]
    for ch in s:
        if ch == "(":
            stack.append([])
        elif ch == ")" and len(stack) > 1:
            tree = tuple(sorted(stack.pop()))
            stack[-1].append(tree)
        else:
            raise ValueError(f"Bad forest {s!r}")
    if len(stack) != 1:
        raise ValueError(f"Unmatched parenthesis in {s!r}")
    return tuple(sorted(stack.pop()))


def parents(f):
    """Parents in preorder. A root has parent -1."""
    out = []

    def walk(g, p):
        for tree in g:
            v = len(out)
            out.append(p)
            walk(tree, v)

    walk(f, -1)
    return tuple(out)


@cache
def threshold_counts(f):
    """Integer dictionary (i,j) -> [x^i t^j] n! f_F(x,t)."""
    if not f:
        return {(0, 0): 1}
    n = order(f)
    out = Counter()
    if len(f) > 1:
        a, b = f[:1], f[1:]
        ways = comb(n, order(a))
        for (i, j), c in threshold_counts(a).items():
            for (k, l), d in threshold_counts(b).items():
                out[i + k, j + l] += ways * c * d
    else:
        for (i, j), c in threshold_counts(f[0]).items():
            q, r = divmod(n * c, i + 1)
            require(r == 0, (f, i, j))
            out[i + 1, j] += n * c
            out[0, j + 1] += q
            out[i + 1, j + 1] -= q
    return {ij: c for ij, c in out.items() if c}


def record_counts(f):
    h = threshold_counts(f)
    return tuple(h.get((0, k), 0) for k in range(order(f) + 1))


def Q(f):
    return tuple(Fraction(c, factorial(order(f))) for c in record_counts(f))


def prunings(f):
    """All vertex choices, retaining multiplicities. Yield size removed, rest."""
    for i, children in enumerate(f):
        rest = f[:i] + f[i + 1:]
        yield 1 + order(children), rest
        for size, new_children in prunings(children):
            yield size, tuple(sorted(rest + (new_children,)))


@cache
def partition_counts(f):
    """Power-sum coefficients of n! R_F by largest-label pruning."""
    if not f:
        return {(): 1}
    n = order(f)
    out = Counter()
    for d, g in prunings(f):
        ways = factorial(n - 1) // factorial(n - d)
        for part, count in partition_counts(g).items():
            out[tuple(sorted((d,) + part, reverse=True))] += ways * count
    return dict(out)


def R(f):
    return {part: Fraction(c, factorial(order(f)))
            for part, c in partition_counts(f).items()}


def brute(f):
    """Direct path maxima for all bijections. Also check every threshold rank."""
    parent = parents(f)
    n = len(parent)
    path_max = [0] * n
    by_part = Counter()
    by_rec = [0] * (n + 1)
    by_rank = [[0] * (n + 1) for _ in range(n + 1)]
    for labeling in permutations(range(1, n + 1)):
        sizes = [0] * (n + 1)
        records = 0
        for v, p in enumerate(parent):
            label = labeling[v]
            if p == -1 or label > path_max[p]:
                records += 1
                path_max[v] = label
            else:
                path_max[v] = path_max[p]
            sizes[path_max[v]] += 1
        by_part[tuple(sorted(filter(None, sizes), reverse=True))] += 1
        by_rec[records] += 1
        for k, size in enumerate(sizes):
            records -= (size != 0)
            by_rank[k][records] += 1
    # Conditional on k of n labels being <= x, their ranks are still uniform.
    expanded = Counter()
    for k, row in enumerate(by_rank):
        for j, count in enumerate(row):
            if count:
                for i in range(k, n + 1):
                    expanded[i, j] += (count * comb(n, k) * comb(n - k, i - k)
                                       * (-1) ** (i - k))
    return dict(by_part), tuple(by_rec), {ij: c for ij, c in expanded.items() if c}


def check_small(limit):
    samples = shapes = trees = 0
    for n in range(limit + 1):
        for f in forests(n):
            shapes += 1
            trees += len(f) == 1
            samples += factorial(n)
            require(parse(encode(f)) == f, f)
            parts, counts, h = brute(f)
            require(parts == partition_counts(f), ("pruning", f))
            require(counts == record_counts(f), ("records", f))
            require(h == threshold_counts(f), ("threshold", f))
            require(sum(R(f).values()) == sum(Q(f)) == 1, ("mass", f))
            require(counts[-1] > 0 and next(i for i, c in enumerate(counts) if c)
                    == len(f), ("support", f))
    require(Q(parse("(()())")) == (0, Fraction(1, 3), Fraction(1, 3),
                                   Fraction(1, 3)), "star")
    require(record_counts(parse("((()))")) == (0, 2, 3, 1), "path")
    require(parse("(()())") != parse("((()))"), "shape control")
    print(f"PASS n=0..{limit} forests={shapes} (trees={trees}) labelings={samples}")
    print("PASS direct permutations = threshold polynomial = record counts")
    print("PASS direct bonsai partitions = power-sum pruning coefficients")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=7,
                        help="all forests and all permutations through this order")
    parser.add_argument("--forest", help="parenthesis encoding, e.g. '(()())()'")
    args = parser.parse_args()
    if args.forest is not None:
        f = parse(args.forest)
        print("forest", encode(f))
        print("n! Q", record_counts(f))
        print("Q", " ".join(map(str, Q(f))))
        for part, value in sorted(R(f).items()):
            print("R", part, str(value))
        return
    if not 0 <= args.through <= 9:
        parser.error("--through must be in 0..9 (factorial work)")
    check_small(args.through)


if __name__ == "__main__":
    main()
