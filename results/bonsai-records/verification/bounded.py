#!/usr/bin/env python3
"""Certify a bounded-branch theorem using modular row ranks and integer bounds."""
from argparse import ArgumentParser
from collections import defaultdict
from math import comb
from random import Random

from flint import fmpz_mat, nmod_mat

from patterns import connected, internal, leading, pattern, split
from verify import forests, require

FIELD = 101
LARGE = (1 << 61) - 1


def columns(group):
    # Sparse list by power-sum monomial. Only nonzero polynomials are stored.
    by_part = defaultdict(list)
    for i, p in enumerate(group):
        for part, poly in connected(p).items():
            by_part[part].append((i, poly))
    return dict(by_part)


def uniform(data, r, cap):
    """Certify full column rank for every order N > cap + K."""
    use = [part for part in data if sum(part) <= cap]
    if len(use) < r:
        return False
    require(cap < FIELD, "pole positions must be distinct modulo the prime")
    # Row denominator is the product over exponents with some nonzero entry.
    # At a pole the cleared row is just its residue row up to an invertible factor.
    nr = len(use)
    matrices = [nmod_mat(nr, r, FIELD) for _ in range(cap+1)]
    active = [set() for _ in matrices]
    for i, part in enumerate(use):
        for col, poly in data[part]:
            for j, c in enumerate(poly):
                if c:
                    active[j].add(i)
                    matrices[j][i, col] = int(c) % FIELD
    for z in range(FIELD):
        value = nmod_mat(nr, r, FIELD)
        for j, matrix in enumerate(matrices):
            if j != z:
                value += pow(z-j, -1, FIELD)*matrix
        if z <= cap:
            for i in active[z]:
                for b in range(r):
                    value[i, b] = matrices[z][i, b]
        if value.rank() != r:
            return False
    return True


def merged(data, r, n):
    """Rows for a single order, including all possible tag coincidences."""
    inv = [pow(n-i, -1, LARGE) for i in range(n)]
    groups = {}
    for part, entries in data.items():
        w = sum(part)
        if w >= n:
            continue
        mon = tuple(sorted(part + (n-w,)))
        if mon not in groups:
            groups[mon] = [0]*r
        row = groups[mon]
        for col, poly in entries:
            row[col] = (row[col] + sum(int(c)*inv[j] for j, c in enumerate(poly)
                                       if c)) % LARGE
    rows = list(groups.values())
    mat = nmod_mat(rows, LARGE)
    if mat.rank() == r:
        return mat
    # Terms above the total weight of the inserted forest vanish separately.
    # Reduce batches of rows; stop if they already give the full rank.
    for part, entries in data.items():
        if sum(part) < n:
            continue
        by_degree = {}
        for col, poly in entries:
            for j, c in enumerate(poly):
                if c:
                    if j not in by_degree:
                        by_degree[j] = [0]*r
                    by_degree[j][col] = int(c) % LARGE
        rows.extend(by_degree.values())
        if len(rows) >= 2*r:
            red, rank = nmod_mat(rows, LARGE).rref()
            if rank == r:
                return red
            rows = red.tolist()[:rank]
    return nmod_mat(rows, LARGE)


def small_kernel(mat, n, h, k):
    """Reject short nonzero integer vectors in the modular kernel."""
    r = mat.ncols()
    red, rank = mat.rref()
    if rank == r:
        return 0
    piv = [next(j for j in range(r) if red[i, j]) for i in range(rank)]
    free = sorted(set(range(r)) - set(piv))
    d = len(free)
    # A branch with b vertices has at most b-1 internal vertices.
    # The number of h-subsets is largest when the branch budget is packed.
    q, rem = divmod(n-1, k)
    bound = 2 * (q * comb(k-1, h) + comb(max(0, rem-1), h))
    require(bound < LARGE, "modular injection for small vectors")
    for seed in range(27, 30):
        sel = Random(seed).sample(range(rank), min(rank, d+12))
        s = len(sel)
        basis = [[int(col == j) for j in free] +
                 [(-int(red[i, col])) % LARGE for i in sel] for col in free]
        basis += [[0]*d + [LARGE*int(i == j) for j in range(s)] for i in range(s)]
        original = fmpz_mat(basis)
        short, transform = original.lll(transform=True)
        require(transform * original == short and abs(transform.det()) == 1,
                "lattice change of basis")
        norm2 = sum(v*v for v in short.inv().entries())
        if norm2 * bound**2 < 1:
            return d
    raise AssertionError(("short vector not excluded", k, h, n, d, bound))


def test(k, h, group, lower):
    r = len(group)
    data = columns(group)
    print(f"h={h} patterns={r} monomials={len(data)}", flush=True)
    for cap in range(2*k+2, min(FIELD, h*k+4), 3):
        if uniform(data, r, cap):
            break
    else:
        raise AssertionError(("modular rank loss", k, h))
    print(f"h={h} all residues certified for N>{k+cap}", flush=True)
    gaps = []
    for n in range(lower, cap+k+1):
        gap = small_kernel(merged(data, r, n), n, h, k)
        if gap:
            gaps.append((n, gap))
    print(f"PASS h={h} cap={cap} exceptional_nullities={gaps}", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--max-branch", type=int, default=10)
    parser.add_argument("--from-order", type=int, default=22)
    parser.add_argument("--stages", type=int, nargs="+")
    args = parser.parse_args()
    k = args.max_branch
    require(2 <= k <= 12, "invalid branch bound")
    groups = defaultdict(list)
    for size in range(2, k+1):
        for tree in forests(size-1):
            p = pattern(tree)
            groups[internal(p)].append(p)
    for h in range(2, k):
        if not args.stages or h in args.stages:
            test(k, h, groups[h], args.from_order)
            leading.cache_clear()
            connected.cache_clear()
            split.cache_clear()
    if not args.stages:
        print(f"PASS every stage K<={k} for all n>={args.from_order}")


if __name__ == "__main__":
    main()
