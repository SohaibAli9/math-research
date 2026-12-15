#!/usr/bin/env python3
"""The order-eleven branch extension, including the small-order bridge."""
from argparse import ArgumentParser
from array import array
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from pathlib import Path
from random import Random
from struct import Struct
from tempfile import TemporaryFile

from bounded import FIELD, LARGE, merged, small_kernel, test, uniform
from check_placements import by_t, positive_roots
from patterns import connected, internal, leading, pattern, split
from structural import subtree_sizes
from verify import forests, order, parents, require, threshold_counts

K = 11
CAPS = {6: 27, 7: 24, 8: 24, 9: 17, 10: 17}


def reset():
    leading.cache_clear()
    connected.cache_clear()
    split.cache_clear()


def pack(out, h, group, last):
    """Stream only the rows needed in the two finite fields."""
    fmt = Struct(f"=HB{h}B")
    for i, p in enumerate(group):
        if i % 16 == 0:
            reset()
        for part, poly in connected(p, last-h).items():
            coeff = list(map(int, poly))
            out.write(fmt.pack(i, len(coeff), *part))
            # The marker FIELD keeps the true support for nonzero multiples.
            out.write(bytes(1 + (x-1) % FIELD if x else 0 for x in coeff))
            out.write(array("Q", (x % LARGE for x in coeff)).tobytes())
    reset()
    out.flush()


def read_rows(stream, h, small):
    fmt = Struct(f"=HB{h}B")
    rows = defaultdict(list)
    stream.seek(0)
    while header := stream.read(fmt.size):
        col, width, *part = fmt.unpack(header)
        first = stream.read(width)
        second = stream.read(8*width)
        require(len(second) == 8*width, "short input")
        rows[tuple(part)].append((col, first if small else array("Q", second)))
    return rows


def packed_stage(h, group, workdir):
    cap = CAPS[h]
    # The unmerged test needs weight <=cap. At order n all coefficients
    # of weight <n must be present for correct merging, and others can
    # only add constraints. Higher weights are therefore unnecessary.
    last = max(cap, cap+K-1 if cap+K >= 29 else 0)
    r = len(group)
    with TemporaryFile(dir=workdir) as out:
        print(f"packing h={h} patterns={r} through weight {last}", flush=True)
        pack(out, h, group, last)
        rows = read_rows(out, h, True)
        require(uniform(rows, r, cap), ("uniform", h))
        del rows
        direct = list(range(29, K+cap+1))
        if direct:
            rows = read_rows(out, h, False)
            for n in direct:
                small_kernel(merged(rows, r, n), n, h, K)
    print(f"PASS h={h} cap={cap} direct={direct}", flush=True)


def profile(f):
    sizes = subtree_sizes(f)
    par = parents(f)
    pairs = []
    for v in range(len(sizes)):
        u = par[v]
        while u >= 0:
            pairs.append((sizes[v], sizes[u]))
            u = par[u]
    return tuple(sorted(sizes)), tuple(sorted(pairs))


def small_bridge():
    """There are at most two size-11 components in an insertion of order <=27."""
    for size in range(6):
        keys = [profile(f) for f in forests(size)]
        require(len(set(keys)) == len(keys), ("small profile", size))
    rng = Random(657)
    weight = defaultdict(lambda: rng.randrange(LARGE))

    @cache
    def rooted(t):
        if not t:
            return 0
        p = pattern(t)
        value = 0
        for (a, _), count in split(p).items():
            selected = (p[0], a)
            if internal(selected) <= 3:
                value += weight[selected]*count
        return value % LARGE

    @cache
    def score(t):
        return (rooted(t) + sum(score(u) for u in t)) % LARGE

    low = [(i, t) for i in range(1, K) for t in forests(i-1)]

    def smaller(m, first=0):
        if m == 0:
            yield (), 0
            return
        for j in range(first, len(low)):
            d, t = low[j]
            if d > m:
                return
            for f, val in smaller(m-d, j):
                yield (t,) + f, (val + score(t)) % LARGE

    tally = Counter()

    def compare(f, g):
        x, y = Counter(f), Counter(g)
        a, b = tuple(sorted((x-y).elements())), tuple(sorted((y-x).elements()))
        m = order(a)
        require(m == order(b) and m, (f, g))
        tally[m] += 1
        if m <= 19:
            return  # the separate common-exterior theorem
        rows = by_t(a, b, m)
        first = next(row for row in rows if row)
        require(all(m+z > 28 for z in positive_roots(tuple(sorted(first)))),
                ("surviving context", a, b))
        if sum(tally.values()) % 50 == 0:
            threshold_counts.cache_clear()
            order.cache_clear()

    tops = forests(K-1)
    anchored = [rooted(t) for t in tops]
    for i, j in combinations(range(len(tops)), 2):
        if anchored[i] != anchored[j]:
            continue
        t, u = tops[i], tops[j]
        # An exterior of order <=28 leaves at most 16 smaller vertices.
        # Fewer than 9 gives a replacement already covered through 19.
        shift = (score(u)-score(t)) % LARGE
        for m in range(9, 17):
            by_score = defaultdict(list)
            for f, val in smaller(m):
                by_score[val].append(f)
            for val, group in by_score.items():
                for a in group:
                    for b in by_score.get((val-shift) % LARGE, ()):
                        compare((t,)+a, (u,)+b)
            del by_score
    # Two top components leave at most five vertices. Their smaller
    # companions agree by the profile test above and can be canceled.
    sig = [score(t) for t in tops]
    count = len(tops)
    pack_size = 1 << 22
    require(count*count < pack_size, count)
    pairs = [((a+sig[j]) % LARGE)*pack_size + i*count + j
             for i, a in enumerate(sig) for j in range(i, count)]
    pairs.sort()
    i = 0
    while i < len(pairs):
        j = i+1
        while j < len(pairs) and pairs[i]//pack_size == pairs[j]//pack_size:
            j += 1
        for a, b in combinations(pairs[i:j], 2):
            f, g = (tuple(tops[t] for t in divmod(x % pack_size, count)) for x in (a, b))
            compare(f, g)
        i = j
    print(f"PASS orders 22..28 bridge candidates={dict(sorted(tally.items()))}", flush=True)
    threshold_counts.cache_clear()
    reset()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--workdir", required=True, type=Path)
    parser.add_argument("--stages", type=int, nargs="+")
    args = parser.parse_args()
    args.workdir.mkdir(parents=True, exist_ok=True)
    groups = defaultdict(list)
    for size in range(2, K+1):
        for tree in forests(size-1):
            p = pattern(tree)
            groups[internal(p)].append(p)
    # h=1 from the profile, h=2 from the half-size theorem for n>=22.
    for h in range(3, K):
        if args.stages and h not in args.stages:
            continue
        if h < 6:
            test(K, h, groups[h], 22 if h == 3 else 29)
        else:
            packed_stage(h, groups[h], args.workdir)
        reset()
        if h == 3:
            small_bridge()
    if not args.stages:
        print("PASS K<=11 for all n>=22, using the K=10 and replacement checks")


if __name__ == "__main__":
    main()
