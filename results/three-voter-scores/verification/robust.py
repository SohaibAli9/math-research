"""Enumerate interval shapes with prescribed row lengths and column heights."""
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations

from obstruction import diagrams
from verify import landau, labelled_scores


P = (8, 7, 6, 5, 4, 3, 3, 2, 1)
Q = (1, 2, 3, 4, 5, 6, 6, 6, 6)
E = P + (0,) + tuple(-q for q in Q)
BASE = tuple(i+e for i, e in enumerate(E))
VOTES = (
    tuple(range(19, 0, -1)),
    (10, 4, 11, 5, 12, 6, 1, 3, 2, 16, 17, 18, 13, 7, 14, 8, 15, 9, 19),
    (9, 8, 7, 2, 1, 3, 19, 15, 14, 13, 6, 5, 4, 18, 17, 16, 12, 11, 10),
)
# Zero-based ordinary upset lists. The source is the index in P.
PLAIN = (
    (15, 16, 17, 18, 14, 13, 12, 11), (15, 16, 17, 18, 14, 13, 12),
    (15, 16, 17, 18, 14, 13), (15, 16, 17, 18, 14), (15, 16, 17, 18),
    (10, 11, 12), (13, 14, 15), (16, 17), (18,),
)


def exists(rows, columns):
    @lru_cache(maxsize=250000)
    def visit(rest, live, unused):
        if not rest:
            return not live and not unused
        if (len(live) > rest[-1] or rest[-1] > len(live)+len(unused)
                or unused and unused[-1] > len(rest)):
            return False
        for ri, width in enumerate(rest):
            if ri and rest[ri-1] == width:
                continue
            new = width-len(live)
            if new < 0 or new > len(unused):
                continue
            left = rest[:ri]+rest[ri+1:]

            def add(i, n, heights, prev, avail):
                if not n:
                    return visit(left, tuple(x-1 for x in heights if x>1), avail)
                for k in range(i,len(avail)-n+1):
                    h = avail[k]
                    if h < prev or (k>i and h==avail[k-1]):
                        continue
                    if add(k, n-1, heights+(h,), h, avail[:k]+avail[k+1:]):
                        return True
                return False
            if add(0, new, live, live[-1] if live else 1, unused):
                return True
        return False

    result = visit(tuple(sorted(rows)), (), tuple(sorted(columns)))
    visits = visit.cache_info().misses
    visit.cache_clear()
    return result, visits


def count_upsets(ballots):
    n = len(ballots[0])
    if tuple(ballots[0]) != tuple(range(n, 0, -1)):
        raise ArithmeticError("the first ballot must be decreasing")
    pos = [{x: i for i, x in enumerate(row)} for row in ballots]
    return sum(sum(p[i] < p[j] for p in pos) >= 2 for i, j in combinations(range(1, n+1), 2))


def strong_family(r, padding=0):
    """Build the ordinary and aligned witnesses for r copies and optional zeros."""
    if r < 1 or padding < 0:
        raise ValueError("use at least one copy and nonnegative padding")
    e = (1,)+E*r+(0,)*padding+(-1,)
    n = len(e)
    target = tuple(i+x for i, x in enumerate(e))
    if not landau(target) or min(list(accumulate(e))[:-1]) <= 0:
        raise ArithmeticError("not a strong score list")
    plain = {(0, n-1)}
    for k in range(r):
        first = 1+19*k
        plain.update((first+i, first+j) for i, row in enumerate(PLAIN) for j in row)
    degrees = list(range(n))
    for i, j in plain:
        if i >= j:
            raise ArithmeticError("bad ordinary upset")
        degrees[i] += 1
        degrees[j] -= 1
    if tuple(degrees) != target or len(plain) != 39*r+1:
        raise ArithmeticError("wrong ordinary witness")

    # Put the two outer singletons together in each of ballots 2 and 3.
    # Their mutual comparison is the only upset between different blocks.
    u = [1, n]
    for k in range(r):
        u.extend(1+19*k+x for x in VOTES[1])
    u.extend(range(2+19*r, n))
    v = list(range(n-1, 1+19*r, -1))
    for k in reversed(range(r)):
        v.extend(1+19*k+x for x in VOTES[2])
    v.extend([1, n])
    ballots = [list(range(n, 0, -1)), u, v]
    if labelled_scores(ballots) != target or count_upsets(ballots) != 40*r+1:
        raise ArithmeticError("wrong strong witness")
    return target, ballots


def main():
    if labelled_scores(VOTES) != BASE or count_upsets(VOTES) != 40:
        raise ArithmeticError("bad base witness")
    print("PASS 19-candidate aligned witness with 40 upsets")
    for pad in (0, 1):
        p, q = P+(1,)*pad, (1,)*pad+Q
        counts = Counter(diagrams(p, len(q)))
        result, calls = exists(p, q)
        if result or counts[q]:
            raise ArithmeticError("a forbidden diagram exists")
        print(f"PASS pad={pad}, {sum(counts.values())} diagrams, {len(counts)} height lists, "
              f"0 matches. Independent search visited {calls} states.")
    for r in range(1, 13):
        for padding in range(19):
            strong_family(r, padding)
    print("PASS 228 strong examples, ordinary 39r+1 and aligned 40r+1")


if __name__ == '__main__':
    main()
