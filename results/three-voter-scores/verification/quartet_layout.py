"""Finite witness generator and independent Python decoder for interval diagrams."""
from collections import Counter
import ctypes as ct
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations
import os
from pathlib import Path


@lru_cache(maxsize=1)
def native():
    root = os.environ.get("DATA")
    if not root:
        raise RuntimeError("export DATA as in README.md and build quartets.so")
    library = ct.CDLL(str(Path(root)/'quartets.so'))
    function = library.diagram4
    function.argtypes = [ct.POINTER(ct.c_int), ct.c_int]+[ct.c_int]*5+[ct.POINTER(ct.c_int)]
    function.restype = ct.c_int
    return function


@dataclass
class Layout:
    # Each row is a start position together with its length. Heights are
    # the original demands, before the optional sink interchange.
    heights: list
    rows: list
    groups: list
    helper: tuple | None = None  # length of user's row, start, singleton position
    sink_pair: tuple | None = None  # positions of the smaller and larger demands


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def decode(groups, counts, expose, helper, change, buf):
    """Reconstruct the search witness independently of the C++ state transitions."""
    n = sum(map(len, groups))
    heights = [buf[6*i+1] for i in range(n)]
    starts = [(i, s) for i in range(n) for s in range(1, 5)
              for _ in range(buf[6*i+1+s])]
    expected = list(counts)
    if helper:
        expected[helper] -= 1
        expected[helper-1] += 1
        expected[0] += 1
    require(Counter(s for _, s in starts) == Counter(dict(enumerate(expected, 1))),
            "wrong row multiplicities")
    matrix = [0]*n
    for i, size in starts:
        require(0 <= i < i+size <= n, "row exceeds the board")
        for j in range(i, i+size):
            matrix[j] += 1
    require(matrix == heights, "column sums disagree")
    blocks, protected = [], []
    special = None
    i = 0
    while i < n:
        size = abs(buf[6*i])
        require(1 <= size <= 4 and i+size <= n, "invalid block boundary")
        if buf[6*i] < 0:
            require(special is None and size > 1, "bad designated block")
            special = (i, i+size)
        if size > 1:
            protected.append((i, size))
        blocks.append((i, size))
        i += size
    previous = 0
    for i, size in sorted(starts+protected):
        require(i+size >= previous, "strict interval containment")
        previous = i+size

    available = Counter(starts)
    if expose:
        require(available[(0, expose)] and (expose == 1 or not available[(0, 1)]),
                "missing exposed ordinary row")
        available[(0, expose)] -= 1
    pair = None
    if helper:
        for i, size in starts:
            if size != helper or not available[(i, size)]:
                continue
            for j in (i, i+size-1):
                if available[(j, 1)] <= int(size == 1):
                    continue
                mid = (i if j == i else i+1, 2)
                if size == 3 and (mid in protected or mid in starts):
                    continue
                pair = size, i, j
                break
            if pair:
                break
        require(pair is not None, "helper rows cannot be made adjacent")

    correction = None
    if change:
        lo, hi, inside = change
        require((special is not None) == inside, "wrong swap locality")
        loose = {i for i, size in blocks if size == 1}
        for j in range(n-1):
            if special is not None:
                if not special[0] <= j < special[1]-1:
                    continue
            elif j not in loose or j+1 not in loose:
                continue
            if (heights[j] == lo+1 and heights[j+1] == hi-1
                    and all(i+s != j+1 for i, s in starts)):
                correction = j, j+1
                break
            if (heights[j] == hi-1 and heights[j+1] == lo+1
                    and all(i != j+1 for i, _ in starts)):
                correction = j+1, j
                break
        require(correction is not None, "no consecutive sink pair")
        i, j = correction
        heights[i] -= 1
        heights[j] += 1
    ordered = [tuple(sorted(heights[i:i+s])) for i, s in blocks]
    require(sorted(ordered) == sorted(groups), "wrong height groups after corrections")
    return Layout(heights, starts, ordered, pair, correction)


@lru_cache(maxsize=1500)
def key(g):
    if not 1 <= len(g) <= 4 or tuple(sorted(g)) != g or not 1 <= min(g) <= max(g) < 32:
        raise ValueError(f"invalid block {g}")
    return sum(x << (5*i) for i, x in enumerate(g))


def changes(groups):
    """Try no change, then one smoothing of two raw or co-protected heights."""
    keys = [key(g) for g in groups]
    yield keys, None
    loose = sorted(set(g[0] for g in groups if len(g) == 1))
    for a, b in combinations(loose, 2):
        if b <= a+1:
            continue
        data = keys.copy()
        data.remove(a)
        data.remove(b)
        data.extend((a+1, b-1))
        yield sorted(data), (a, b, False)
    for index, g in enumerate(groups):
        if len(g) < 2:
            continue
        for a, b in combinations(sorted(set(g)), 2):
            if b <= a+1:
                continue
            changed = list(g)
            changed.remove(a)
            changed.remove(b)
            changed.extend((a+1, b-1))
            data = keys.copy()
            data[index] = (1 << 24)+key(tuple(sorted(changed)))
            yield sorted(data), (a, b, True)


def witness(groups, counts, expose=0, plain=False, limit=4000, trace=False):
    """A positive result is a checked certificate. None is inconclusive."""
    n = len(groups)
    a, b, c, d = counts
    require(n and min(counts) >= 0 and expose in (0, 1, 2), "bad finite request")
    require(sum(map(sum, groups)) == a+2*b+3*c+4*d, "template weight mismatch")
    if expose:
        require(counts[expose-1] > 0, "required exposure has no row")
    output = (ct.c_int*(6*sum(map(len, groups))))() if trace else None
    groups = tuple(sorted(groups, key=lambda g: (len(g), g)))
    for values, swap in changes(groups):
        if plain and swap:
            break
        bits = 2*expose
        if swap:
            bits += 32*(swap[0]+1)+1024*(swap[1]-1)
        data = (ct.c_int*n)(*values)
        for helper in ((0,) if plain else (0, 3, 2, 1)):
            if helper and counts[helper] <= int(expose == helper+1):
                continue
            r, s, t = a, b, c
            if helper == 3:
                r += 1
                t += 1
            if helper == 2:
                r += 1
                s += 1
                t -= 1
            if helper == 1:
                r += 2
                s -= 1
            for direction in (0, 1):
                result = native()(data, n, r, s, t, limit, bits+8*helper+direction, output)
                require(result >= 0, f"invalid native certificate, status {result}")
                if result:
                    if trace:
                        return decode(groups, counts, expose, helper, swap, output)
                    return (helper, 0 if not swap else 2 if swap[2] else 1)
    return None
