"""Standard library replay of the finite output certificates."""

import sys
from collections import Counter
from math import gcd
from pathlib import Path

import local
import witnesses as w


def verify(folder, k):
    log = (folder / f"log{k}.txt").read_text().splitlines()
    hits = (folder / f"hits{k}.txt").read_text().splitlines()
    assert [int(r.split()[0]) for r in log] == list(range(1, 341 * k // 14 + 1))
    assert int(log[-1].split()[-1]) == len(hits)
    counts = Counter()
    for line in hits:
        n, level, m, s, b, width, height, *coords = map(int, line.split())
        assert level == k and n in (15, 16) and len(coords) == 2 * n
        assert gcd(m, s) == 1 and 0 <= b < m and width >= height >= m >= 1
        assert 0 <= s < m
        p = list(zip(coords[::2], coords[1::2]))
        assert all((y - s * x - b) % m == 0 for x, y in p)
        assert min(x for x, y in p) == min(y for x, y in p) == 0
        assert max(x for x, y in p) == width and max(y for x, y in p) == height
        d = w.determinants(p)
        assert min(d) == k * m == 2 * gcd(*d)
        assert w.Q(min(d), 2 * width * height) == w.TARGET[n]
        assert {(w.Q(x, width), w.Q(y, height)) for x, y in p} in w.sym(w.grid(n))
        assert not {x for x, y in p if y == 0} & {x for x, y in p if y == height}
        assert not {y for x, y in p if x == 0} & {y for x, y in p if x == width}
        counts[n] += 1
    assert counts[15] == counts[16] == {2: 2, 4: 6}.get(k, 0)
    print(k, log[-1], dict(counts))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    w.check()
    for n in (15, 16):
        assert all(0 <= x <= 1 and 0 <= y <= 1 for x, y in w.grid(n))
        local.solve(n)
    for k in range(1, 6):
        verify(Path(sys.argv[1]) if len(sys.argv) > 1 else w.HERE, k)
