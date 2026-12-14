"""Compare the public 2026-11-22 Shoal witness to the exact corner set."""

import subprocess
import sys
from fractions import Fraction as Q
from pathlib import Path
from itertools import product

sys.path.insert(
    0, str(Path(__file__).resolve().parents[2] / "heilbronn-15" / "neon-search")
)
import quadratic as q

REV = "ebc01289cc069506daa608e7cbd7707207c7f234"
path = "routes/cogito-claude-n16-c2/n16.txt"
raw = subprocess.check_output(
    ["git", "-C", sys.argv[1], "show", REV + ":" + path], text=True
)
old = [
    tuple(map(Q, line.split()))
    for line in raw.splitlines()
    if line.strip() and not line.startswith("#")
]
assert len(old) == 16


def match(swap, fx, fy, d):
    unused = set(q.points())
    for x, y in old:
        if swap:
            x, y = y, x
        for p in unused:
            if all(
                q.sign(
                    q.sub(
                        q.absolute(q.sub(z, (q.D * abs(a - f), 0))), (Q(q.D, 10**d), 0)
                    )
                )
                <= 0
                for a, f, z in zip((x, y), (fx, fy), p)
            ):
                unused.remove(p)
                break
        else:
            return False
    return True


if not __debug__:
    raise RuntimeError("Assertions required")
for t in product((0, 1), repeat=3):
    if match(*t, 10):
        print(
            "swap, reflect x, reflect y:",
            t,
            "within 10^-",
            max(d for d in range(10, 25) if match(*t, d)),
        )
