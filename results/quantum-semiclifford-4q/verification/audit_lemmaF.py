"""Independent check of Lemma F (finite core of Theorem F and of CASE1 Section 2)."""
import itertools
from collections import Counter

def order(g):
    k, h = 1, list(g)
    ident = list(range(8))
    while h != ident:
        h = [g[x] for x in h]
        k += 1
    return k

out = Counter()
for pi in itertools.permutations(range(8)):
    inv = [0] * 8
    for x, y in enumerate(pi):
        inv[y] = x
    const_dir = any(len({pi[x ^ a] ^ pi[x] for x in range(8)}) == 1 for a in range(1, 8))
    bad_orders = set()
    for a in range(1, 8):
        tau = [pi[inv[y] ^ a] for y in range(8)]
        for b in range(1, 8):
            g = [tau[y ^ b] for y in range(8)]  # tau o t_b
            o = order(g)
            if o & (o - 1):
                bad_orders.add(o)
    out[("constant derivative", const_dir, "non-2-power orders", tuple(sorted(bad_orders)))] += 1
for k, v in sorted(out.items(), key=str):
    print(k, v)
