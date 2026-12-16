"""Direct brute force (no lattice, no EMW): powerful C(n,4) for 4 <= n <= N, powerful products of k
consecutive integers (k = 3..7) for 1 <= m <= N, and powerful C(n,3) as a sanity anchor (C(50,3) = 140^2).
Smallest-prime-factor sieve; exact integer valuations.  python3 brute_small.py [N]  (default 10^6)."""
import sys, json, time
from collections import Counter
N = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
t0 = time.process_time()
L = N + 10
spf = list(range(L + 1))
for i in range(2, int(L ** 0.5) + 1):
    if spf[i] == i:
        for j in range(i * i, L + 1, i):
            if spf[j] == j: spf[j] = i
def fac(x):
    f = Counter()
    while x > 1:
        p = spf[x]; f[p] += 1; x //= p
    return f
class Lazy:                      # sliding cache: keeps memory flat for N = 10^6
    def __init__(self): self.c = {}
    def __getitem__(self, x):
        if x not in self.c:
            if len(self.c) > 64: self.c.clear()
            self.c[x] = fac(x) if x > 1 else Counter()
        return self.c[x]
F = Lazy()
def powerful(cnt):
    return all(e != 1 for e in cnt.values() if e)   # e == 0 allowed after division
res = {"N": N}
cn4 = []
for n in range(4, N + 1):
    c = F[n] + F[n - 1] + F[n - 2] + F[n - 3]
    c[2] -= 3; c[3] -= 1
    if powerful(c): cn4.append(n)
res["powerful_C(n,4)"] = cn4
cn3 = []
for n in range(3, N + 1):
    c = F[n] + F[n - 1] + F[n - 2]
    c[2] -= 1; c[3] -= 1
    if powerful(c): cn3.append(n)
res["powerful_C(n,3)"] = cn3
for k in range(3, 8):
    hits = []
    acc = Counter()
    for m in range(1, N + 1):
        c = Counter()
        for i in range(k): c.update(F[m + i])
        if powerful(c): hits.append(m)
    res[f"powerful_block_k{k}"] = hits
res["cpu_s"] = round(time.process_time() - t0, 1)
print(json.dumps(res))
