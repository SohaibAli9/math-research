"""Number of imaginary quadratic fields Q(sqrt(-B)) (B squarefree) in each search family's B-range
(ranges from erdos-137-k4/src/run.py table and erdos-137-k6-cn4/src/run.py table).  Static: prints JSON."""
import json
from math import isqrt
N = 26_863_622
sf = bytearray([1]) * (N + 1); sf[0] = 0
for p in range(2, isqrt(N) + 1):
    if all(p % q for q in range(2, isqrt(p) + 1)):
        sf[p * p::p * p] = bytes(len(sf[p * p::p * p]))
def cnt(r, mod, top):          # squarefree B <= top with B = r mod `mod`
    return sf[r:top + 1:mod].count(1)
out = {
 "k3": sum(cnt(r, 4, 2 ** 22) for r in (1, 3)),                                  # odd squarefree b <= 2^22
 "k4_E": sum(cnt(r, 12, 26_863_622) for r in (2, 10)),                           # B = 2b, 3 does not divide B
 "k4_P": sum(cnt(r, 12, 2_897_958) for r in (1, 5)),
 "k4_Q": sum(cnt(r, 12, 2_897_958) for r in (7, 11)),
 "TA": cnt(9, 12, 23_715_555), "TB": cnt(3, 12, 23_715_555), "UE": cnt(6, 12, 19_162_908),
 "UP": cnt(9, 12, 2_067_231), "UQ": cnt(3, 12, 2_067_231), "VP": cnt(5, 12, 336_012), "VQ": cnt(11, 12, 336_012)}
out["k4"] = out["k4_E"] + out["k4_P"] + out["k4_Q"]
out["k6cn4"] = sum(out[f] for f in ("TA", "TB", "UE", "UP", "UQ", "VP", "VQ"))
# distinct fields over all new families (TA/UP share B = 9 mod 12; TB/UQ share 3 mod 12; VP/VQ inside k4_P/k4_Q)
out["k6cn4_distinct_B"] = cnt(9, 12, 23_715_555) + cnt(3, 12, 23_715_555) + out["UE"] + out["VP"] + out["VQ"]
print(json.dumps(out))
