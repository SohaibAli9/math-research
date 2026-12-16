"""Pre-flight for the k = 6 / C(n,4) hit check: the strict planted solutions (explicit members of the
searched sets, up to c ~ 2^139) WILL be production hits, so verify.py hits must find witnesses for every
6-block and every C(n,4) through them.  Run that witness search now, before the Colab run finishes.
Uses the package's own planted.py and verify.py witness functions (read-only import)."""
import sys, time
from pathlib import Path
PKG = Path(__file__).resolve().parents[2] / "erdos-137-k6-cn4"
sys.path.insert(0, str(PKG)); sys.path.insert(0, str(PKG / "src"))
import planted, verify  # noqa: E402

t0 = time.process_time()
P = planted.planted()
print(f"{len(P)} strict planted solutions; largest c ~ 2^{max(p[3] for p in P).bit_length()}")
bad = []
for fam, md, B, c in P:
    for m in range(c - 4, c):
        if m >= 1 and verify.block6_witness(m) is None: bad.append(("k6", fam, B, c.bit_length(), m))
    for n in (c + 1, c + 2):
        if n >= 8 and verify.cn4_witness(n) is None: bad.append(("cn4", fam, B, c.bit_length(), n))
print("without witness:", len(bad))
for b in bad: print("  ", b)
print(f"CPU {time.process_time() - t0:.1f} s")
