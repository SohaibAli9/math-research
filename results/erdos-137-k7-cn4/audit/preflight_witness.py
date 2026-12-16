"""Pre-flight of the post-run witness step, on solutions KNOWN to be in the searched sets.

k6/C(n,4): the 61 strict planted solutions of erdos-137-k6-cn4/src/planted.py (up to c ~ 2^139).
k4:        Pell / generalized-Pell orbits in the k = 4 sets (B = 2, kappa = 1 and 3; B = 10, kappa = 1),
           up to the k = 4 heights (2^124.4 and 2^143.07).
For each, the package's own witness routine (read-only import) is run on every block / binomial that
verify.py hits will examine; failures are then re-certified with certify.py (rigorous fallback).
Prints a JSON summary used by THEORY_AUDIT.md and by populate_results.py."""
import json, sys, time, importlib.util
sys.dont_write_bytecode = True   # do not write .pyc files into the package directories
from math import gcd, isqrt
from pathlib import Path
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE))
import certify  # noqa: E402

def load(name, path, extra):
    for e in extra: sys.path.insert(0, str(e))
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod)
    for e in extra: sys.path.remove(str(e))
    return mod

K6 = ROOT / "erdos-137-k6-cn4"; K4 = ROOT / "erdos-137-k4"
sys.modules.pop("run", None)
v6 = load("v6", K6 / "verify.py", [K6, K6 / "src"])
pl = sys.modules["planted"] if "planted" in sys.modules else load("planted", K6 / "src" / "planted.py", [K6 / "src"])
sys.modules.pop("run", None)
v4 = load("v4", K4 / "verify.py", [K4, K4 / "src"])

t0 = time.process_time()
out = {"k6cn4": {"checked": 0, "weak": [], "certified": 0}, "k4": {"checked": 0, "weak": [], "certified": 0}}

for fam, md, B, c in pl.planted():
    for m in range(max(1, c - 4), c):
        out["k6cn4"]["checked"] += 1
        if v6.block6_witness(m) is None:
            cert = certify.cert_block(m, 6); ok = certify.check_cert(cert)
            out["k6cn4"]["weak"].append({"what": "b6", "fam": fam, "B": B, "bits": c.bit_length(), "m": str(m), "fallback_ok": ok})
            out["k6cn4"]["certified"] += ok
    for n in (c + 1, c + 2):
        if n < 8: continue
        out["k6cn4"]["checked"] += 1
        if v6.cn4_witness(n) is None:
            cert = certify.cert_cn4(n); ok = certify.check_cert(cert)
            out["k6cn4"]["weak"].append({"what": "cn4", "fam": fam, "B": B, "bits": c.bit_length(), "n": str(n), "fallback_ok": ok})
            out["k6cn4"]["certified"] += ok

def pell_unit(D):
    return pl.pell_unit(D)

H4 = {(1,): None}
LIM = {("E", 2, 1): 2 ** 124.424208, ("E", 2, 3): 2 ** 143.074904, ("E", 1, 1): 2 ** 143.074904}
k4cands = set()
for B, a, kap in ((2, 1, 1), (2, 125, 1), (2, 3, 3), (2, 3 * 125, 3), (10, 1, 1), (10, 3, 3)):
    b = B // 2
    key = ("E", B % 3, kap)
    u, w = pell_unit(a * B)
    for y in range(1, 20000):
        t = a * y * y - 1
        if t % B or isqrt(t // B) ** 2 != t // B: continue
        h = isqrt(t // B)
        for _ in range(300):
            cc = B * h * h
            if cc * b ** 3 > LIM[key]: break
            if cc >= 2 and h % b == 0 and cc % 2 == 0 and (kap == 1 or (cc + 1) % 9):
                k4cands.add(cc)
            y, h = y * u + B * h * w, h * u + a * y * w
for cc in sorted(k4cands):
    for mm in (cc - 1, cc - 2):
        if mm < 1: continue
        out["k4"]["checked"] += 1
        if v4.block_witness(mm) is None:
            cert = certify.cert_block(mm, 4); ok = certify.check_cert(cert)
            out["k4"]["weak"].append({"what": "b4", "bits": cc.bit_length(), "m": str(mm), "fallback_ok": ok})
            out["k4"]["certified"] += ok
out["k4"]["candidates"] = len(k4cands)
out["k4"]["largest_bits"] = max(c.bit_length() for c in k4cands)
out["cpu_s"] = round(time.process_time() - t0, 1)
print(json.dumps(out, indent=1))
(HERE / "preflight_witness.json").write_text(json.dumps(out, indent=1))
