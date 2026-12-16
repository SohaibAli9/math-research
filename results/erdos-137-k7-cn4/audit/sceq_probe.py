"""Probe for the one solver branch the mutation check could not cover (CPP_SOLVER_AUDIT.md, N3):
a sign-constant cone with |f(u+v)| == target (target 2: families Q, UQ, VQ). Builds instrumented
copies in cpp_bin/ that count how often the branch fires, and how often u+v is also within height.
Usage: python3 sceq_probe.py
"""
import subprocess as sp
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import diff_test_cpp as D  # noqa: E402

old = "            if (s > (T)target || s < -(T)target) return;\n"
new = old + ("            if (s == (T)target || s == -(T)target) { ++count_sceq;"
             " if (q[0] + 2 * q[1] + q[2] <= stop2) ++count_sceq_in; }\n")
for t, src in (("k4", D.SRC4), ("k6", D.SRC6)):
    s = src.read_text(); assert s.count(old) == 1
    s = s.replace(old, new).replace("static u64 count_hit = 0,", "static u64 count_sceq = 0, count_sceq_in = 0;\nstatic u64 count_hit = 0,")
    head, tail = s.rsplit("    return 0;\n}", 1)
    s = head + '    fprintf(stderr, "SCEQ %llu %llu\\n", count_sceq, count_sceq_in);\n    return 0;\n}' + tail
    p = D.BIN / f"sceq_{t}.cpp"; p.write_text(s)
    for var, fl in (("strict", []), ("relax", ["-DRELAX_B3"])):
        sp.run(D.CXX + fl + [str(p), "-o", str(D.BIN / f"sceq_{t}_{var}")], check=True)


def run(exe, args):
    r = sp.run([str(D.BIN / exe)] + [str(a) for a in args], capture_output=True, text=True, check=True)
    return [l for l in r.stderr.splitlines() if l.startswith("SCEQ")][0] + " | " + r.stdout.splitlines()[-1]


Hs, Hu, Hq = 2 * 10 ** 11 + 3, D.ceil_2pow("119.950797"), D.ceil_2pow("130.799632")
for lbl, exe, args in (
        ("k4 Q strict H=2e11", "sceq_k4_strict", ["Q", Hs, Hs, Hs, 1, 10 ** 9, 1, 200, 0, 1]),
        ("k6 UQ strict H=2e11", "sceq_k6_strict", ["UQ", Hs, 1, 10 ** 9, 1, 400, 0, 1]),
        ("k6 VQ strict H=2e11", "sceq_k6_strict", ["VQ", Hs, 1, 10 ** 9, 1, 400, 0, 1]),
        ("k4 Q relax H=1e12", "sceq_k4_relax", ["Q", 10 ** 12 + 3, 10 ** 12 + 3, 10 ** 12 + 3, 1, 10 ** 9, 1, 1500, 0, 1]),
        ("k6 UQ relax H=1e12", "sceq_k6_relax", ["UQ", 10 ** 12 + 3, 1, 10 ** 9, 1, 1500, 0, 1]),
        ("k6 VQ relax H=1e12", "sceq_k6_relax", ["VQ", 10 ** 12 + 3, 1, 10 ** 9, 1, 1500, 0, 1]),
        ("k6 UQ B in [3,400] H_prod jj=0/1024", "sceq_k6_strict", ["UQ", Hu, 1, 10 ** 9, 3, 400, 0, 1024]),
        ("k4 Q B in [7,400] H_prod jj=0/1024", "sceq_k4_strict", ["Q", Hq, Hq, 0, 1, 10 ** 9, 7, 400, 0, 1024])):
    print(lbl, "->", run(exe, args), flush=True)
