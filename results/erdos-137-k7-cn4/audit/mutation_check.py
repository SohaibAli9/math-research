"""Power check for diff_test_cpp.py: plant known bugs in patched copies of the solvers (in cpp_bin/)
and confirm the differential and boundary tests FAIL on every mutant. Package files are not touched.

Usage: python3 mutation_check.py
"""
import subprocess as sp
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import diff_test_cpp as D  # noqa: E402

MUTANTS = {  # name -> (tag, old, new): each a single realistic bug
    "M1 height boundary > -> >=": ("both", "if (of || cmp(M, Lb) > 0) return;", "if (of || cmp(M, Lb) >= 0) return;"),
    "M2 Lb drops the +1 (floor(floor(H/bw^3)/kappa))": ("both", "    x = add_small(x, 1);\n", "\n"),
    "M3 target-2 cone prune > -> >=": ("both", "if (s > (T)target || s < -(T)target) return;", "if (s >= (T)target || s <= -(T)target) return;"),
    "M4 conjugate symmetry x >= 0 -> x > 0": ("k4", "if (on11 && x >= 0)", "if (on11 && x > 0)"),
    "M5 conjugate symmetry x >= 0 -> x > 0": ("k6", "a2, a3, x >= 0);", "a2, a3, x > 0);"),
}
HS, HR = 10 ** 9 + 7, 10 ** 8 + 37


def build(name, tag, old, new):
    out = {}
    for t, src in (("k4", D.SRC4), ("k6", D.SRC6)):
        if tag not in ("both", t): continue
        text = src.read_text()
        assert text.count(old) == 1, (name, t)
        p = D.BIN / f"mut_{t}.cpp"
        p.write_text(text.replace(old, new))
        for var, fl in (("strict", []), ("relax", ["-DRELAX_B3"])):
            exe = D.BIN / f"mut_{t}_{var}"
            sp.run(D.CXX + fl + [str(p), "-o", str(exe)], check=True)
            out[(t, var)] = exe
    return out


def suite(bins):
    """Same tests as diff_test_cpp quick mode, restricted to the binaries built for this mutant."""
    D.RESULTS.clear()
    for tag, var in list(bins):
        relax = var == "relax"
        H = HR if relax else HS
        fams = [(f, {m: H for m in D.K4_SUB}) for f in "EPQ"] if tag == "k4" else \
               [(f, {m: H for m in ms}) for f, ms in D.K6_MODES.items()]
        for fam, mh in fams:
            try:
                ref, _ = D.diff_test(f"{tag} {fam} {var}", tag, bins[(tag, var)], fam, mh, relax)
                if ref: D.boundary_tests(bins, tag, fam, {m: 1 for m in mh}, relax, ref, nmax=2)
            except AssertionError as e:
                D.record(f"{tag} {fam} {var} crashed", False, err=str(e)[:200])
    return [r for r in D.RESULTS if not r["ok"]]


if __name__ == "__main__":
    allcaught = True
    for name, (tag, old, new) in MUTANTS.items():
        fails = suite(build(name, tag, old, new))
        caught = len(fails) > 0
        allcaught &= caught
        print(f"MUTANT {name}: {'CAUGHT' if caught else 'NOT CAUGHT'} ({len(fails)} failing tests; first: "
              f"{fails[0]['test'] if fails else '-'})", flush=True)
    print("MUTATION-CHECK: " + ("PASS (every mutant caught)" if allcaught else "FAIL"))
