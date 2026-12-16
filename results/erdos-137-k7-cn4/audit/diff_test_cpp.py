"""Independent differential and boundary tests for the C++ lattice solvers (CPP_SOLVER_AUDIT.md).

Shares no code with the packages. The packages' sources are only compiled (into audit/cpp_bin/)
and run as black boxes; run.py is called once as a subprocess to read its production H table.

Reference (exact Python integers): enumerate every powerful M = a^2 b^3 (b squarefree) first,
set c = kappa*M - 1, and keep c when c = B h^2 for a squarefree B of the family with the family's
side conditions. This runs in the opposite direction from the package brute force, which enumerates
(B, h) and tests c + 1 for powerfulness.

Usage: python3 diff_test_cpp.py [quick]
Writes diff_test_cpp.json next to this file and prints a PASS/FAIL line per test.
"""
import hashlib
import json
import resource
import subprocess as sp
import sys
import time
from bisect import bisect_right
from decimal import Decimal, getcontext
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent  # emw-harvest
SRC4 = ROOT / "erdos-137-k4" / "src" / "search137k4.cpp"
SRC6 = ROOT / "erdos-137-k6-cn4" / "src" / "search_k6cn4.cpp"
BIN = HERE / "cpp_bin"
CXX = ["g++", "-O2", "-std=gnu++17", "-march=x86-64-v2", "-w"]
QUICK = len(sys.argv) > 1 and sys.argv[1] == "quick"
RESULTS = []


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


# ---------------------------------------------------------------- builds
# forced-path variants: each patch must match exactly once in the source text
FORCE_PATCHES = [
    ("if (!__builtin_mul_overflow(c.x, L.TA[d][i][j], &p1)", "if (false && !__builtin_mul_overflow(c.x, L.TA[d][i][j], &p1)"),
    ("try { longside<d, i64>(L, w, (i64)m); }", "try { longside<d, i128>(L, w, (i64)m); }"),
    ("if (!lb_fits) return max_root(F, d, Lb);", "return max_root(F, d, Lb);"),
]


def build():
    BIN.mkdir(exist_ok=True)
    out = {}
    for tag, src in (("k4", SRC4), ("k6", SRC6)):
        text = src.read_text()
        forced = text
        for old, new in FORCE_PATCHES:
            assert forced.count(old) == 1, (tag, old)
            forced = forced.replace(old, new)
        fsrc = BIN / f"{tag}_forced.cpp"
        fsrc.write_text(forced)
        for var, path, flags in (("strict", src, []), ("relax", src, ["-DRELAX_B3"]),
                                 ("forced", fsrc, []), ("forced_relax", fsrc, ["-DRELAX_B3"])):
            exe = BIN / f"{tag}_{var}"
            sp.run(CXX + flags + [str(path), "-o", str(exe)], check=True)
            out[(tag, var)] = exe
    return out


# ---------------------------------------------------------------- number theory (independent)
def squarefree(n):
    if n < 1: return False
    p = 2
    while p * p <= n:
        if n % (p * p) == 0: return False
        p += 1
    return True


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1 if p == 2 else 2
    if n > 1: f[n] = f.get(n, 0) + 1
    return f


def powerful_small(n):
    """Trial division to n^(1/3); the rest has at most two prime factors, so it is powerful iff 1 or a square."""
    if n < 1: return False
    p = 2
    while p * p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0: n //= p; e += 1
            if e == 1: return False
        p += 1 if p == 2 else 2
    return n == 1 or isqrt(n) ** 2 == n


def v2(n):
    return (n & -n).bit_length() - 1


_PW = {"X": 0, "L": []}


def powerful_upto(X):
    """Sorted list of all powerful M <= X, generated as a^2 b^3 with b squarefree (unique form)."""
    if X > _PW["X"]:
        L = []
        b = 1
        while b ** 3 <= X:
            if squarefree(b):
                b3 = b ** 3
                L.extend(a * a * b3 for a in range(1, isqrt(X // b3) + 1))
            b += 1
        L.sort()
        _PW["X"], _PW["L"] = X, L
    L = _PW["L"]
    return L[:bisect_right(L, X)]


# ---------------------------------------------------------------- family definitions (from the
# solvers' documented searched sets, re-derived from PROOF.md S5 / PROOF_PLAN.md S5)
def k4_bw(B): return B if B % 2 else B // 2
def k6_bw(B): return B // gcd(B, 6)


K4_FAM = {"E": 2, "P": 1, "Q": 3}  # B mod 4
# mode -> (kappa, B mod 3, extra condition on M)
K4_SUB = {"k1": (1, 1, None), "k3": (3, 2, lambda M: M % 3 != 0), "k1b": (1, 2, None)}
K6_R12 = {"TA": 9, "TB": 3, "UE": 6, "UP": 9, "UQ": 3, "VP": 5, "VQ": 11}
# mode -> (family, kappa, parity of c, extra on B, extra on M)
K6_SUB = {"S1": ("TA", 2, 1, None, lambda M: M % 2 == 1),
          "S2a": ("TB", 4, 1, None, None),
          "S2b": ("TB", 8, 1, lambda B: B % 8 == 7, lambda M: M % 2 == 1),
          "UE": ("UE", 1, 0, None, None), "UP": ("UP", 1, 0, None, None), "UQ": ("UQ", 1, 0, None, None),
          "VP": ("VP", 1, 0, None, None), "VQ": ("VQ", 1, 0, None, None)}
K6_MODES = {"TA": ["S1"], "TB": ["S2a", "S2b"], "UE": ["UE"], "UP": ["UP"], "UQ": ["UQ"], "VP": ["VP"], "VQ": ["VQ"]}


def sub_spec(tag, fam, mode):
    """(kappa, parity, B-predicate, M-predicate, bw function)."""
    if tag == "k4":
        kap, r3, mc = K4_SUB[mode]
        return kap, 0, (lambda B: B % 4 == K4_FAM[fam] and B % 3 == r3), mc, k4_bw
    f, kap, par, bc, mc = K6_SUB[mode]
    assert f == fam
    return kap, par, (lambda B: B % 12 == K6_R12[fam] and (bc is None or bc(B))), mc, k6_bw


def bmax_ref(bw, H, relax):
    """Every member has c >= B (h >= 1), and c >= B bw^2 when bw | h; with c bw^3 <= H."""
    B, last = 1, 1
    while B < 1 << 26:
        w = bw(B)
        if (B * w ** 3 if relax else B * w ** 5) <= H: last = B
        elif B > 64 and B * max(1, B // 6) ** (3 if relax else 5) > H: break
        B += 1
    return last


def reference(tag, fam, modes_H, relax, Bl=1, Bh=None):
    """Set of (c, mode) in the searched sets, for B in [Bl, Bh]."""
    rows = set()
    for mode, H in modes_H.items():
        if H == 0: continue
        kap, par, bpred, mpred, bw = sub_spec(tag, fam, mode)
        top = bmax_ref(bw, H, relax) if Bh is None else Bh
        Ms = powerful_upto((H + 1) // kap)
        cs = [kap * M - 1 for M in Ms if (mpred is None or mpred(M))]
        cs = [c for c in cs if c >= 2 and c % 2 == par]
        for B in range(Bl, top + 1):
            if not bpred(B) or not squarefree(B): continue
            w = bw(B)
            lim = H // w ** 3
            for c in cs[:bisect_right(cs, lim)]:
                if c % B: continue
                q = c // B
                h = isqrt(q)
                if h * h != q: continue
                if not relax and h % w: continue
                rows.add((c, mode))
    return rows


def member(tag, mode, c, B, H, relax):
    """Independent predicate: is c in the searched set of mode (for its B)?"""
    fam = None
    if tag == "k4":
        fam = {2: "E", 1: "P", 3: "Q"}.get(B % 4)
        if fam is None: return False
    else:
        fam = K6_SUB[mode][0]
    kap, par, bpred, mpred, bw = sub_spec(tag, fam, mode)
    if not (bpred(B) and squarefree(B) and c >= 2 and c % 2 == par and c % B == 0): return False
    q = c // B; h = isqrt(q)
    if h * h != q or (not relax and h % bw(B)) or c * bw(B) ** 3 > H: return False
    if (c + 1) % kap: return False
    M = (c + 1) // kap
    if mpred is not None and not mpred(M): return False
    return M.bit_length() > 60 or powerful_small(M)


# ---------------------------------------------------------------- solver runs
def run_solver(exe, args):
    r = sp.run([str(exe)] + [str(a) for a in args], text=True, capture_output=True)
    assert r.returncode == 0, (exe.name, args, r.returncode, r.stderr[-400:])
    lines = r.stdout.splitlines()
    assert lines and lines[-1].startswith("passed "), (exe.name, args, lines[-1:])
    hits = [l for l in lines[:-1]]
    assert all(l.startswith("hit ") for l in hits) and int(lines[-1].split()[1]) == len(hits), (exe.name, args)
    rows = []
    for l in hits:
        d = dict(kv.split("=", 1) for kv in l.split()[2:])
        rows.append((l.split()[1], {k: int(v) for k, v in d.items()}))
    stats = dict(kv.split("=", 1) for kv in lines[-1].split()[2:])
    return rows, stats


def solver_rows(tag, exe, fam, modes_H, al=1, ah=10 ** 9, Bl=1, Bh=None, jj=0, nj=1, relax=False):
    if tag == "k4":
        Hs = [modes_H.get(m, 0) for m in ("k1", "k3", "k1b")]
        args = [fam] + Hs + [al, ah, Bl, Bh, jj, nj]
    else:
        args = [fam, max(modes_H.values()), al, ah, Bl, Bh, jj, nj]
    rows, stats = run_solver(exe, args)
    got, extra, bad = set(), set(), []
    for mode, d in rows:
        c, B, kap, m, q, r = d["N"], d["B"], d["kappa"], d["m"], d["q"], d["r"]
        if c + 1 != kap * m ** (5 - r) * q ** r or r not in (2, 3):
            bad.append(("identity", mode, c)); continue
        H = modes_H[mode] if tag == "k4" else max(modes_H.values())  # one H per k6 family
        if member(tag, mode, c, B, H, relax):
            got.add((c, mode))
        else:
            M = (c + 1) // kap
            documented = (tag == "k4" and mode == "k3" and M % 3 == 0) or (tag == "k6" and mode == "S2b" and v2(c + 1) > 3)
            if documented: extra.add((c, mode))
            else: bad.append(("not-member", mode, c, B))
    return got, extra, bad, stats


def record(name, ok, **info):
    RESULTS.append({"test": name, "ok": bool(ok), **info})
    print(("PASS " if ok else "FAIL ") + name + "  " + json.dumps(info, default=str)[:300], flush=True)


def diff_test(name, tag, exe, fam, modes_H, relax, Bl=1, Bh=None):
    kap0, par0, bp0, mp0, bw = sub_spec(tag, fam, next(iter(modes_H)))
    if Bh is None:
        Bh = max(bmax_ref(sub_spec(tag, fam, m)[4], H, relax) for m, H in modes_H.items() if H)
    ref = reference(tag, fam, modes_H, relax, Bl, Bh)
    got, extra, bad, st = solver_rows(tag, exe, fam, modes_H, Bl=Bl, Bh=Bh, relax=relax)
    missing, spurious = ref - got, got - ref
    record(name, not missing and not spurious and not bad, ref=len(ref), solver=len(got), extra_documented=len(extra),
           missing=sorted(missing)[:5], spurious=sorted(spurious)[:5], bad=bad[:5], Bh=Bh, stats=st)
    return ref, got


# ---------------------------------------------------------------- production H, independently
K4_K = {"E": {"k1": "143.074904", "k3": "143.074904", "k1b": "124.424208"},
        "P": {"k1": "130.799632", "k3": "130.799632"}, "Q": {"k1": "130.799632", "k3": "130.799632"}}
K6_K = {"TA": "139.071170", "TB": "139.071170", "UE": "132.226069", "UP": "119.950797", "UQ": "119.950797",
        "VP": "112.148936", "VQ": "112.148936"}


def ceil_2pow(k):
    getcontext().prec = 150
    x = Decimal(2) ** Decimal(k)
    n = int(x)
    H = n if Decimal(n) == x else n + 1
    assert Decimal(H - 1) < x <= Decimal(H)
    return H


def check_table():
    want = {}
    for f, d in K4_K.items():
        for m, k in d.items(): want[("k4", f, m)] = ceil_2pow(k)
    for f, k in K6_K.items(): want[("k6", f)] = ceil_2pow(k)
    t4 = sp.run([sys.executable, "src/run.py", "table"], cwd=ROOT / "erdos-137-k4", text=True, capture_output=True, check=True).stdout
    t6 = sp.run([sys.executable, "src/run.py", "table"], cwd=ROOT / "erdos-137-k6-cn4", text=True, capture_output=True, check=True).stdout
    ok = True
    for l in t4.splitlines():
        f, h11, h23, h21 = l.split()[:4]
        ok &= int(h11) == want[("k4", f, "k1")] and int(h23) == want[("k4", f, "k3")]
        ok &= int(h21) == (want[("k4", f, "k1b")] if f == "E" else 0)
    for l in t6.splitlines():
        f, k, H = l.split()[:3]
        ok &= k == K6_K[f] and int(H) == want[("k6", f)]
    record("production H = ceil(2^K) (Decimal, 150 digits) matches run.py table", ok)
    return want


# ---------------------------------------------------------------- Pell-orbit planted solutions
def pell_unit(N):
    """Fundamental solution of x^2 - N z^2 = 1 (N not a square), by the continued fraction of sqrt(N)."""
    a0 = isqrt(N); assert a0 * a0 != N
    m, d, a = 0, 1, a0
    p0, p1, q0, q1 = 1, a0, 0, 1
    while p1 * p1 - N * q1 * q1 != 1:
        m = d * a - m; d = (N - m * m) // d; a = (a0 + m) // d
        p0, p1, q0, q1 = p1, a * p1 + p0, q1, a * q1 + q0
    return p1, q1


def orbit(A, D, base, count=400):
    """Solutions of A y^2 - D h^2 = 1 from base by the fundamental unit of x^2 - A D z^2 = 1."""
    X, Z = pell_unit(A * D)
    assert X * X - A * D * Z * Z == 1
    y, h = base
    assert A * y * y - D * h * h == 1
    out = []
    for _ in range(count):
        out.append((y, h))
        y, h = y * X + D * h * Z, h * X + A * y * Z
    return out


# (tag, fam, mode, B, A = kappa*s^3, base (y, h)): c = B h^2, c + 1 = A y^2, M = s^3 y^2.
# With s = 1 the short s-vector has norm 1; P uses s = 5 (negative Pell), TA s = 5, S2b s = 5.
# No Q/k3 plant: c even forces M = (c+1)/3 == 3 mod 4, so M is never a square, and no base with a
# cube part s in {7, 11, ..., 47} exists for B < 600, h < 20000. Q/k3 is covered by the diff tests.
PLANTS = [("k4", "E", "k1", 10, 1, (19, 6)), ("k4", "E", "k3", 2, 3, (1, 1)), ("k4", "E", "k1b", 2, 1, (3, 2)),
          ("k4", "P", "k1", 1, 125, (61, 682)), ("k4", "Q", "k1", 7, 1, (8, 3)),
          ("k6", "TA", "S1", 249, 250, (1, 1)), ("k6", "TB", "S2b", 111, 1000, (1, 3)),
          ("k6", "TB", "S2a", 3, 4, (1, 1)), ("k6", "UE", "UE", 6, 1, (5, 2)), ("k6", "UP", "UP", 21, 1, (55, 12)),
          ("k6", "UQ", "UQ", 3, 1, (2, 1)), ("k6", "VP", "VP", 5, 1, (9, 4)), ("k6", "VQ", "VQ", 11, 1, (10, 3))]


def planted_tests(bins, Hprod):
    for tag, fam, mode, B, A, base in PLANTS:
        H = Hprod[(tag, fam, mode)] if tag == "k4" else Hprod[(tag, fam)]
        bw = (k4_bw if tag == "k4" else k6_bw)(B)
        kap = {1: 1, 3: 3, 4: 4, 125: 1, 250: 2, 1000: 8}[A]
        for relax in (False, True):   # strict membership if the orbit has a member below H_prod, else relaxed
            best = None
            for y, h in orbit(A, B, base):
                c = B * h * h
                if c * bw ** 3 > H: break
                if member_big(tag, mode, c, B, h, H, A // kap * y * y, relax): best = (c, y, h)
            if best: break
        assert best, (tag, fam, mode)
        c, y, h = best
        ceil_ = c * bw ** 3
        exe = bins[(tag, "relax" if relax else "strict")]
        res = {}
        for label, Ht in (("H_prod", H), ("H=c*bw^3", ceil_), ("H=c*bw^3-1", ceil_ - 1)):
            found, jj_used, st = False, None, None
            for jj in range(0, 8):
                got, extra, bad, st = solver_rows(tag, exe, fam, {mode: Ht}, Bl=B, Bh=B, jj=jj, nj=1024, relax=relax)
                assert not bad, bad
                if (c, mode) in got: found, jj_used = True, jj; break
            res[label] = {"found": found, "jj": jj_used, "stats": st}
        ok = res["H_prod"]["found"] and res["H=c*bw^3"]["found"] and not res["H=c*bw^3-1"]["found"]
        record(f"planted {tag} {fam}/{mode} B={B} {'relax' if relax else 'strict'}: c*bw^3 = 2^{(ceil_).bit_length() - 1}+, at H_prod, at c*bw^3, absent at c*bw^3-1",
               ok, c=c, log2_c_bw3=round(float(Decimal(ceil_).ln() / Decimal(2).ln()), 4), log2_Hprod=round(float(Decimal(H).ln() / Decimal(2).ln()), 4), res=res)


def member_big(tag, mode, c, B, h, H, M, relax):
    """Membership for planted c = B h^2 with c + 1 = kappa M, M = s^3 y^2 powerful by construction."""
    if tag == "k4":
        if c % 2 or (not relax and h % k4_bw(B)) or c * k4_bw(B) ** 3 > H: return False
        return not (mode == "k3" and M % 3 == 0)
    fam, kp, par, bc, mc = K6_SUB[mode]
    return c % 2 == par and (relax or h % k6_bw(B) == 0) and c * k6_bw(B) ** 3 <= H and (mc is None or mc(M)) \
        and (bc is None or bc(B))


# ---------------------------------------------------------------- CLI partition tests
def partition_tests(bins, tag, fam, modes_H, relax):
    exe = bins[(tag, "relax" if relax else "strict")]
    Bh = max(bmax_ref(sub_spec(tag, fam, m)[4], H, relax) for m, H in modes_H.items() if H)
    whole, _, _, _ = solver_rows(tag, exe, fam, modes_H, Bh=Bh, relax=relax)
    # j-slices, nj = 7
    js = set()
    for jj in range(7): js |= solver_rows(tag, exe, fam, modes_H, Bh=Bh, jj=jj, nj=7, relax=relax)[0]
    # a-blocks of width 2 and B-intervals split at every 5th B
    ab = set()
    amax = 1
    while 3 * (amax + 1) ** 2 <= 4 * Bh: amax += 1
    for al in range(1, amax + 1, 2): ab |= solver_rows(tag, exe, fam, modes_H, al=al, ah=al + 1, Bh=Bh, relax=relax)[0]
    bi = set()
    for bl in range(1, Bh + 1, 5): bi |= solver_rows(tag, exe, fam, modes_H, Bl=bl, Bh=min(bl + 4, Bh), relax=relax)[0]
    ok = whole == js == ab == bi and len(whole) > 0
    record(f"partition {tag} {fam} {'relax' if relax else 'strict'}: j-slices / a-blocks / B-intervals reunite", ok,
           whole=len(whole), jslices=len(js), ablocks=len(ab), bints=len(bi))


def boundary_tests(bins, tag, fam, modes_H, relax, ref, nmax=6):
    exe = bins[(tag, "relax" if relax else "strict")]
    bwf = k4_bw if tag == "k4" else k6_bw
    picks = sorted(ref, key=lambda t: -t[0])[:nmax] + sorted(ref)[:2]
    for c, mode in picks:
        # find B
        B = next(b for b in range(1, c + 1) if c % b == 0 and squarefree(b) and isqrt(c // b) ** 2 == c // b)
        e = c * bwf(B) ** 3
        sets = {}
        for lbl, H, Bl, Bh in (("H=c*bw^3,B=[B,B]", e, B, B), ("H=c*bw^3-1", e - 1, B, B),
                               ("Bl=B+1", e, B + 1, B + 9), ("Bh=B-1", e, max(1, B - 9), max(1, B - 1)),
                               ("B=[B-3,B]", e, max(1, B - 3), B), ("B=[B,B+3]", e, B, B + 3)):
            got = solver_rows(tag, exe, fam, {**{m: 0 for m in modes_H}, mode: H}, Bl=Bl, Bh=Bh, relax=relax)[0]
            sets[lbl] = (c, mode) in got
        if B == 1: sets["Bh=B-1"] = "n/a (B = 1)"
        ok = sets["H=c*bw^3,B=[B,B]"] and not sets["H=c*bw^3-1"] and not sets["Bl=B+1"] and sets["Bh=B-1"] in (False, "n/a (B = 1)") \
            and sets["B=[B-3,B]"] and sets["B=[B,B+3]"]
        record(f"boundary {tag} {fam}/{mode} {'relax' if relax else 'strict'} c={c} B={B}", ok, **sets)


def forced_tests(bins, tag, fam, modes_H, relax):
    a = bins[(tag, "relax" if relax else "strict")]
    b = bins[(tag, "forced_relax" if relax else "forced")]
    Bh = max(bmax_ref(sub_spec(tag, fam, m)[4], H, relax) for m, H in modes_H.items() if H)
    r1 = solver_rows(tag, a, fam, modes_H, Bh=Bh, relax=relax)
    r2 = solver_rows(tag, b, fam, modes_H, Bh=Bh, relax=relax)
    ok = r1[0] == r2[0] and r1[1] == r2[1] and int(r2[3]["wide"]) > 0
    record(f"forced paths {tag} {fam} {'relax' if relax else 'strict'}: wide S256 + i128-only + exact max_root == normal", ok,
           normal=len(r1[0]), forced=len(r2[0]), normal_stats=r1[3], forced_stats=r2[3])


def main():
    t0 = time.time()
    h0 = (sha(SRC4), sha(SRC6))
    bins = build()
    Hprod = check_table()
    Hs = 10 ** 9 + 7 if QUICK else 2 * 10 ** 11 + 3       # strict: deliberately not a power of 2
    Hr = 10 ** 8 + 37 if QUICK else 3 * 10 ** 9 + 19        # relax
    refs = {}
    for fam in "EPQ":
        mh = {"k1": Hs, "k3": Hs, "k1b": Hs}
        refs[("k4", fam, "strict")] = diff_test(f"diff k4 {fam} strict H={Hs}", "k4", bins[("k4", "strict")], fam, mh, False)[0]
        mr = {"k1": Hr, "k3": Hr, "k1b": Hr}
        refs[("k4", fam, "relax")] = diff_test(f"diff k4 {fam} relax H={Hr}", "k4", bins[("k4", "relax")], fam, mr, True)[0]
        # each sub-search alone, with distinct heights (0 disables the others)
        for m, Hm in (("k1", Hs // 3), ("k3", Hs // 5), ("k1b", Hs // 7)):
            diff_test(f"diff k4 {fam} only {m} H={Hm}", "k4", bins[("k4", "strict")], fam, {"k1": 0, "k3": 0, "k1b": 0, m: Hm}, False)
    for fam, modes in K6_MODES.items():
        refs[("k6", fam, "strict")] = diff_test(f"diff k6 {fam} strict H={Hs}", "k6", bins[("k6", "strict")], fam, {m: Hs for m in modes}, False)[0]
        refs[("k6", fam, "relax")] = diff_test(f"diff k6 {fam} relax H={Hr}", "k6", bins[("k6", "relax")], fam, {m: Hr for m in modes}, True)[0]
    # medium discriminants: a B-band far from the origin, relax build, larger H
    Hm = 10 ** 11 + 3 if not QUICK else 10 ** 10 + 3
    for tag, fam, modes, Bl, Bh in (("k4", "E", {"k1": Hm, "k3": Hm, "k1b": Hm}, 1500, 1800), ("k4", "Q", {"k1": Hm, "k3": Hm}, 1500, 1800),
                                    ("k6", "TB", {"S2a": Hm, "S2b": Hm}, 1500, 1800), ("k6", "UE", {"UE": Hm}, 1500, 1800),
                                    ("k6", "VQ", {"VQ": Hm}, 1500, 1800), ("k6", "TA", {"S1": Hm}, 1500, 1800)):
        diff_test(f"diff {tag} {fam} relax B in [{Bl},{Bh}] H={Hm}", tag, bins[(tag, "relax")], fam, modes, True, Bl, Bh)
    # boundaries at exact heights and exact B endpoints
    for (tag, fam, var), ref in refs.items():
        if not ref: continue
        modes = {"k1": 1, "k3": 1, "k1b": 1} if tag == "k4" else {m: 1 for m in K6_MODES[fam]}
        boundary_tests(bins, tag, fam, modes, var == "relax", ref, nmax=2 if QUICK else 3)
    # CLI partitions
    for tag, fam, modes in (("k4", "E", {"k1": Hr, "k3": Hr, "k1b": Hr}), ("k4", "Q", {"k1": Hr, "k3": Hr}),
                            ("k6", "TB", {"S2a": Hr, "S2b": Hr}), ("k6", "UQ", {"UQ": Hr})):
        partition_tests(bins, tag, fam, modes, True)
    # forced untested paths
    for tag, fam, modes in (("k4", "E", {"k1": Hr, "k3": Hr, "k1b": Hr}), ("k4", "Q", {"k1": Hr, "k3": Hr}),
                            ("k6", "TA", {"S1": Hr}), ("k6", "TB", {"S2a": Hr, "S2b": Hr}), ("k6", "UQ", {"UQ": Hr})):
        forced_tests(bins, tag, fam, modes, True)
    # production-height planted Pell solutions
    Hp = {}
    for f, d in K4_K.items():
        for m, k in d.items(): Hp[("k4", f, m)] = Hprod[("k4", f, m)]
    for f in K6_K: Hp[("k6", f)] = Hprod[("k6", f)]
    planted_tests(bins, Hp)
    h1 = (sha(SRC4), sha(SRC6))
    record("package sources unchanged during the audit", h0 == h1, sha=h1)
    ru = resource.getrusage(resource.RUSAGE_CHILDREN), resource.getrusage(resource.RUSAGE_SELF)
    summary = {"pass": sum(r["ok"] for r in RESULTS), "fail": sum(not r["ok"] for r in RESULTS), "wall_s": round(time.time() - t0, 1),
               "cpu_children_s": round(ru[0].ru_utime + ru[0].ru_stime, 1), "cpu_self_s": round(ru[1].ru_utime + ru[1].ru_stime, 1),
               "maxrss_children_MB": round(ru[0].ru_maxrss / 1024, 1), "maxrss_self_MB": round(ru[1].ru_maxrss / 1024, 1)}
    (HERE / ("diff_test_cpp_quick.json" if QUICK else "diff_test_cpp.json")).write_text(json.dumps({"summary": summary, "results": RESULTS}, indent=1, default=str))
    print("SUMMARY", json.dumps(summary))
    print("DIFF-TEST-CPP: " + ("PASS" if summary["fail"] == 0 else "FAIL"))


if __name__ == "__main__":
    main()
