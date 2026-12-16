"""Independent audit of every residue-class reduction in the Erdos 137 (k = 3..7) + powerful C(n,4) pipeline.

Written from scratch for THEORY_AUDIT.md; it imports nothing from erdos-137-k4/ or erdos-137-k6-cn4/.
Standard library only.  Runtime: a few seconds, RSS < 50 MB.

  python3 audit_classes.py            run every check, print a report, exit 1 on any failure

What it checks (section numbers refer to THEORY_AUDIT.md):
  S1  EMW Thm 15.3 bounds recomputed in 60-digit decimal arithmetic for every (column, P(c), P(c^2-1)).
  S2  Theorem 1: no residual class for k = 5 (mod 36) or k = 7 (mod 900); robustness re-run with
      valuations capped at 3 (mod 216 and mod 27000), which must give the same answer.
  S3  k = 4: residual classes mod 36 / 72, designated centres, bounds, ring family and key.
  S4  k = 6: residual classes mod 3600 and their designated centres.
  S5  C(n,4): residual classes mod 432 and their designated centres.
  S6  Covering: for every residual class of k = 4, 6 and C(n,4), every concrete lift c' = c + Q t
      (t over a full period of the higher 2- and 3-adic digits) is assigned, from its own
      factorisation at 2 and 3, to a search whose bound H exceeds the class's EMW bound.
"""
import sys
from collections import Counter
from decimal import Decimal as D, getcontext
from math import prod

getcontext().prec = 60
FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("   FAIL:", msg)


# ------------------------------------------------------------------ S1: EMW Theorem 15.3 at b = sqrt 3, D = 1
S3 = D(3).sqrt()
A0 = D(2) - D(19) / (6 * S3)
Y = D(2) - D(2) / S3
R = D(7) / S3
C2 = {0: D("15.625"), 1: D("14.22431"), 2: D("13.1952"), 3: D("13.3491")}   # D odd, v2(N) = 0, 1, 2, >= 3
LN2 = D(2).ln()


def bits(col, PN, PN2):
    """log2 of exp((C2 + Y log P(N) + R/2 log P(N^2-1)) / A0): EMW 15.3 says log2 W_*(N) is below this."""
    return (C2[col] + Y * D(PN).ln() + R / 2 * D(PN2).ln()) / A0 / LN2


# production search heights (decimal exponents K, H = ceil(2^K)), as stated in the two packages
K4 = {("E", 1, 1): D("143.074904"), ("E", 2, 3): D("143.074904"), ("E", 2, 1): D("124.424208"),
      ("P", 1, 1): D("130.799632"), ("P", 2, 3): D("130.799632"),
      ("Q", 1, 1): D("130.799632"), ("Q", 2, 3): D("130.799632")}
K3 = D(132)
NEW = {"TA": D("139.071170"), "TB": D("139.071170"), "UE": D("132.226069"), "UP": D("119.950797"),
       "UQ": D("119.950797"), "VP": D("112.148936"), "VQ": D("112.148936")}


def v(p, x):
    if x == 0:
        return 99
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def local_ok(block, ps, lo, hi):
    """Sub-block block[lo:hi] is locally powerful: total v_p != 1 for each local prime p."""
    return all(sum(min(v(p, t), 2) for t in block[lo:hi]) != 1 for p in ps)


def residual(m, k, ps):
    blk = [m + i for i in range(k)]
    if not local_ok(blk, ps, 0, k):
        return False
    return not any(local_ok(blk, ps, s, s + L) for L in range(3, k) for s in range(k - L + 1))


def centre_data(c, ps):
    col = min(v(2, c), 3)
    PN = prod(p for p in ps if v(p, c) == 1)
    PN2 = prod(p for p in ps if p > 2 and v(p, c - 1) + v(p, c + 1) == 1)
    if 2 in ps and v(2, (c - 1) * (c + 1)) == 1:
        PN2 *= 2                              # never happens; kept so the claim is tested, not assumed
    return col, PN, PN2


def designated(m, k, ps):
    best = None
    for i in range(1, k - 1):
        d = centre_data(m + i, ps)
        b = bits(*d)
        if best is not None and abs(b - best[0]) < D("1e-9"):
            check(best[2] == d, f"tie with different data at m={m}")
        if best is None or b < best[0]:
            best = (b, i, d)
    return best


def s1():
    print("S1  EMW 15.3 bounds (60-digit decimal):")
    print(f"    A0 = {A0:.20f}  (stated: in (0.17172414756, 0.17172414757))")
    check(D("0.17172414756") < A0 < D("0.17172414757"), "A0 enclosure")
    rows = [((0, 1, 1), "131.269308", "k=3 odd centre"), ((0, 3, 1), "139.0711691", "k6/cn4 worst (T)"),
            ((1, 6, 1), "132.226069", "UE"), ((1, 2, 3), "143.074904", "k4 worst"),
            ((3, 1, 3), "130.799632", "k4 col 3"), ((2, 1, 3), "129.506682", "k4 col 2"),
            ((1, 2, 1), "124.424208", "k4 E(2,1)"), ((3, 3, 1), "119.950797", "U col 3"),
            ((2, 3, 1), "118.657848", "U col 2"), ((3, 1, 1), "112.148936", "EMW step 1"),
            ((2, 1, 1), "110.855986", "col 2 plain"), ((0, 1, 3), "149.920004", "binom(n,3) worst")]
    for d, ref, what in rows:
        b = bits(*d)
        print(f"    (col,P,P2)={d}: log2 bound = {b:.10f}   stated {ref:>12}  [{what}]")
        check(b < D(ref) and D(ref) - b < D("2e-6"), f"bound {d} vs {ref}")
    # EMW Thm 15.4 step 2: D = 2 even column, P = 1: (12.823642 + 5R/6 log 2)/A0
    st2 = (D("12.823642") + 5 * R / 6 * LN2) / A0 / LN2
    print(f"    EMW Thm 15.4 reproduction: d=1 -> {bits(3, 1, 1):.6f} (paper 112.15), d=2 -> {st2:.6f} (paper 127.35)")
    check(bits(3, 1, 1) < D("112.15") and st2 < D("127.35"), "EMW 15.4 reproduction")
    margin = D(132) * A0 * LN2 - C2[0]
    print(f"    k=3 margin: K=132 works for any C2 < {C2[0] + margin:.6f} (slack {margin:.6f} over 15.625)")


def s2():
    print("S2  Theorem 1 (zero search):")
    for k, ps, Q2 in ((5, (2, 3), 36), (7, (2, 3, 5), 900)):
        res = [m for m in range(Q2) if residual(m, k, ps)]
        print(f"    k={k}: residual classes mod {Q2}: {res}")
        check(res == [], f"k={k} has residual classes")
        # robustness: the same enumeration with true valuations over a 6x-27x longer range
        Q3 = prod(p ** 3 for p in ps)
        res3 = [m for m in range(1, Q3 + 1) if residual(m, k, ps)]
        print(f"    k={k}: re-run over m = 1..{Q3} with exact valuations: {len(res3)} residual")
        check(res3 == [], f"k={k} robustness")
    # and the converse direction: every powerful k-block for k=5,7 would contain a powerful sub-block;
    # sanity: show the sub-block lengths actually used
    for k, ps, Q2 in ((5, (2, 3), 36), (7, (2, 3, 5), 900)):
        need = Counter()
        for m in range(Q2):
            blk = [m + i for i in range(k)]
            if not local_ok(blk, ps, 0, k):
                continue
            L = min(L for L in range(3, k) for s in range(k - L + 1) if local_ok(blk, ps, s, s + L))
            need[L] += 1
        print(f"    k={k}: locally powerful classes by shortest locally powerful sub-block length: {dict(sorted(need.items()))}")


# ------------------------------------------------------------------ the covering rule (independent statement)
def bmod12_and_kind(c):
    """From a concrete c: (parity of c, B mod 12, v3(c)) where B = squarefree part of c.
    The prime-to-6 part of B is congruent mod 24 to the prime-to-6 part of c (h'^2 = 1 mod 24)."""
    e2, e3 = v(2, c), v(3, c)
    r = c // (2 ** e2 * 3 ** e3)
    B12 = (2 ** (e2 % 2) * 3 ** (e3 % 2) * r) % 12
    return B12


def stype(c):
    e = v(2, c + 1)
    return {1: "S1", 2: "S2a", 3: "S2b"}.get(e, "S2a")


def searches_for(c, small):
    """All searches whose defining conditions this c (assumed to come from a powerful block / binomial)
    satisfies, with the bound K of the search.  Conditions are stated per PROOF.md / PROOF_PLAN.md and
    re-derived here from c's 2- and 3-adic digits only."""
    B12 = bmod12_and_kind(c)
    out = []
    if c % 2:                                          # odd centre
        st = stype(c)
        if v(3, c) == 1:
            if B12 == 9 and st == "S1":
                out.append(("TA", NEW["TA"]))
            if B12 == 3 and st in ("S2a", "S2b"):
                out.append(("TB", NEW["TB"]))
        elif v(3, c) != 1:
            out.append(("k3-" + st, K3))               # k = 3 run: odd powerful c, (c+1)/kappa powerful
    else:                                              # even centre
        kappa = 3 if v(3, c + 1) == 1 else 1
        ring = {2: "E", 6: "E", 10: "E", 1: "P", 5: "P", 9: "P", 3: "Q", 7: "Q", 11: "Q"}[B12]
        if B12 % 3 == 0:
            if kappa == 1:
                out.append(("U" + ring, NEW["U" + ring]))
        else:
            key = (ring, B12 % 3, kappa)
            if key in K4:
                out.append(("k4-%s(%d,%d)" % key, K4[key]))
            elif kappa == 1 and B12 % 3 == 2 and ring in "PQ":
                out.append(("V" + ring, NEW["V" + ring]))
    return out


def covering(name, k, ps, Q, resid_fn, require_5_ok):
    """For each residual class mod Q: lift the designated centre through t = 0..T-1 and assign each lift."""
    T = 2 ** 5 * 3 ** 4          # enough lifts to realise every higher 2-adic (up to 2^9) / 3-adic digit
    used, hist, n = Counter(), Counter(), 0
    for m in range(Q):
        if not resid_fn(m):
            continue
        n += 1
        b, i, d = designated(m, k, ps)
        hist[(round(float(b), 6), d)] += 1
        for t in range(T):
            mm = m + Q * t + Q * T            # keep c large and positive
            c = mm + i
            check(centre_data(c, ps) == d, f"{name}: lift changes EMW data m={m} t={t}")
            if require_5_ok:
                check(v(5, c) != 1 and v(5, c + 1) != 1, f"{name}: 5 simple at centre or c+1, m={m}")
            # every local prime >= 5 not simple in c: then b_w | h (Lemma 5.1)
            if c % 2 == 1:
                check(v(3, c + 1) != 1 or v(3, c) >= 1, f"{name}: 3 simple in odd c+1, m={m}")
            S = searches_for(c, ps)
            check(len(S) >= 1, f"{name}: class m={m} (lift t={t}, c={c}) NOT COVERED")
            for lab, K in S:
                check(b < K, f"{name}: class m={m} bound {b} >= search {lab} K={K}")
                used[lab] += 1
    return n, hist, used


def k4_resid(m):
    return residual(m, 4, (2, 3))


def k6_resid(m):
    return residual(m, 6, (2, 3, 5))


def cn4_resid(m):
    blk = [m + i for i in range(4)]
    return sum(v(2, t) for t in blk) - 3 != 1 and sum(v(3, t) for t in blk) - 1 != 1


def s3():
    print("S3  k = 4:")
    r36 = [m for m in range(36) if k4_resid(m)]
    print(f"    residual classes mod 36: {r36}")
    check(r36 == [3, 9, 12, 21, 24, 30], "k4 classes mod 36")
    rows = []
    for m in range(72):
        if k4_resid(m):
            b, i, d = designated(m, 4, (2, 3))
            c = m + i
            rows.append((m, i, d, float(b)))
            print(f"    m = {m:2d} mod 72: centre m+{i}, (col,P(c),P(c^2-1)) = {d}, log2 bound {b:.6f}, "
                  f"v2(c)={min(v(2, c + 72 * 1000), 3)}{'+' if v(2, c + 72000) >= 3 else ''}, c mod 3 = {c % 3}")
            check(c % 2 == 0 and c % 3 != 0, f"k4 centre m={m} not even / divisible by 3")
    n, hist, used = covering("k4", 4, (2, 3), 72, k4_resid, False)
    print(f"    {n} classes mod 72; bounds {dict(hist)}")
    print(f"    lifts per covering search: {dict(sorted(used.items()))}")
    check(n == 12, "k4 class count")
    check(max(h[0] for h in hist) < 143.0749045, "k4 worst bound")


def s4():
    print("S4  k = 6:")
    n, hist, used = covering("k6", 6, (2, 3, 5), 3600, k6_resid, True)
    print(f"    {n} residual classes mod 3600 (stated 256)")
    check(n == 256, "k6 class count")
    for (b, d), c in sorted(hist.items(), reverse=True):
        print(f"      log2 W_* < {b:.6f}  (col,P,P2) = {d}: {c} classes")
    print(f"    lifts per covering search: {dict(sorted(used.items()))}")
    n1800 = sum(1 for m in range(1800) if residual(m, 6, (2, 3, 5)))
    print(f"    (cross-check: {n1800} residual classes mod 1800 with v2 capped implicitly; harvest stated 128)")


def s5():
    print("S5  C(n,4) (m = n-3):")
    n, hist, used = covering("cn4", 4, (2, 3), 432, cn4_resid, False)
    print(f"    {n} residual classes mod 432 (stated 240)")
    check(n == 240, "cn4 class count")
    for (b, d), c in sorted(hist.items(), reverse=True):
        print(f"      log2 W_* < {b:.6f}  (col,P,P2) = {d}: {c} classes")
    print(f"    lifts per covering search: {dict(sorted(used.items()))}")
    check(not any(k.startswith("k3-S2b") for k in used), "cn4 uses S2b (impossible: v2(C(n,4)) would be 1)")


if __name__ == "__main__":
    s1(); s2(); s3(); s4(); s5()
    print()
    print("AUDIT-CLASSES:", "PASS" if not FAIL else f"FAIL ({len(FAIL)}): {FAIL[:10]}")
    sys.exit(1 if FAIL else 0)
