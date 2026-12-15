"""Independent exact checks of the finite claims in case1/CASE1_REPORT.md.

Written from scratch for the adversarial audit; imports nothing from the sprint.
Conventions: a Boolean function on F_2^4 is a 16-bit int (bit x is f(x)),
x in 0..15 with bit i = coordinate i. Pauli labels on 4 qubits are 8-bit ints
x | z << 4. Pure integer / F_2 arithmetic, plus numpy int8/int16 arrays.
"""
import itertools
import sys
from collections import Counter

import numpy as np

N = 16
FULL = (1 << N) - 1


def tt(fn):
    return sum((fn(x) & 1) << x for x in range(N))


def val(f, x):
    return (f >> x) & 1


def anf(f):
    a = [val(f, x) for x in range(N)]
    for i in range(4):
        for x in range(N):
            if x >> i & 1:
                a[x] ^= a[x ^ (1 << i)]
    return a


def degree(f):
    a = anf(f)
    return max((bin(m).count("1") for m in range(N) if a[m]), default=-1)


def shift(f, a):
    return tt(lambda x: val(f, x ^ a))


def deriv(f, a):
    return f ^ shift(f, a)


COORD = [tt(lambda x, i=i: x >> i & 1) for i in range(4)]
ONE = FULL


def lin(c):
    return tt(lambda x: bin(x & c).count("1") & 1)


AFFINE_BASIS = [ONE] + COORD


def rank(vecs):
    basis = []  # (pivot, vec) reduced
    rows = []
    for v in vecs:
        for r in rows:
            v = min(v, v ^ r)
        if v:
            rows.append(v)
    return len(rows)


def span_set(vecs):
    s = {0}
    for v in vecs:
        if v not in s:
            s |= {u ^ v for u in s}
    return s


def check_derivative_ranks():
    out = Counter()
    for f in range(1 << N):
        d = degree(f)
        ders = [deriv(f, a) for a in range(1, N)]
        r = rank(AFFINE_BASIS + ders) - 5
        out[(d, r)] += 1
    return out


def triangular_perms():
    """pi preserves cosets of W_i = span(e_0..e_{i-1}); coordinate j depends on x_j.. x_3."""
    perms = []
    for c3 in range(2):
        for g2 in range(4):  # function of x3
            for g1 in range(16):  # function of x2,x3
                for g0 in range(256):  # function of x1,x2,x3
                    p = []
                    for x in range(N):
                        x0, x1, x2, x3 = (x >> 0) & 1, (x >> 1) & 1, (x >> 2) & 1, (x >> 3) & 1
                        y3 = x3 ^ c3
                        y2 = x2 ^ (g2 >> x3 & 1)
                        y1 = x1 ^ (g1 >> (x2 | x3 << 1) & 1)
                        y0 = x0 ^ (g0 >> (x1 | x2 << 1 | x3 << 2) & 1)
                        p.append(y0 | y1 << 1 | y2 << 2 | y3 << 3)
                    perms.append(tuple(p))
    return perms


def coord_tts(p):
    return [tt(lambda x, i=i: p[x] >> i & 1) for i in range(4)]


def is_affine_perm(p):
    c = p[0]
    return all(p[x ^ y] ^ c == p[x] ^ p[y] for x in range(N) for y in range(N))


def polar_image(f):
    """characters B(a,.) for quadratic f, as 4-bit masks."""
    S = set()
    f0 = val(f, 0)
    for a in range(N):
        g = deriv(f, a) ^ (ONE if (val(f, a) ^ f0) else 0)
        # g should be linear
        c = sum(val(g, 1 << i) << i for i in range(4))
        assert g == lin(c), "polar not linear"
        S.add(c)
    return frozenset(S)


def linear_part(g):
    """if g affine return its linear mask, else None"""
    c0 = val(g, 0)
    h = g ^ (ONE if c0 else 0)
    c = sum(val(h, 1 << i) << i for i in range(4))
    return c if h == lin(c) else None


def walsh0(f):
    return sum(1 - 2 * val(f, x) for x in range(N))


def mobius_int(G):
    """G: int array (n,16). returns multilinear integer coefficients."""
    G = G.astype(np.int64).copy()
    for i in range(4):
        b = 1 << i
        for x in range(N):
            if x & b:
                G[:, x] -= G[:, x ^ b]
    return G


POP = np.array([bin(m).count("1") for m in range(N)])


def cgk_level3_ok_mod4(coef):
    """coef: (n,16) multilinear coefficients of exponent G (zeta_8^G).
    Necessary mod-4 conditions for level <= 3: deg2 even, deg>=3 == 0 mod 4."""
    c = np.mod(coef, 4)
    ok = np.ones(c.shape[0], dtype=bool)
    for m in range(N):
        if POP[m] == 2:
            ok &= c[:, m] % 2 == 0
        elif POP[m] >= 3:
            ok &= c[:, m] == 0
    return ok


def moving_plane_search(perms):
    """Section 4.2 brute force over triangular involutions and quadratic signs."""
    # quadratic functions: span of 1, x_i, x_i x_j
    mons = [ONE] + COORD + [COORD[i] & COORD[j] for i in range(4) for j in range(i + 1, 4)]
    quads = set()
    for bits in range(1 << len(mons)):
        f = 0
        for k, m in enumerate(mons):
            if bits >> k & 1:
                f ^= m
        quads.add(f)
    rank2_traceless = []
    for f in quads:
        if walsh0(f) != 0:
            continue
        S = polar_image(f)
        if len(S) == 4:
            rank2_traceless.append((f, S, tuple(deriv(f, 1 << i) for i in range(4))))
    stats = Counter()
    gbits = ((np.arange(1 << N)[:, None] >> np.arange(N)[None, :]) & 1).astype(np.int8)
    survivors = []
    for p in perms:
        if any(p[p[x]] != x for x in range(N)):
            continue
        stats["involutions"] += 1
        V = span_set([ONE] + coord_tts(p))
        pinv = p
        taus_affine = []
        for a in range(1, N):
            tau = tuple(p[p[y] ^ a] for y in range(N))
            if is_affine_perm(tau):
                taus_affine.append(a)
        for f, S, ders in rank2_traceless:
            # Galois/derivative condition: D_a f(pi^{-1} y) affine in y  <=>  D_a f in span(1, pi coords)
            if any(d not in V for d in ders):
                continue
            # involution parity: f + f o pi constant
            fpi = tt(lambda x: val(f, p[x]))
            if (f ^ fpi) not in (0, ONE):
                continue
            stats["eligible (pi,f)"] += 1
            Sp = set()
            bad = False
            for s in S:
                lp = linear_part(tt(lambda x: bin(p[x] & s).count("1") & 1))
                if lp is None:
                    bad = True
                    break
                Sp.add(lp)
            if bad:
                stats["S o pi not affine (should not happen)"] += 1
                continue
            if frozenset(Sp) == S:
                stats["plane preserved"] += 1
                continue
            stats["plane moved (mod-2 data)"] += 1
            fb = np.array([val(f, x) for x in range(N)], dtype=np.int8)
            F = (fb[None, :] + 2 * gbits) % 4
            s = (F + F[:, list(p)]) % 4
            keep = np.all(s == s[:, :1], axis=1)
            F = F[keep]
            stats["moved: involutive mod-4 lifts"] += F.shape[0]
            ok = np.ones(F.shape[0], dtype=bool)
            for a in taus_affine:
                py = np.array(p)
                G = (F[:, py ^ a].astype(np.int16) - F[:, py]) % 4
                ok &= cgk_level3_ok_mod4(mobius_int(G))
            n_ok = int(ok.sum())
            stats["moved: lifts passing CGK at every affine shadow"] += n_ok
            if n_ok:
                survivors.append((p, f, n_ok))
    return stats, survivors


def normal_form_2():
    """Direct check of eq (2): coords x,y,z,t = bits 0..3, f = t + xy."""
    res = {}
    gbits = ((np.arange(1 << N)[:, None] >> np.arange(N)[None, :]) & 1).astype(np.int8)
    f = tt(lambda v: (v >> 3 & 1) ^ ((v & 1) & (v >> 1 & 1)))
    fb = np.array([val(f, x) for x in range(N)], dtype=np.int8)
    for a in range(2):
        for c in range(2):
            def pi(v):
                x, y, z, t = v & 1, v >> 1 & 1, v >> 2 & 1, v >> 3 & 1
                return (x ^ a) | (y ^ z) << 1 | z << 2 | (t ^ (x & z) ^ (a & y) ^ (a & z) ^ c) << 3
            p = [pi(v) for v in range(N)]
            assert all(p[p[v]] == v for v in range(N))
            F = (fb[None, :] + 2 * gbits) % 4
            s = (F + F[:, p]) % 4
            F = F[np.all(s == s[:, :1], axis=1)]
            py = np.array(p)
            G = (F[:, py ^ 1].astype(np.int16) - F[:, py]) % 4
            coef = np.mod(mobius_int(G), 4)
            xyz = coef[:, 0b0111]
            res[(a, c)] = (F.shape[0], Counter(int(v) for v in xyz))
    return res


def galois_E_checks():
    """Sections 6 (q quartic / cubic): span E of e_a and 1."""
    mons = []
    for m in range(1, N):
        if bin(m).count("1") >= 2:
            mons.append(m)
    mon_tt = {m: tt(lambda x, m=m: int(x & m == m)) for m in range(N)}
    out = Counter()
    bad = []
    for bits in range(1 << len(mons)):
        q = 0
        for k, m in enumerate(mons):
            if bits >> k & 1:
                q ^= mon_tt[m]
        d = degree(q)
        if d < 3:
            continue
        for p in range(N):
            pl = lin(p)
            es = []
            for a in range(N):
                pa = bin(p & a).count("1") & 1
                es.append(deriv(q, a) ^ (pl if pa else 0))
            E = span_set(es + [ONE])
            # translation invariance
            if any(shift(e, b) not in E for e in es for b in (1, 2, 4, 8)):
                bad.append(("not translation invariant", bits, p))
            if d == 4:
                deg3 = span_set([mon_tt[m] for m in range(N) if bin(m).count("1") <= 3])
                ok = E == deg3
                two_pt = tt(lambda x: int(x in (0, 1)))
                out[("quartic", "E == deg<=3", ok, "2-pt indicator in E", two_pt in E)] += 1
                continue
            # cubic: find coordinates with cubic part x1x2x3: kernel direction u0 of cubic part
            # Instead of normalizing, test intrinsic claims directly.
            # cubic part's kernel: directions u with D_u q of degree <= 1 modulo ... use: u0 with deg(D_u0 q) <= 1
            u0s = [u for u in range(1, N) if degree(deriv(q, u)) <= 1]
            assert len(u0s) == 1, (bits, u0s)
            u0 = u0s[0]
            # X-character space = characters c with c.u0 = 0
            Xchars = [c for c in range(N) if bin(c & u0).count("1") % 2 == 0]
            # claim: E contains every X character (linear functions of x)
            allx = all(lin(c) in E for c in Xchars)
            # choose t-direction: any character tchar with tchar.u0 = 1; t coefficient of e_v:
            # e_v restricted ... Intrinsic statement: 'good' x-directions are u in F_2^4 / <u0> classes
            # such that some lift v of u has e_v independent of the t-direction, i.e. D_{u0} e_v == const.
            good = set()
            for v in range(N):
                if deriv(es[v], u0) == 0:  # t-coefficient of e_v vanishes
                    good.add(frozenset((v, v ^ u0)))
            good_dirs = [g for g in good if 0 not in g]
            # dimension of good set as subspace of F_2^4/<u0>
            ndir = len(good_dirs)
            sub_ok = ndir + 1 in (4, 8)
            # for each good class u, all four indicators of cosets of span(u,u0) in F_2^4 must be in E
            ind_ok = True
            for g in good_dirs:
                u = min(g)
                Wsp = {0, u, u0, u ^ u0}
                seen = set()
                for x in range(N):
                    if x in seen:
                        continue
                    coset = {x ^ w for w in Wsp}
                    seen |= coset
                    if tt(lambda y: int(y in coset)) not in E:
                        ind_ok = False
            out[("cubic", "X chars in E", allx, "good dirs", ndir, "indicators in E", ind_ok, "subspace", sub_ok)] += 1
    return out, bad


def omega8(v, w):
    return (bin((v & 15) & (w >> 4)).count("1") + bin((w & 15) & (v >> 4)).count("1")) & 1


def plane_family_check():
    vecs = range(1, 256)
    planes = set()
    for r in vecs:
        for s in vecs:
            if s != r and omega8(r, s) == 0:
                planes.add(frozenset((r, s, r ^ s)))
    planes = sorted(planes, key=sorted)

    def Nmap(P):
        r, s = sorted(P)[:2]
        return tuple((s if omega8(w, r) else 0) ^ (r if omega8(w, s) else 0) for w in range(256))

    Nmaps = {P: Nmap(P) for P in planes}
    inv = {}
    for P, m in Nmaps.items():
        inv[m] = P
    S1 = frozenset((1 << 4, 1 << 5, (1 << 4) ^ (1 << 5)))
    N1 = Nmaps[S1]
    out = Counter()
    for S2 in planes:
        if S2 == S1:
            continue
        N2 = Nmaps[S2]
        N12 = tuple(N1[N2[w]] for w in range(256))
        N21 = tuple(N2[N1[w]] for w in range(256))
        if N12 != N21:
            out["noncommuting"] += 1
            continue
        M = tuple(N1[w] ^ N2[w] ^ N12[w] for w in range(256))
        if M not in inv:
            out["commuting, product not of plane form"] += 1
            continue
        inter = len(S1 & S2)
        orth = all(omega8(a, b) == 0 for a in S1 for b in S2)
        out[("compatible", "meet in line", inter == 1, "orthogonal", orth)] += 1
    return len(planes), out


def main():
    print("== Case 1 audit (independent) ==")
    r = check_derivative_ranks()
    print("(deg, rank of derivative span mod affine):", sorted(r.items()))
    perms = triangular_perms()
    print("triangular perms:", len(perms))
    worst = max(rank(AFFINE_BASIS + coord_tts(p)) - 5 for p in perms)
    print("max dim of coordinate span mod affine over triangular perms:", worst)
    print("eq (2) normal form, (a,c) -> (#mod-4 involutive lifts, xyz coeff mod 4 counts):")
    for k, v in normal_form_2().items():
        print("  ", k, v)
    stats, surv = moving_plane_search(perms)
    print("Section 4.2 full brute force:", dict(stats))
    print("survivors (moved plane yet CGK-consistent):", len(surv), surv[:3])
    out, bad = galois_E_checks()
    for k, v in sorted(out.items(), key=str):
        print("  E-check", k, v)
    print("translation invariance failures:", len(bad))
    npl, fam = plane_family_check()
    print("isotropic planes in F_2^8:", npl)
    print("plane pair test vs fixed plane:", dict(fam))


if __name__ == "__main__":
    main()
