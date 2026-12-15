"""Independent exact checks of the finite claims in case2_astra/CASE2_REPORT.md.

Written from scratch for the adversarial audit; imports nothing from the sprint.
Coordinates for Section 5: (x, y, z, t) = bits 0..3 of an input index, z = control.
3-qubit Pauli labels: 6-bit ints x | z << 3. 4-qubit labels: 8-bit ints x | z << 4.
"""
import itertools
import json
import sys
from collections import Counter
from pathlib import Path

import numpy as np

N = 16
ONE = (1 << N) - 1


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


def shift(f, a):
    return tt(lambda x: val(f, x ^ a))


def lin(c):
    return tt(lambda x: bin(x & c).count("1") & 1)


X, Y, Z, T = 1, 2, 4, 8


# ---------------------------------------------------------------- Section 5.1/5.2
def cubic_flip_law():
    mon = lambda m: tt(lambda v: int(v & m == m))
    quad_mons = [a | b for a, b in itertools.combinations([X, Y, Z, T], 2)]
    out = Counter()
    Ls = Counter()
    for qb in range(64):
        Q2 = 0
        for k, m in enumerate(quad_mons):
            if qb >> k & 1:
                Q2 ^= mon(m)
        q = mon(X | Y | Z) ^ Q2
        for p in range(N):
            pl = lin(p)

            def e(v):
                pv = bin(p & v).count("1") & 1
                return q ^ shift(q, v) ^ (pl if pv else 0)

            # t enters e_v only linearly, with coefficient lambda(v)
            lam = {}
            for v in range(N):
                a = anf(e(v))
                assert not any(a[m] for m in range(N) if m & T and m != T), "t in higher term"
                lam[v] = a[T]
            # lambda must be linear
            assert all(lam[u ^ v] == lam[u] ^ lam[v] for u in range(N) for v in range(N))
            exceptional = all(lam[v] == (v >> 2 & 1) for v in range(N))
            # good x-directions u (x,y,z part) : some s with lam(u + s*T) == 0
            good = [u for u in range(1, 8) if lam[u] == 0 or lam[u | T] == 0]
            good_ctrl = [u for u in good if u & Z]  # annihilator plane misses control
            if not exceptional:
                out[("non-exceptional", ">=2 good dirs with control bit 1", len(good_ctrl) >= 2)] += 1
                continue
            out[("exceptional", "good dirs", tuple(sorted(good)))] += 1
            ref = e(Z)
            Lfound = None
            ok = True
            for ux, uy, s in itertools.product(range(2), repeat=3):
                v = ux * X | uy * Y | Z | s * T
                diff = e(v) ^ ref
                chars = []
                for blk in range(2):
                    g = tt(lambda w, blk=blk: val(diff, (w & 3) | blk << 2 | (w >> 2 & 1) << 3))  # vars x,y,t
                    # g as function of (x,y,t) on 8 points embedded in 16 -> keep only w<8
                    g &= 0xFF
                    c0 = val(g, 0)
                    h = g ^ (0xFF if c0 else 0)
                    c = sum(val(h, 1 << i) << i for i in range(3))
                    lin3 = sum((bin(w & c).count("1") & 1) << w for w in range(8))
                    if h != lin3 or c & 4:
                        ok = False
                    chars.append(c & 3)
                a, b = chars
                w = (uy) | (ux << 1)  # w = (u_y, u_x) as (coef of x, coef of y)
                if a ^ b != w:
                    ok = False
                out[("exceptional flip", "a+b==w and affine without t", ok)] += 0
                # recover L: a = L w (block 0 change)
                if Lfound is None:
                    Lfound = {}
                Lfound.setdefault(w, set()).add(a)
            # linearity in w and independence of s
            single = all(len(sv) == 1 for sv in Lfound.values())
            if single:
                img = {w: next(iter(sv)) for w, sv in Lfound.items()}
                linear = all(img[u ^ v] == img[u] ^ img[v] for u in range(4) for v in range(4))
            else:
                linear = False
            out[("exceptional", "(2) holds: a=Lw,b=(L+I)w, s-independent", ok and single and linear)] += 1
            if ok and single and linear:
                Ls[(img[1], img[2])] += 1
    return out, Ls


# ---------------------------------------------------------------- Section 5.3
def om(v, w, n):
    m = (1 << n) - 1
    return (bin((v & m) & (w >> n)).count("1") + bin((w & m) & (v >> n)).count("1")) & 1


def lagrangians(n):
    vs = range(1, 1 << (2 * n))
    out = set()

    def grow(basis, span):
        if len(basis) == n:
            out.add(frozenset(span))
            return
        for v in vs:
            if v in span:
                continue
            if all(om(v, b, n) == 0 for b in basis):
                if basis and v < basis[-1]:
                    continue
                grow(basis + [v], span | {s ^ v for s in span})

    grow([], {0})
    return out


def ordered_bases(Lset, n):
    nz = [v for v in Lset if v]
    res = []
    for b1 in nz:
        for b2 in nz:
            if b2 in (b1,):
                continue
            for b3 in nz:
                if b3 in (b1, b2, b1 ^ b2):
                    continue
                res.append((b1, b2, b3))
    return res


def consistent_partial_map(pairs, n):
    """pairs: list of (src, tgt) labels. True iff extends to an omega-preserving linear map on span."""
    k = len(pairs)
    for sub in range(1, 1 << k):
        s = t = 0
        for i in range(k):
            if sub >> i & 1:
                s ^= pairs[i][0]
                t ^= pairs[i][1]
        if s == 0 and t != 0:
            return False
    for i in range(k):
        for j in range(i + 1, k):
            if om(pairs[i][0], pairs[j][0], n) != om(pairs[i][1], pairs[j][1], n):
                return False
    return True


def frame_bruteforce():
    n = 3
    Ls3 = lagrangians(n)
    assert len(Ls3) == 135, len(Ls3)
    pf = (1 << 3, 1 << 4, 1 << 5)  # p frame: Z0, Z1, Z2
    pL = frozenset(
        a * pf[0] ^ b * pf[1] ^ c * pf[2] for a in range(2) for b in range(2) for c in range(2)
    )
    out = Counter()
    for Lmat in range(16):
        L = ((Lmat & 1, Lmat >> 1 & 1), (Lmat >> 2 & 1, Lmat >> 3 & 1))

        def mul(M, w):
            return (M[0][0] & w[0]) ^ (M[0][1] & w[1]), (M[1][0] & w[0]) ^ (M[1][1] & w[1])

        for Lag in Ls3:
            for qf in ordered_bases(Lag, n):
                good = True
                for w in itertools.product(range(2), repeat=2):
                    a = mul(L, w)
                    b = (a[0] ^ w[0], a[1] ^ w[1])
                    alpha = pf[2] ^ (pf[0] if a[0] else 0) ^ (pf[1] if a[1] else 0)
                    beta = qf[2] ^ (qf[0] if b[0] else 0) ^ (qf[1] if b[1] else 0)
                    if om(alpha, beta, n):
                        good = False
                        break
                    pairs = [(pf[0], qf[0]), (pf[1], qf[1]), (alpha, beta), (beta, alpha)]
                    if not consistent_partial_map(pairs, n):
                        good = False
                        break
                if good:
                    out[("survivor", "q Lagrangian == p Lagrangian", Lag == pL)] += 1
                else:
                    out["refuted"] += 1
    return out


def LD_equations():
    """Re-derive their 8192 (L, D) count with the report's equations (3)."""
    out = Counter()
    for Lm, Dm in itertools.product(range(16), range(512)):
        L = [[Lm & 1, Lm >> 1 & 1], [Lm >> 2 & 1, Lm >> 3 & 1]]
        bits = [Dm >> i & 1 for i in range(9)]
        D = [bits[0:3], bits[3:6], bits[6:9]]
        ok = D[2][2] == 0
        for w in itertools.product(range(2), repeat=2):
            a = [(L[0][0] & w[0]) ^ (L[0][1] & w[1]), (L[1][0] & w[0]) ^ (L[1][1] & w[1])]
            b = [a[0] ^ w[0], a[1] ^ w[1]]
            A = a + [1]
            B = b + [1]
            # commutation of swapped labels
            if sum(A[i] & D[i][j] & B[j] for i in range(3) for j in range(3)) & 1:
                ok = False
            # swap compatibility with horizontal characters c: A^T D c == c^T D B
            for c in ([1, 0, 0], [0, 1, 0]):
                l = sum(A[i] & D[i][j] & c[j] for i in range(3) for j in range(3)) & 1
                r = sum(c[i] & D[i][j] & B[j] for i in range(3) for j in range(3)) & 1
                if l != r:
                    ok = False
        if ok:
            M = np.array(D, dtype=np.int64)
            # rank over F2
            rows = [int("".join(map(str, r)), 2) for r in D]
            basis = []
            for r in rows:
                for bb in basis:
                    r = min(r, r ^ bb)
                if r:
                    basis.append(r)
            out[("compatible", "rank", len(basis))] += 1
    return out


# ---------------------------------------------------------------- witness: exact Z[zeta_32]
K = 16  # zeta_32^16 = -1


def rmul(A, B):
    """A, B: object arrays (r, c, 16) over Z[zeta_32]."""
    r = np.zeros((A.shape[0], B.shape[1], K), dtype=object)
    for s in range(K):
        As = A[:, :, s]
        if not As.any():
            continue
        for t in range(K):
            Bt = B[:, :, t]
            if not Bt.any():
                continue
            prod = As.dot(Bt)
            u = s + t
            if u < K:
                r[:, :, u] += prod
            else:
                r[:, :, u - K] -= prod
    return r


def conjT(A):
    r = np.zeros((A.shape[1], A.shape[0], K), dtype=object)
    At = A.transpose(1, 0, 2)
    r[:, :, 0] = At[:, :, 0]
    for k in range(1, K):
        r[:, :, K - k] -= At[:, :, k]
    return r


def zpow(e):
    e %= 32
    v = [0] * K
    if e < K:
        v[e] = 1
    else:
        v[e - K] = -1
    return v


def mat_from(fn, d):
    M = np.zeros((d, d, K), dtype=object)
    for i in range(d):
        for j in range(d):
            v = fn(i, j)
            if v is not None:
                M[i, j, :] = v
    return M


def gcd_reduce(M):
    from math import gcd

    g = 0
    for x in M.flat:
        if x:
            g = gcd(g, abs(int(x)))
    if g > 1:
        M = M // g
    return M


def gate3(name, conv):
    """3-qubit Clifford gates (unnormalized H). basis index b, qubit j = bit j."""
    d = 8
    kind = name.rstrip("0123456789")
    idx = [int(c) for c in name[len(kind):]]
    if kind == "H":
        j = idx[0]
        return mat_from(lambda i, k: ([1] + [0] * 15 if (i >> j & 1) == 0 or (k >> j & 1) == 0 else [-1] + [0] * 15)
                        if (i ^ k) & ~(1 << j) == 0 else None, d)
    if kind == "S":
        j = idx[0]
        return mat_from(lambda i, k: (zpow(8) if i >> j & 1 else zpow(0)) if i == k else None, d)
    if kind == "CZ":
        a, b = idx
        return mat_from(lambda i, k: (zpow(16) if (i >> a & 1) and (i >> b & 1) else zpow(0)) if i == k else None, d)
    if kind == "CX":
        c, t = idx if conv == "ct" else idx[::-1]
        f = lambda k: k ^ ((k >> c & 1) << t)
        return mat_from(lambda i, k: zpow(0) if i == f(k) else None, d)
    raise ValueError(name)


def pauli(n, v):
    """P_v = i^{x.z} X^x Z^z, as monomial: list of (row, col, phase exponent of zeta_32)."""
    m = (1 << n) - 1
    x, z = v & m, v >> n
    ph = 8 * bin(x & z).count("1")
    return [((c ^ x), c, ph + 16 * (bin(z & c).count("1") & 1)) for c in range(1 << n)]


def apply_pauli_right(G, n, v):
    """G @ P_v."""
    R = np.zeros_like(G)
    for (r, c, e) in pauli(n, v):
        # (G P)[:, c] = G[:, r] * phase
        col = G[:, r, :]
        e %= 32
        sgn = 1
        if e >= K:
            e -= K
            sgn = -1
        sh = np.zeros_like(col)
        for s in range(K):
            u = s + e
            if u < K:
                sh[:, u] += sgn * col[:, s]
            else:
                sh[:, u - K] -= sgn * col[:, s]
        R[:, c, :] = sh
    return R


def symplectic_image(C, n):
    """gamma(e_i) for the 2n basis labels: C P C^dag must have exactly one Pauli in its support."""
    Cd = conjT(C)
    imgs = []
    for i in range(2 * n):
        M = rmul(apply_pauli_right(C, n, 1 << i), Cd)
        sup = pauli_support(M, n)
        imgs.append(sup[0] if len(sup) == 1 else None)
    return imgs


def pauli_support(G, n):
    d = 1 << n
    sup = []
    for w in range(1 << (2 * n)):
        tot = np.zeros(K, dtype=object)
        for (r, c, e) in pauli(n, w):
            # tr(P_w G) = sum_c (P_w)[r,c] G[c,r]
            ent = G[c, r, :]
            e %= 32
            sgn = 1
            if e >= K:
                e -= K
                sgn = -1
            for s in range(K):
                u = s + e
                if u < K:
                    tot[u] += sgn * ent[s]
                else:
                    tot[u - K] -= sgn * ent[s]
        if any(tot):
            sup.append(w)
    return sup


def witness_check(path):
    data = json.load(open(path))
    fA, fB = data["fA"], data["fB"]
    results = []
    for test in data["tests"]:
        beta = test["word"] and test["beta"]
        matches = []
        for conv in ("ct", "tc"):
            for order in ("left-to-right product", "right-to-left product"):
                word = test["word"] if order == "left-to-right product" else test["word"][::-1]
                C = mat_from(lambda i, k: zpow(0) if i == k else None, 8)
                for g in word:
                    C = rmul(C, gate3(g, conv))
                C = gcd_reduce(C)
                img = symplectic_image(C, 3)
                if img == list(test["beta"]):
                    matches.append((conv, order, C))
        if not matches:
            results.append((test["beta"], "NO CONVENTION MATCHES BETA", None))
            continue
        sizes = []
        for conv, order, C in matches:
            Bm = rmul(C, mat_from(lambda i, k: zpow(fB[i]) if i == k else None, 8))
            Am = mat_from(lambda i, k: zpow(fA[i]) if i == k else None, 8)
            # U = diag(A, B), control = qubit 3 (high)
            U = np.zeros((16, 16, K), dtype=object)
            # scale A to match B's scaling: C has unnormalized H's; multiply A by the same real scale
            # projectively irrelevant only if both blocks get the same scalar: compute scale^2 = (C C^dag)[0,0]
            CCd = rmul(C, conjT(C))
            sc2 = CCd[0, 0, :]
            assert all(x == 0 for x in sc2[1:]), "C C^dag not real scalar"
            s2 = int(sc2[0])
            r = int(round(s2 ** 0.5))
            if r * r == s2:
                U[:8, :8, :] = Am * r
                U[8:, 8:, :] = Bm
            else:
                # scale is sqrt(2)*r': multiply A by sqrt2 * r' with sqrt2 = z^4 - z^12
                r2 = int(round((s2 // 2) ** 0.5))
                assert 2 * r2 * r2 == s2
                sq2 = np.zeros(K, dtype=object)
                sq2[4], sq2[12] = 1, -1
                Asc = rmul(Am, mat_from(lambda i, k: list(sq2 * r2) if i == k else None, 8))
                U[:8, :8, :] = Asc
                U[8:, 8:, :] = Bm
            G = U
            for v in (8, 152, 79, 109):
                G = gcd_reduce(rmul(apply_pauli_right(G, 4, v), conjT(G)))
            sup = pauli_support(G, 4)
            sizes.append((conv, order, len(sup), sup))
        results.append((test["beta"], "ok", sizes))
    return results


def main():
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("all", "cubic"):
        out, Ls = cubic_flip_law()
        print("== cubic flip law (Section 5.1/5.2) ==")
        for k, v in sorted(out.items(), key=str):
            if v:
                print("  ", k, v)
        print("   L matrices realized (images of e1,e2):", dict(Ls))
    if which in ("all", "frames"):
        print("== Section 5.3 frame brute force (all q-frames x all L) ==")
        print("  ", dict(frame_bruteforce()))
        print("== report's (L,D) equation set, 8192 pairs ==")
        print("  ", dict(LD_equations()))
    if which in ("all", "witness"):
        print("== four-correction witness (labels 8,152,79,109) ==")
        fixture = sys.argv[2] if len(sys.argv) > 2 else Path(__file__).with_name("f13_verify_survivor_cs.json")
        res = witness_check(fixture)
        for beta, status, sizes in res:
            if sizes is None:
                print("  ", beta, status)
            else:
                for conv, order, n, sup in sizes:
                    print("  ", beta, conv, order, "support size", n, "support", sup)


if __name__ == "__main__":
    main()
