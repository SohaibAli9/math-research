#!/usr/bin/env python3
"""Independent referee verifier for the Kourovka 20.51 packet (Opus audit).

Written from the Markdown proofs, not from the packet's own programs, except
where a section says it reuses a packet generator to obtain parameters
(those parameters are then re-checked by code written here).

Usage (from the package root or anywhere):
    python3 -I verification/opus_audit_20_51.py [section ...] [--fast]

Sections: groups field skew large bands sweep primes rectangles witnesses
random fielddense all (default), plus sweepfull (all 148,583 SWEEP cells,
about 5 minutes) and primesbig (own least-complement search for all primes up
to 1e9); "full" runs the default list with primesbig and sweepfull.
Single thread, standard library only.  Small C programs (and the packet's
prime_targets.cpp and rectangles.cpp) are compiled into a private temporary
directory under $TMPDIR, removed at exit unless OPUS_AUDIT_KEEP_BUILD is set.
Nothing is written inside the packet (bytecode caching is switched off).
"""
from fractions import Fraction as Fr
from functools import cache
from itertools import product
from math import gcd, isqrt
import json
import os
import random
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True   # importing packet modules must not write __pycache__

HERE = os.path.dirname(os.path.abspath(__file__))
FAST = "--fast" in sys.argv
RESULTS = []


def ok(cond, msg):
    if not cond:
        raise AssertionError("FAIL: " + msg)


def report(msg):
    line = "PASS " + msg
    RESULTS.append(line)
    print(line, flush=True)


# ---------------------------------------------------------------- arithmetic

def is_prime(n):
    """Deterministic Miller-Rabin for n < 3.3e24 (bases = first 13 primes)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if n % p == 0:
            return n == p
    ok(n < 3317044064679887385961981, "Miller-Rabin bound")
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def trial_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    r = isqrt(n)
    f = 3
    while f <= r:
        if n % f == 0:
            return False
        f += 2
    return True


def alpha(a):
    return 2 if a % 3 == 0 else -1


def rank3(rows):
    """Rank over F_3 of a list of integer rows (Python, small matrices)."""
    m = [[x % 3 for x in r] for r in rows]
    if not m:
        return 0
    rk, ncol = 0, len(m[0])
    for c in range(ncol):
        p = next((i for i in range(rk, len(m)) if m[i][c]), None)
        if p is None:
            continue
        m[rk], m[p] = m[p], m[rk]
        inv = m[rk][c]  # 1 or 2, self-inverse mod 3
        m[rk] = [(x * inv) % 3 for x in m[rk]]
        for i in range(len(m)):
            if i != rk and m[i][c]:
                f = m[i][c]
                m[i] = [(a - f * b) % 3 for a, b in zip(m[i], m[rk])]
        rk += 1
    return rk


# ------------------------------------------------- C enumerator (own code)

C_SOURCE = r"""
// Opus audit: enumerate all assignments of v ternary variables, form the
// linear matrix sum_i x_i M_i over F_3 and record its nullity (plus zero
// counts of optional diagonal linear forms), split by whether variable su
// vanishes.  Rows are stored as (one-mask, two-mask) pairs.
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef struct { uint64_t p, m; } R;
static inline R add(R a, R b) {
  uint64_t az = ~(a.p | a.m), bz = ~(b.p | b.m);
  R r; r.p = (a.p & bz) | (az & b.p) | (a.m & b.m);
  r.m = (a.m & bz) | (az & b.m) | (a.p & b.p); return r;
}
static inline R neg(R a) { R r = {a.m, a.p}; return r; }
static int rank_of(const R *rows, int n) {
  R basis[64]; int piv[64]; int r = 0;
  for (int i = 0; i < n; i++) {
    R x = rows[i];
    for (int k = 0; k < r; k++) {
      uint64_t b = 1ULL << piv[k];
      if (x.p & b) x = add(x, neg(basis[k]));
      else if (x.m & b) x = add(x, basis[k]);
    }
    uint64_t nz = x.p | x.m;
    if (nz) {
      int q = __builtin_ctzll(nz);
      if (x.m & (1ULL << q)) x = neg(x);
      basis[r] = x; piv[r] = q; r++;
    }
  }
  return r;
}
int main(void) {
  int n, v, k, su;
  if (scanf("%d %d %d %d", &n, &v, &k, &su) != 4) return 2;
  if (n < 1 || n > 64 || v < 1 || v > 22 || k < 0 || k > 64 || su < 0 || su >= v) return 3;
  R *coef = calloc((size_t)v * n, sizeof(R));
  for (int i = 0; i < v; i++)
    for (int r = 0; r < n; r++)
      for (int c = 0; c < n; c++) {
        int x; if (scanf("%d", &x) != 1 || x < 0 || x > 2) return 4;
        if (x == 1) coef[i * n + r].p |= 1ULL << c;
        if (x == 2) coef[i * n + r].m |= 1ULL << c;
      }
  int mult[64]; int form[64][22]; int extra = 0;
  for (int j = 0; j < k; j++) {
    if (scanf("%d", &mult[j]) != 1 || mult[j] < 0) return 5;
    extra += mult[j];
    for (int i = 0; i < v; i++) { if (scanf("%d", &form[j][i]) != 1) return 6; form[j][i] = ((form[j][i] % 3) + 3) % 3; }
  }
  int width = n + extra + 1;
  uint64_t *hist = calloc((size_t)2 * width, sizeof(uint64_t));
  R cur[64]; memset(cur, 0, sizeof cur);
  int digit[22]; memset(digit, 0, sizeof digit);
  int fval[64]; memset(fval, 0, sizeof fval);
  for (;;) {
    int nul = n - rank_of(cur, n);
    for (int j = 0; j < k; j++) if (fval[j] == 0) nul += mult[j];
    hist[(digit[su] != 0) * width + nul]++;
    int p = 0;
    while (p < v) {
      for (int r = 0; r < n; r++) cur[r] = add(cur[r], coef[p * n + r]);
      for (int j = 0; j < k; j++) fval[j] = (fval[j] + form[j][p]) % 3;
      if (digit[p] < 2) { digit[p]++; break; }
      digit[p] = 0; p++;
    }
    if (p == v) break;
  }
  for (int s = 0; s < 2; s++) {
    for (int i = 0; i < width; i++) printf("%llu ", (unsigned long long)hist[s * width + i]);
    printf("\n");
  }
  return 0;
}
"""

_BUILD = None


def build_dir():
    global _BUILD
    if _BUILD is None:
        base = os.environ.get("TMPDIR") or None
        _BUILD = tempfile.mkdtemp(prefix="opus_audit_", dir=base)
        if not os.environ.get("OPUS_AUDIT_KEEP_BUILD"):
            import atexit
            import shutil
            atexit.register(shutil.rmtree, _BUILD, True)
    return _BUILD


def rectangles_binary():
    """The packet's rectangles.cpp, compiled privately (used only for --find)."""
    exe = os.path.join(build_dir(), "rectangles")
    if not os.path.exists(exe):
        subprocess.run(["g++", "-std=c++20", "-O2", "-march=native", "-o", exe,
                        os.path.join(HERE, "rectangles.cpp")], check=True)
    return exe


@cache
def compile_c(name, source, extra=()):
    path = os.path.join(build_dir(), name + ".c")
    with open(path, "w") as fh:
        fh.write(source)
    exe = os.path.join(build_dir(), name)
    subprocess.run(["gcc", "-O2", "-march=native", "-o", exe, path, *extra], check=True)
    return exe


def enumerate_nullities(mats, su=0, forms=()):
    """mats: list over variables of n x n integer matrices.  Returns two
    nullity histograms (variable su zero / nonzero)."""
    n = len(mats[0])
    exe = compile_c("enum3", C_SOURCE)
    data = [n, len(mats), len(forms), su]
    for m in mats:
        ok(len(m) == n and all(len(r) == n for r in m), "square coefficient matrix")
        data.extend(x % 3 for r in m for x in r)
    for cnt, vec in forms:
        data.append(cnt)
        data.extend(vec)
    out = subprocess.run([exe], input=" ".join(map(str, data)), capture_output=True,
                         text=True, check=True).stdout
    rows = [list(map(int, line.split())) for line in out.splitlines()]
    ok(len(rows) == 2 and sum(map(sum, rows)) == 3 ** len(mats), "enumerator total")
    return rows


def coefficient_matrices(builder, nvars):
    """Coefficient matrix of each variable of a linear matrix-valued map."""
    return [builder([int(i == k) for i in range(nvars)]) for k in range(nvars)]


def alt_sums(hist):
    """Sum of 3^nullity (alternating case: nullity even) by sector."""
    for row in hist:
        ok(all(x == 0 for x in row[1::2]), "alternating nullity is even")
    zero, nonzero = (sum(c * 3 ** i for i, c in enumerate(row)) for row in hist)
    return zero + nonzero, zero  # (A', B')


def sq_sums(hist):
    """Sum of 9^nullity (square bilinear case) by sector."""
    zero, nonzero = (sum(c * 9 ** i for i, c in enumerate(row)) for row in hist)
    return zero + nonzero, zero


# ------------------------------------------------------ literal group checks

def count_classes(elements, mul, gens, ginv):
    """Conjugacy classes by orbits of conjugation under a generating set.
    Also checks that gens generate all of `elements`."""
    elements = list(elements)
    universe = set(elements)
    ok(len(universe) == len(elements), "distinct elements")
    identity = elements[0]
    seen = {identity}
    frontier = [identity]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                if y not in seen:
                    seen.add(y)
                    nxt.append(y)
        frontier = nxt
    ok(seen == universe, "generators generate the group")
    visited = set()
    classes = 0
    for x in elements:
        if x in visited:
            continue
        classes += 1
        visited.add(x)
        stack = [x]
        while stack:
            z = stack.pop()
            for g, gi in zip(gens, ginv):
                w = mul(mul(g, z), gi)
                if w not in visited:
                    visited.add(w)
                    stack.append(w)
    return classes


def is_abelian(mul, gens):
    return all(mul(a, b) == mul(b, a) for a in gens for b in gens)


def vec_add(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def bilinear(a, mats, b):
    """Vector of a^T M_k b over k."""
    return tuple(sum(a[i] * M[i][j] * b[j] for i in range(len(a)) for j in range(len(b)) if a[i] and b[j]) % 3
                 for M in mats)


def random_alternating(size, rng):
    M = [[0] * size for _ in range(size)]
    for i in range(size):
        for j in range(i + 1, size):
            x = rng.randrange(3)
            M[i][j], M[j][i] = x, (-x) % 3
    return M


def alt_group(mats):
    """Class-two group on F_3^{2m} x F_3^d from alternating matrices mats[k]
    (SKEW.md Section 1): (a,c)(b,h) = (a+b, c+h+F(a,b)/2)."""
    size, d = len(mats[0]), len(mats)
    elems = [(a, c) for a in product(range(3), repeat=size) for c in product(range(3), repeat=d)]
    # put identity first
    zero = ((0,) * size, (0,) * d)
    elems.remove(zero)
    elems.insert(0, zero)

    def mul(x, y):
        f = bilinear(x[0], mats, y[0])
        return (vec_add(x[0], y[0]), tuple((p + q + 2 * r) % 3 for p, q, r in zip(x[1], y[1], f)))

    def inv(x):
        return (tuple((-t) % 3 for t in x[0]), tuple((-t) % 3 for t in x[1]))  # F(a,a)=0
    gens = [(tuple(int(i == k) for i in range(size)), (0,) * d) for k in range(size)]
    gens += [((0,) * size, tuple(int(i == k) for i in range(d))) for k in range(d)]
    return elems, mul, inv, gens


def pencil_sums(mats, square=False):
    """A = sum over xi of 3^{size-rank} (alternating) or 9^{m-rank} (square);
    B = part with xi_0 = 0 (xi_0 is 'u')."""
    d, size = len(mats), len(mats[0])
    A = B = 0
    for xi in product(range(3), repeat=d):
        M = [[sum(x * m[i][j] for x, m in zip(xi, mats)) % 3 for j in range(size)] for i in range(size)]
        w = (9 if square else 3) ** (size - rank3(M))
        A += w
        if xi[0] == 0:
            B += w
    return A, B


def with_u_block(mats):
    """Append the 2x2 block [[0,u],[-u,0]] with u = parameter 0."""
    out = []
    for k, M in enumerate(mats):
        size = len(M)
        N = [row + [0, 0] for row in M] + [[0] * (size + 2) for _ in range(2)]
        if k == 0:
            N[size][size + 1], N[size + 1][size] = 1, 2
        out.append(N)
    return out


def frobenius(q, order):
    """F_q x| C_order with a scalar zeta of exact multiplicative order `order`."""
    ok(is_prime(q) and (q - 1) % order == 0, "frobenius parameters")
    z = next(x for x in range(2, q) if all(pow(pow(x, (q - 1) // order, q), order // p, q) != 1
                                           for p in range(2, order + 1) if order % p == 0 and is_prime(p)))
    zeta = pow(z, (q - 1) // order, q)
    ok(pow(zeta, order, q) == 1 and all(pow(zeta, k, q) != 1 for k in range(1, order)), "zeta order")
    powers = [pow(zeta, k, q) for k in range(order)]
    elems = [(b, k) for k in range(order) for b in range(q)]

    def mul(x, y):
        return ((x[0] + powers[x[1]] * y[0]) % q, (x[1] + y[1]) % order)
    gens = [(1, 0), (0, 1)]
    return elems, mul, gens


def eisenstein_module(U, V):
    """Z[omega]/(U+V sqrt-3) as Z^2/L in basis (1, omega), with omega action."""
    s = U * U + 3 * V * V
    # lattice generated by alpha*1 = (U+V, 2V) and alpha*omega = (-2V, U-V)
    a, b = [U + V, 2 * V], [-2 * V, U - V]
    # Hermite normal form (2x2) by integer row operations: rows a, b
    rows = [a, b]
    # make first column gcd in rows[0], zero in rows[1]
    while rows[1][0] != 0:
        q = rows[0][0] // rows[1][0]
        rows[0] = [x - q * y for x, y in zip(rows[0], rows[1])]
        rows[0], rows[1] = rows[1], rows[0]
    if rows[0][0] < 0:
        rows[0] = [-x for x in rows[0]]
    if rows[1][1] < 0:
        rows[1] = [-x for x in rows[1]]
    p, r, d2 = rows[0][0], rows[0][1], rows[1][1]
    ok(p * d2 == s and p > 0 and d2 > 0, "HNF determinant")

    def reduce(x, y):
        k = x // p
        x, y = x - k * p, y - k * r
        return (x, y % d2)
    elems = sorted({reduce(x, y) for x in range(p) for y in range(d2)})
    ok(len(elems) == s, "module order")

    def add(u, v):
        return reduce(u[0] + v[0], u[1] + v[1])

    def omega(u):  # omega*(x + y w) = x w + y w^2 = -y + (x - y) w
        return reduce(-u[1], u[0] - u[1])
    zero = reduce(0, 0)
    ok(all(omega(e) != e for e in elems if e != zero), "omega fixed-point-free")
    gens = [reduce(1, 0), reduce(0, 1)]
    return elems, add, omega, zero, gens, s


def matched_product(Qdata, proj_index, Ydata, yproj):
    """Fiber product {(q,y): q[0][proj_index] == yproj(y)} of a class-two
    group (from alt_group) with an auxiliary group over C_3."""
    qelems, qmul, qinv, qgens = Qdata
    yelems, ymul, ygens = Ydata
    elems = [(a, b) for a in qelems for b in yelems if a[0][proj_index] == yproj(b)]
    one = (qelems[0], yelems[0])
    elems.remove(one)
    elems.insert(0, one)

    def mul(x, y):
        return (qmul(x[0], y[0]), ymul(x[1], y[1]))
    # inverses by brute force on generators only
    gens = []
    for g in qgens:
        if g[0][proj_index] == 0:
            gens.append((g, yelems[0]))
    for h in ygens:
        if yproj(h) == 0:
            gens.append((qelems[0], h))
    # kernel generators of Y and one lift of the C_3 generator
    lift_q = next(g for g in qgens if g[0][proj_index] == 1)
    lift_y = next(y for y in yelems if yproj(y) == 1)
    gens.append((lift_q, lift_y))
    return elems, mul, gens


def group_inverse(elems, mul, g):
    one = elems[0]
    x = g
    prev = one
    while x != one:
        prev = x
        x = mul(x, g)
    return prev  # g^{order-1}


def check_groups():
    rng = random.Random(2051)
    # 1. scalar Frobenius groups and the nine-class group
    for q, d in ((7, 3), (13, 3), (11, 5), (31, 5), (19, 3), (29, 7), (37, 9)):
        elems, mul, gens = frobenius(q, d)
        ginv = [group_inverse(elems, mul, g) for g in gens]
        k = count_classes(elems, mul, gens, ginv)
        ok(k == d + (q - 1) // d and not is_abelian(mul, gens) and len(elems) % 2 == 1,
           f"F_{q} x| C_{d}")
    report("scalar groups F_q x| C_d: k = d + (q-1)/d for 7 cases incl. C_19 x| C_3 (k=9)")
    # direct product with cyclic 3-groups: (C_19 x| C_3) x C_3^j
    base, bmul, bgens = frobenius(19, 3)
    for m in (3, 9):
        elems = [(x, i) for x in base for i in range(m)]

        def mul(x, y, m=m):
            return (bmul(x[0], y[0]), (x[1] + y[1]) % m)
        gens = [(g, 0) for g in bgens] + [(base[0], 1)]
        ginv = [group_inverse(elems, mul, g) for g in gens]
        ok(count_classes(elems, mul, gens, ginv) == 9 * m, "direct product class count")
    report("(C_19 x| C_3) x C_3 and x C_9 have 27 and 81 classes (powers of three)")

    # 2. alternating pencils: k = sum 3^{2m - rank}
    tested = 0
    for size, d in ((2, 1), (2, 2), (4, 1), (4, 2), (4, 2), (4, 3), (6, 1)):
        mats = [random_alternating(size, rng) for _ in range(d)]
        elems, mul, inv, gens = alt_group(mats)
        k = count_classes(elems, mul, gens, [inv(g) for g in gens])
        A, B = pencil_sums(mats)
        ok(k == A, f"alternating class count {size},{d}: {k} vs {A}")
        # enlarged group Q and its kernel
        if len(elems) * 9 <= 20000:
            Qm = with_u_block(mats)
            Q = alt_group(Qm)
            kQ = count_classes(Q[0], Q[1], Q[3], [Q[2](g) for g in Q[3]])
            ok(kQ == A + 8 * B, "k(Q) = A + 8B")
            K = [e for e in Q[0] if e[0][size] == 0]
            kgens = [g for g in Q[3] if g[0][size] == 0]
            kK = count_classes(K, Q[1], kgens, [Q[2](g) for g in kgens])
            ok(kK == 3 * A, "k(K) = 3A")
        tested += 1
    report(f"{tested} random alternating pencils: literal k = sum 3^(2m-rank); k(Q)=A+8B, k(K)=3A")

    # 3. matched products with Frobenius kernels and with Eisenstein modules
    cases = 0
    for size, d, q, f in ((2, 1, 7, 1), (2, 1, 13, 1), (2, 1, 31, 5), (0, 1, 43, 7), (2, 2, 7, 1), (0, 2, 61, 5)):
        while True:
            mats = [random_alternating(size, rng) for _ in range(d)] if size else [[[0] * 0] * 0 for _ in range(d)]
            if size == 0 or any(any(r) for M in mats for r in M):
                break
        if size == 0:
            mats = [[] for _ in range(d)]
        A, B = pencil_sums(mats) if size else (3 ** d, 3 ** (d - 1))
        Qm = with_u_block(mats) if size else [[[0, 1], [2, 0]]] + [[[0, 0], [0, 0]] for _ in range(d - 1)]
        Q = alt_group(Qm)
        Y = frobenius(q, 3 * f)
        G = matched_product(Q, size, Y, lambda y: y[1] % 3)
        elems, mul, gens = G
        ginv = [group_inverse(elems, mul, g) for g in gens]
        k = count_classes(elems, mul, gens, ginv)
        s = f + (q - 1) // f
        ok(len(elems) == len(Q[0]) * q * f and len(elems) % 2 == 1, "matched order")
        ok(k == s * A + 8 * f * B, f"matched Frobenius k={k} vs {s * A + 8 * f * B}")
        ok(not is_abelian(mul, gens), "nonabelian")
        cases += 1
    for (U, V) in ((2, 1), (1, 2), (5, 0), (7, 0), (1, 4)):
        size, d = 2, 1
        mats = [random_alternating(size, rng) for _ in range(d)]
        A, B = pencil_sums(mats)
        Q = alt_group(with_u_block(mats))
        yel, yadd, om, zero, ygens, s = eisenstein_module(U, V)
        ok(gcd(s, 6) == 1, "norm prime to 6")
        # Y' = Y x| C_3 with generator acting by omega
        opow = [lambda u: u, om, lambda u: om(om(u))]
        Yel = [(y, k) for k in range(3) for y in yel]
        Yel.remove((zero, 0))
        Yel.insert(0, (zero, 0))

        def ymul(x, y, yadd=yadd, opow=opow):
            return (yadd(x[0], opow[x[1]](y[0])), (x[1] + y[1]) % 3)
        Ygens = [(g, 0) for g in ygens] + [(zero, 1)]
        G = matched_product(Q, size, (Yel, ymul, Ygens), lambda y: y[1])
        elems, mul, gens = G
        ginv = [group_inverse(elems, mul, g) for g in gens]
        k = count_classes(elems, mul, gens, ginv)
        ok(k == s * A + 8 * B and len(elems) == len(Q[0]) * s, f"Eisenstein matched k={k}")
        cases += 1
    report(f"{cases} matched products (Frobenius f=1,5,7 and Eisenstein s=7,13,25,49,49): k = sA + 8fB, odd, nonabelian")

    # 4. LARGE.md bilinear version: P(M), Q = P(M + [u]), G = Y x| Q
    lcases = 0
    for m, n in ((1, 2), (2, 1), (1, 3)):
        mats = [[[rng.randrange(3) for _ in range(m)] for _ in range(m)] for _ in range(n)]
        A, B = pencil_sums(mats, square=True)
        Qmats = []
        for k, M in enumerate(mats):
            N = [row + [0] for row in M] + [[0] * m + [int(k == 0)]]
            Qmats.append(N)
        mm = m + 1
        qel = [(a, b, c) for a in product(range(3), repeat=mm) for b in product(range(3), repeat=mm)
               for c in product(range(3), repeat=n)]

        def qmul(x, y, Qmats=Qmats):
            f = bilinear(x[0], Qmats, y[1])
            return (vec_add(x[0], y[0]), vec_add(x[1], y[1]), tuple((p + q + r) % 3 for p, q, r in zip(x[2], y[2], f)))
        z0 = ((0,) * mm, (0,) * mm, (0,) * n)
        qel.remove(z0)
        qel.insert(0, z0)
        qgens = [(tuple(int(i == k) for i in range(mm)), (0,) * mm, (0,) * n) for k in range(mm)]
        qgens += [((0,) * mm, tuple(int(i == k) for i in range(mm)), (0,) * n) for k in range(mm)]
        qgens += [((0,) * mm, (0,) * mm, tuple(int(i == k) for i in range(n))) for k in range(n)]
        kq = count_classes(qel, qmul, qgens, [group_inverse(qel, qmul, g) for g in qgens])
        ok(kq == A + 8 * B, "LARGE k(Q) = A + 8B")
        yel, yadd, om, zero, ygens, s = eisenstein_module(2, 1)
        opow = [lambda u: u, om, lambda u: om(om(u))]
        gel = [(y, x) for y in yel for x in qel]
        gel.remove((zero, z0))
        gel.insert(0, (zero, z0))

        def gmul(x, y, qmul=qmul, yadd=yadd, opow=opow, mm=mm):
            return (yadd(x[0], opow[x[1][0][mm - 1]](y[0])), qmul(x[1], y[1]))
        ggens = [(g, z0) for g in ygens] + [(zero, g) for g in qgens]
        kg = count_classes(gel, gmul, ggens, [group_inverse(gel, gmul, g) for g in ggens])
        ok(kg == s * A + 8 * B and len(gel) == 9 * s * 3 ** (2 * m + n) and len(gel) % 2 == 1,
           f"LARGE G: {kg} vs {s * A + 8 * B}")
        lcases += 1
    report(f"{lcases} LARGE.md groups Y x| P(M+[u]): literal k = sA + 8B with A = sum 9^(m-rank)")


# ---------------------------------------------------------------- FIELD.md

def f27_mul(a, b):
    """F_3[t]/(t^3 - t - 1), coordinates (1, t, t^2)."""
    p = [0] * 5
    for i in range(3):
        for j in range(3):
            p[i + j] += a[i] * b[j]
    # t^4 = t^2 + t, t^3 = t + 1
    p[2] += p[4]
    p[1] += p[4]
    p[1] += p[3]
    p[0] += p[3]
    return (p[0] % 3, p[1] % 3, p[2] % 3)


def f27_pow(a, k):
    r = (1, 0, 0)
    for _ in range(k):
        r = f27_mul(r, a)
    return r


def f27_add(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def f27_neg(a):
    return tuple((-x) % 3 for x in a)


FRAYS = tuple(z for z in product(range(3), repeat=3) if any(z) and next(x for x in z if x) == 1)
FV = (0, 0, 0, 0, 0, 0, 1)


@cache
def field_E(y):
    y3, y9 = f27_pow(y, 3), f27_pow(y, 9)

    def form(a, b):
        x, z, c = a[:3], a[3:6], a[6]
        w, t, h = b[:3], b[3:6], b[6]
        term = f27_mul(y, f27_add(f27_mul(x, t), f27_neg(f27_mul(z, w))))[0]
        term += c * (f27_mul(y9, w)[0] - f27_mul(y3, t)[0])
        term -= h * (f27_mul(y9, x)[0] - f27_mul(y3, z)[0])
        return term % 3
    basis = [tuple(int(i == k) for i in range(7)) for k in range(7)]
    return tuple(tuple(form(a, b) for b in basis) for a in basis)


@cache
def field_g(y):
    return f27_pow(y, 2) + f27_pow(y, 8) + (1,)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b)) % 3


def vec7(code):
    return tuple((code // 3 ** j) % 3 for j in range(7))


def code7(v):
    return sum(x * 3 ** j for j, x in enumerate(v))


FU = tuple(vec7(k) for k in (1036, 1066, 1083))


def span_contains(gens, v):
    return rank3(list(gens) + [list(v)]) == rank3(list(gens))


@cache
def U_span():
    out = set()
    for co in product(range(3), repeat=3):
        out.add(tuple(sum(c * g[i] for c, g in zip(co, FU)) % 3 for i in range(7)))
    return frozenset(out)


def check_field_pencil():
    zero = (0, 0, 0)
    axes = [field_E((1, 0, 0)), field_E((0, 1, 0)), field_E((0, 0, 1))]
    for y in product(range(3), repeat=3):
        E = field_E(y)
        ok(all((E[i][j] + E[j][i]) % 3 == 0 for i in range(7) for j in range(7)), "E alternating")
        ok(all(E[i][j] == sum(y[k] * axes[k][i][j] for k in range(3)) % 3 for i in range(7) for j in range(7)),
           "E linear in y")
        ok(rank3(E) == (0 if y == zero else 6), "rank of E_y")
        if y != zero:
            g = field_g(y)
            ok(all(dot(row, g) == 0 for row in E), "g_y in radical")
            ok(field_g(tuple((-t) % 3 for t in y)) == g, "g_{-y} = g_y")
    rows = [[gi * yk % 3 for gi in field_g(y) for yk in y] for y in FRAYS]
    rel = (1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 2, 1, 1)
    ok(rank3(rows) == 12, "offset map rank 12")
    ok(all(sum(r * row[col] for r, row in zip(rel, rows)) % 3 == 0 for col in range(21)), "relation")
    ok(len(FRAYS) == 13 and all((y[0] == 0) == (k < 4) for k, y in enumerate(FRAYS)), "ray order")
    ok(rank3([list(g) for g in FU]) == 3 and FV not in U_span(), "U has dim 3, V not in U")
    ok(all(dot(g, field_g(y)) != 0 for g in FU for y in FRAYS), "U generators nonzero on every g_y")
    dirs = [k for k in range(3 ** 7) if vec7(k) not in U_span() and next(x for x in vec7(k) if x) == 1]
    ok(len(dirs) == 1080, "1080 directions")
    report("FIELD pencil: 27 alternating E_y (rank 6 off zero), radicals g_y, rank-12 offset map with "
           "relation (1,1,1,2,1,2,2,1,1,1,2,1,1), dim U = 3, V notin U, 1080 directions")
    return dirs


def offsets_for_pattern(zero_flags, rng):
    """Find a linear map Lambda (7x3) whose values h_y vanish exactly on rays
    with zero_flags[k] == 1.  Exhaustive-free: solve the linear system."""
    rows = [[gi * yk % 3 for gi in field_g(y) for yk in y] for y in FRAYS]
    support = [k for k, z in enumerate(zero_flags) if not z]
    ok(len(support) != 1, "single nonzero offset impossible")
    rel = (1, 1, 1, 2, 1, 2, 2, 1, 1, 1, 2, 1, 1)
    target = [0] * 13
    sup = list(support)
    if len(sup) % 2:
        for k in sup[:3]:
            target[k] = rel[k]  # rel * h = 1 on a triple (rel is self-inverse mod 3)
        sup = sup[3:]
    for idx, k in enumerate(sup):
        target[k] = rel[k] * (1 if idx % 2 == 0 else 2) % 3
    # solve rows * lam = target over F_3 by elimination on augmented matrix
    aug = [r + [t] for r, t in zip(rows, target)]
    m = [row[:] for row in aug]
    piv = []
    rk = 0
    for col in range(21):
        p = next((i for i in range(rk, 13) if m[i][col]), None)
        if p is None:
            continue
        m[rk], m[p] = m[p], m[rk]
        inv = m[rk][col]
        m[rk] = [(x * inv) % 3 for x in m[rk]]
        for i in range(13):
            if i != rk and m[i][col]:
                f = m[i][col]
                m[i] = [(a - f * b) % 3 for a, b in zip(m[i], m[rk])]
        piv.append(col)
        rk += 1
    ok(all(any(m[i][:21]) or m[i][21] == 0 for i in range(13)), "consistent system")
    lam = [0] * 21
    for i, col in enumerate(piv):
        lam[col] = m[i][21]
    Lam = [tuple(lam[3 * e:3 * e + 3]) for e in range(7)]
    for k, y in enumerate(FRAYS):
        h = dot(field_g(y), [dot(Lam[e], y) for e in range(7)])
        ok((h == 0) == bool(zero_flags[k]), "offset pattern realized")
    return Lam


def field_matrix(params, c, d, Lam):
    """FIELD.md Section 2.  params = (u, v, w, x_1..x_n)."""
    y, x = tuple(params[:3]), list(params[3:])
    n = len(x)
    size = 2 * n + 8
    M = [[0] * size for _ in range(size)]

    def put(i, j, t):
        M[i][j] = t % 3
        M[j][i] = (-t) % 3
    Z = 2 * n
    for i in range(n):
        prev = x[i - 1] if i > 0 else 0
        put(i, n + i, x[i])
        put(Z, n + i, prev)
        for e in range(7):
            put(i, Z + 1 + e, prev * d[i][e])
    E = field_E(y)
    for e in range(7):
        put(Z, Z + 1 + e, dot(Lam[e], y) + sum(x[i] * c[i][e] for i in range(n)))
        for f in range(e + 1, 7):
            put(Z + 1 + e, Z + 1 + f, E[e][f])
    return M


def field_literal(c, d, Lam):
    n = len(c)
    mats = coefficient_matrices(lambda p: field_matrix(p, c, d, Lam), n + 3)
    return alt_sums(enumerate_nullities(mats, su=0))


def field_baseline(n):
    N = 9 ** n
    H = sum(9 ** (j - 1) * 2 ** (n - j + 1) for j in range(1, n + 1))
    R = 11 ** n - N - H
    ok(R % 9 == 0, "R divisible by 9")
    Q = N + H + R // 9
    A = 9 ** (n + 4) + 9 ** 3 * H + 9 ** 2 * R + 26 * Q
    return A, A - 18 * Q, H


def field_IJ(c, d, Lam):
    """Formula (2) of FIELD.md."""
    n = len(c)
    N = 9 ** n
    I = J = 0
    for k, y in enumerate(FRAYS):
        g = field_g(y)
        h = dot(g, [dot(Lam[e], y) for e in range(7)])
        a = [dot(ci, g) for ci in c]
        b = [dot(di, g) for di in d]
        L = N * (h == 0)
        for j in range(1, n + 1):
            prod_ = 1
            for i in range(j + 1, n + 1):
                prod_ *= alpha(a[i - 1] - b[i - 1])
            num = 2 ** (n - j + 1) + alpha(h) * alpha(a[j - 1]) * prod_
            ok(num % 3 == 0, "Z integral")
            L += 9 ** (j - 1) * (num // 3)
        if k < 4:
            I += L
        else:
            J += L
    return I, J


def field_corrections(n, dvec):
    """Closed-form descent corrections of FIELD.md Section 4 (paper's D1, D2)."""
    low = high = 0
    for supp in range(1 << n):  # bit i: x_{i+1} nonzero
        descents = [i + 2 for i in range(n - 1) if (supp >> i) & 1 and not (supp >> (i + 1)) & 1]
        if not any(k >= 6 for k in descents):
            continue
        z = n - bin(supp).count("1")
        wgt = 9 ** z * 2 ** (n - z)
        if any(k <= 5 for k in descents):
            low += wgt
        else:
            high += wgt
    ok((72 * low) % 16 == 0 and high % 9 == 0, "integral corrections")
    D1, D2 = 72 * low // 16, high // 9
    vals = [dot(dvec, field_g(y)) for y in FRAYS]
    b, cc = vals[:4].count(0), vals[4:].count(0)
    return b * D2 - (D1 if dvec != FV else 0), cc * D2


def stronger_condition(c):
    """Row-4 condition: c_j + sum_{i>j} eps_i (c_i - V) notin U for all j, eps."""
    n = len(c)
    Us = U_span()
    for j in range(n):
        diffs = [tuple((a - b) % 3 for a, b in zip(c[i], FV)) for i in range(j + 1, n)]
        for eps in product((1, 2), repeat=len(diffs)):
            v = list(c[j])
            for e, dv in zip(eps, diffs):
                v = [(p + e * q) % 3 for p, q in zip(v, dv)]
            if tuple(v) in Us:
                return False
    return True


def condition_one(c, d):
    """Condition (1): c_j + sum_{i>j} eps_i (c_i - d_i) != 0."""
    n = len(c)
    for j in range(n):
        diffs = [tuple((a - b) % 3 for a, b in zip(c[i], d[i])) for i in range(j + 1, n)]
        for eps in product((1, 2), repeat=len(diffs)):
            v = list(c[j])
            for e, dv in zip(eps, diffs):
                v = [(p + e * q) % 3 for p, q in zip(v, dv)]
            if not any(v):
                return False
    return True


def random_pattern(rng, zeros_first):
    while True:
        flags = [1] * zeros_first + [0] * (4 - zeros_first)
        rng.shuffle(flags)
        flags += [rng.randrange(2) for _ in range(9)]
        if sum(1 for f in flags if not f) >= 2:
            return flags


def check_field_formula(dirs):
    rng = random.Random(4520)
    tests = 0
    # rows 0..3 type: last coordinate 1, d_i = V
    for n in (2, 3, 4, 4, 4, 5, 5, 5):
        for _ in range(3 if FAST else 6):
            c = [tuple(rng.randrange(3) for _ in range(6)) + (1,) for _ in range(n)]
            d = [FV] * n
            Lam = offsets_for_pattern(random_pattern(rng, rng.randrange(1, 4)), rng)
            ok(condition_one(c, d), "condition (1) from last coordinate")
            A, B, _ = field_baseline(n)
            I, J = field_IJ(c, d, Lam)
            lit = field_literal(c, d, Lam)
            ok(lit == (A + 16 * (I + J), B + 16 * I), f"FIELD (2) n={n}: {lit} vs predicted")
            tests += 1
    # row 4 type and extensions with arbitrary directions d notin U
    ext = 0
    for n in (5, 6, 6, 7, 7, 8, 9):
        reps = 1 if n >= 8 else (2 if FAST else 4)
        for _ in range(reps):
            while True:
                base = [tuple(rng.randrange(3) for _ in range(7)) for _ in range(5)]
                if stronger_condition(base):
                    break
            dvec = vec7(rng.choice(dirs)) if rng.random() < 0.85 else FV
            c = list(base)
            d = [FV] * 5
            for _ in range(6, n + 1):
                v = rng.choice(FU)
                sign = rng.choice((1, 2))
                c.append(tuple((p + sign * q) % 3 for p, q in zip(dvec, v)))
                d.append(dvec)
            ok(condition_one(c, d), "condition (1) for extension")
            flags = [1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0]  # FIXED pattern of row 4
            Lam = offsets_for_pattern(flags, rng)
            A, B, _ = field_baseline(n)
            I, J = field_IJ(c, d, Lam)
            if n >= 6:
                dI, dJ = field_corrections(n, dvec)
                I, J = I + dI, J + dJ
            lit = field_literal(c, d, Lam)
            ok(lit == (A + 16 * (I + J), B + 16 * I), f"FIELD extension n={n}: {lit} vs {(A + 16 * (I + J), B + 16 * I)}")
            ext += 1
    # recurrence (3) check against direct formula (2), with the fixed pattern
    rec = 0
    for _ in range(40):
        while True:
            base = [tuple(rng.randrange(3) for _ in range(7)) for _ in range(5)]
            if stronger_condition(base):
                break
        dvec = vec7(rng.choice(dirs))
        flags = [1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0]
        Lam = offsets_for_pattern(flags, rng)
        c, d = list(base), [FV] * 5
        I, J = field_IJ(c, d, Lam)
        for t in range(6, 10):
            v = rng.choice(FU)
            sign = rng.choice((1, 2))
            cn = tuple((p + sign * q) % 3 for p, q in zip(dvec, v))
            p = q = 0
            for k, y in enumerate(FRAYS):
                term = alpha(0 if flags[k] else 1) * int(dot(cn, field_g(y)) == 0)
                if k < 4:
                    p += term
                else:
                    q += term
            Hprev = field_baseline(t - 1)[2]
            I, J = 9 ** (t - 1) * (31 + p) + 4 * Hprev - I, 9 ** (t - 1) * (54 + q) + 9 * Hprev - J
            c.append(cn)
            d.append(dvec)
            ok((I, J) == field_IJ(c, d, Lam), "recurrence (3)")
            rec += 1
    # negative control: violate condition (1) and watch the literal count disagree
    neg_mismatch = 0
    for _ in range(12):
        n = 4
        while True:
            c = [tuple(rng.randrange(3) for _ in range(7)) for _ in range(n)]
            if not condition_one(c, [FV] * n):
                break
        Lam = offsets_for_pattern(random_pattern(rng, 2), rng)
        A, B, _ = field_baseline(n)
        I, J = field_IJ(c, [FV] * n, Lam)
        if field_literal(c, [FV] * n, Lam) != (A + 16 * (I + J), B + 16 * I):
            neg_mismatch += 1
    ok(neg_mismatch > 0, "negative control has power")
    report(f"FIELD formula (2): {tests} random rectangle-type configurations (n=2..5) match literal ranks; "
           f"{ext} row-4/extension configurations (n=5..9, random d incl. d=V) match (2)+(D1,D2) corrections; "
           f"recurrence (3) verified {rec} times; negative control (condition (1) violated) mismatched {neg_mismatch}/12")


def check_enumerator():
    """Cross-check the C enumerator against Python ranks on random pencils."""
    rng = random.Random(77)
    for size, nv, square in ((6, 3, False), (5, 3, True), (8, 4, False)):
        mats = [random_alternating(size, rng) if not square else
                [[rng.randrange(3) for _ in range(size)] for _ in range(size)] for _ in range(nv)]
        py = pencil_sums(mats, square=square)
        hist = enumerate_nullities(mats, su=0)
        c = sq_sums(hist) if square else alt_sums(hist)
        ok(py == c, "C enumerator agrees with Python ranks")
    # diagonal forms: nullity of diag(x0, x0 - x1) etc.
    mats = [[[0]] for _ in range(2)]
    hist = enumerate_nullities(mats, su=0, forms=((2, (1, 0)), (1, (1, 2))))
    tot = 0
    for x0, x1 in product(range(3), repeat=2):
        tot += 9 ** (1 + 2 * (x0 == 0) + ((x0 - x1) % 3 == 0))
    ok(sum(sq_sums(hist)[:1]) == tot, "diagonal forms")
    report("C rank enumerator agrees with independent Python ranks (alternating, square, diagonal forms)")


# ---------------------------------------------------------------- SKEW.md

SKEW_TEXT = """
00000000000   00000000210   00000000000
00000000000   00000000000   00000000101
00000110002   00002121120   00001212210
00002002010   00002201012   00002201012
00010120020   00110202111   00210011202
00202001011   00211010200   00110011211
00201000021   00100200101   00202200110
00010200022   00221000120   00122200202
00000000000   10202122001   02101121000
00021211000   20122001002   00220220002
00100221000   00012020210   02011201010
"""
SKEW_BLOCKS = [[[int(ch) for ch in line.split()[b]] for line in SKEW_TEXT.strip().splitlines()] for b in range(3)]
CROSS = (1, 0, 0)
SKEW_DIRS = (0, 656, 716, 1, 657, 717, 2, 658, 718, 996)


@cache
def skew_E(y):
    return tuple(tuple(sum(a * B[i][j] for a, B in zip(y, SKEW_BLOCKS)) % 3 for j in range(11)) for i in range(11))


@cache
def e_index(y):
    ok(y != CROSS, "ordinary ray")
    if y[1] == 0:
        return 0
    if y[2] == 0:
        return 1
    six = [r for r in FRAYS if r[1] and r[2]]
    return 2 + six.index(y)


def chain_lambda(y):
    u, v, w = y
    return ((u + w) % 3, (u + v) % 3, 0, 0, u % 3, u % 3, 0, 0, 0)


@cache
def skew_dir(k):
    D = SKEW_DIRS[k]
    return tuple([1 + ((D >> e) & 1) for e in range(8)] + [1, (D // 256) % 3, (D // 768) % 3])


def check_skew_pencil():
    for y in ((0, 0, 0),) + FRAYS:
        E = skew_E(y)
        ok(all((E[i][j] + E[j][i]) % 3 == 0 for i in range(11) for j in range(11)), "skew pencil alternating")
        if y == (0, 0, 0):
            ok(rank3(E) == 0, "zero")
        elif y == CROSS:
            ok(rank3(E) == 4 and all(E[r][c] == 0 for r in (0, 1, 8) for c in range(11)), "exceptional ray")
        else:
            e = e_index(y)
            ok(rank3(E) == 10 and not any(E[e]), "ordinary ray")
    report("SKEW pencil (parsed from SKEW.md): rank 10 with row e(y) zero at 12 ordinary rays, "
           "rank 4 with rows 0,1,8 zero at (1,0,0), all 13 + zero statements")


PRODS = (1, -2, 4, 4, 1, -2, 4, 4)
ACHG = (0, 0, 4, 4, 1, 2, 4, 4)
BCHG = (1, 2, 4, 4, 0, 0, 0, 0)


def greedy_digits(value, L, cap):
    ok(0 <= value <= cap * (9 ** L - 1) // 8, "digit range")
    digits = [0] * L
    for j in range(L - 1, -1, -1):
        digits[j] = min(cap, value // 9 ** j)
        value -= digits[j] * 9 ** j
    ok(value == 0, "greedy digits")
    return digits


def chain_table(L, i, j):
    """Own implementation of CHAIN.md Section 3 (with a different but equally
    valid choice among the two weight-4 columns)."""
    da, db = greedy_digits(i, L, 11), greedy_digits(j, L, 8)
    table = []
    for pos in range(1, L + 1):
        a, b = da[pos - 1], db[pos - 1]
        r = a % 4
        hi = (a - r) // 4
        v = b + r
        ok(v <= 11, "b + r <= 11")
        flips = {0: r & 1, 1: (r >> 1) & 1, 3: int(hi >= 1), 2: int(hi >= 2),
                 4: v & 1, 5: (v >> 1) & 1, 7: int(v >= 4), 6: int(v >= 8)}
        row = []
        for e in range(8):
            sign = (-1) ** (L - pos)
            base = 2 if sign * PRODS[e] > 0 else 0
            row.append((2 - base) if flips[e] else base)
        ach = sum(ACHG[e] for e in range(8) if flips[e])
        bch = sum(BCHG[e] for e in range(8) if flips[e])
        ok((bch, ach - bch) == (a, b), "digit flips")
        table.append(row + [1])
    table.append([0, 1, 1, 1, 0, 1, 1, 1, 1])
    return table


def skew_word_dirs(word):
    return [skew_dir(0)] + [skew_dir(int(ch)) for ch in word]


def skew_matrix(params, table, word):
    y, x = tuple(params[:3]), list(params[3:])
    n = len(x)
    ok(n == len(table) == len(word) + 1, "skew sizes")
    D = skew_word_dirs(word)
    size = 2 * n + 12
    M = [[0] * size for _ in range(size)]

    def put(i, j, t):
        M[i][j] = t % 3
        M[j][i] = (-t) % 3
    Z = 2 * n
    lam = chain_lambda(y)
    for i in range(n):
        prev = x[i - 1] if i else 0
        put(i, n + i, x[i])
        put(Z, n + i, prev)
        for e in range(11):
            put(i, Z + 1 + e, prev * D[i][e])
    E = skew_E(y)
    for e in range(11):
        t = 0
        if e <= 8:
            t = lam[e] + sum(table[i][e] * D[i][e] * x[i] for i in range(n))
        put(Z, Z + 1 + e, t)
        for f in range(e + 1, 11):
            put(Z + 1 + e, Z + 1 + f, E[e][f])
    return M


def skew_literal(word, table):
    n = len(word) + 1
    mats = coefficient_matrices(lambda p: skew_matrix(p, table, word), n + 3)
    return alt_sums(enumerate_nullities(mats, su=0))


def skew_start(L, table):
    """SKEW.md Section 3 baseline (single repeated direction), any table."""
    n = L + 1
    H = sum(9 ** (j - 1) * 2 ** (n - j + 1) for j in range(1, n + 1))
    R = 11 ** n - 9 ** n - H
    A = B = 9 ** (n + 6) + 9 ** 5 * H + 9 ** 4 * R
    A += 2 * (9 ** (n + 3) + 9 ** 3 * H + 9 ** 2 * R)
    for y in FRAYS:
        if y == CROSS:
            continue
        e = e_index(y)
        h = chain_lambda(y)[e]
        val = 9 ** n * (1 + 8 * (h == 0)) + R // 9
        for j in range(1, n + 1):
            prod_ = 1
            for i in range(j + 1, n + 1):
                prod_ *= alpha(table[i - 1][e] - 1)
            num = 2 ** (n - j + 1) + alpha(h) * alpha(table[j - 1][e]) * prod_
            ok(num % 3 == 0, "Z integral")
            val += 9 ** (j - 1) * (2 ** (n - j + 1) + 8 * (num // 3))
        A += 2 * val
        if y[0] == 0:
            B += 2 * val
    return A, B


@cache
def skew_halfrank(dirset, y):
    D = [skew_dir(k) for k in sorted(dirset)]
    E = skew_E(y)
    k = len(D)
    M = [[0] * (k + 11) for _ in range(k + 11)]
    for a, d in enumerate(D):
        for e in range(11):
            M[a][k + e] = d[e] % 3
            M[k + e][a] = (-d[e]) % 3
    for e in range(11):
        for f in range(11):
            M[k + e][k + f] = E[e][f]
    r = rank3(M)
    ok(r % 2 == 0, "even rank")
    return r // 2


@cache
def skew_losses(word):
    """Own descent-support computation of the losses (a, b) of SKEW.md (16a, 16b)."""
    L = len(word)
    n = L + 1
    dirs = [0] + [int(ch) for ch in word]
    ys = [(0, 0, 0)] + list(FRAYS)
    totA = totB = 0
    for supp in range(1 << n):
        des = [k for k in range(2, n + 1) if (supp >> (k - 2)) & 1 and not (supp >> (k - 1)) & 1]
        if not des:
            continue
        z = n - bin(supp).count("1")
        mult = 2 ** (n - z)
        dset = frozenset(dirs[k - 1] for k in des)
        for y in ys:
            r0 = 1 if y == (0, 0, 0) else (3 if y == CROSS else 6)
            r = skew_halfrank(dset, y)
            ok(r0 <= r <= 10, "half-rank bounds")
            loss = mult * (9 ** (10 - r0) - 9 ** (10 - r)) * 9 ** z  # scaled by 9^5
            if y != (0, 0, 0):
                loss *= 2
            totA += loss
            if y[0] == 0:
                totB += loss
    ok(totA % (16 * 9 ** 5) == 0 and totB % (16 * 9 ** 5) == 0, "integral losses")
    return totA // (16 * 9 ** 5), totB // (16 * 9 ** 5)


def check_skew_formula():
    rng = random.Random(9020)
    checks = 0
    for L in (1, 2, 3, 4, 5, 6):
        M1, M2 = 11 * (9 ** L - 1) // 8, 9 ** L - 1
        base = skew_start(L, chain_table(L, 0, 0))
        for _ in range(2 if FAST or L == 6 else 4):
            i, j = rng.randrange(M1 + 1), rng.randrange(M2 + 1)
            if rng.random() < 0.2:
                i, j = M1, M2
            word = "".join(rng.choice("0123456789") for _ in range(L))
            table = chain_table(L, i, j)
            st = skew_start(L, table)
            ok(st == (base[0] + 16 * (i + j), base[1] + 16 * i), "digit encoding shifts A,B")
            a, b = skew_losses(word)
            pred = (base[0] + 16 * (i + j - a), base[1] + 16 * (i - b))
            lit = skew_literal(word, table)
            ok(lit == pred, f"SKEW formula L={L} word={word}: {lit} vs {pred}")
            checks += 1
    report(f"SKEW (2): {checks} random (word, i, j) at L=1..6 match literal alternating ranks "
           f"(own pencil, own CHAIN digit encoding, own descent-support losses)")


@cache
def skew_losses_fast(word):
    """Same quantity as skew_losses, aggregated by (descent direction set, z)."""
    L = len(word)
    n = L + 1
    if len(set(word)) == 1:
        # one direction at every descent: r = r0 for every ray (checked in check_skew_single)
        return 0, 0
    ok(n <= 16, "support enumeration size")
    digit = [int(ch) for ch in word]  # direction used by a descent at position k=2..n is word[k-2]
    agg = {}
    full = (1 << n) - 1
    for supp in range(1 << n):  # bit k-1 set <=> x_k != 0
        des = (supp << 1) & ~supp & full & ~1  # bit k-1 set <=> x_{k-1} != 0 and x_k = 0 (k >= 2)
        if not des:
            continue
        mask = 0
        d = des
        while d:
            low = d & -d
            mask |= 1 << digit[low.bit_length() - 2]
            d ^= low
        z = n - bin(supp).count("1")
        agg[(mask, z)] = agg.get((mask, z), 0) + 2 ** (n - z)
    ys = [(0, 0, 0)] + list(FRAYS)
    totA = totB = 0
    for (mask, z), mult in agg.items():
        dset = frozenset(k for k in range(10) if mask >> k & 1)
        for y in ys:
            r0 = 1 if y == (0, 0, 0) else (3 if y == CROSS else 6)
            r = skew_halfrank(dset, y)
            loss = mult * (9 ** (10 - r0) - 9 ** (10 - r)) * 9 ** z * (1 if y == (0, 0, 0) else 2)
            totA += loss
            if y[0] == 0:
                totB += loss
    ok(totA % (16 * 9 ** 5) == 0 and totB % (16 * 9 ** 5) == 0, "integral losses")
    return totA // (16 * 9 ** 5), totB // (16 * 9 ** 5)


def check_skew_single():
    for k in range(10):
        for y in ((0, 0, 0),) + FRAYS:
            r0 = 1 if y == (0, 0, 0) else (3 if y == CROSS else 6)
            ok(skew_halfrank(frozenset([k]), y) == r0, "single direction half-rank r0")
    rng = random.Random(5)
    for L in range(2, 9):
        for _ in range(3):
            w = "".join(rng.choice("0123456789") for _ in range(L))
            ok(skew_losses_fast(w) == skew_losses(w), "fast losses agree")


SKEW_RANGES = (("7-13", 59, 480000, 1600000), ("7-10", 27, 1400000, 3200000),
               ("7-6", 16, 2900000, 4150000), ("7-4", 15, 3900000, 4450000),
               ("8", 75, 480000, 18000000), ("9", 75, 1600000, 170000000),
               ("10", 45, 16000000, 1500000000), ("11", 65, 147000000, 14000000000),
               ("12", 14, 1250000000, None))
SKEW_PARTS = ((480000, 4450000, 571, Fr(3)), (4450000, 35000000, 17, Fr(30)),
              (35000000, 270000000, 1, Fr(72)), (270000000, None, 1, None))
X_WINDOWS = {0: (479048, 4450000), 1: (3300480, 36000000), 2: (10 ** 7, 280000000), 3: (10 ** 8, None)}


@cache
def skew_baseline(L):
    return skew_start(L, chain_table(L, 0, 0))


def skew_segment(L, lo, hi, words):
    N = 9 ** L
    M1, M2 = 11 * (N - 1) // 8, N - 1
    J = M1 + M2
    lo, hi = Fr(lo), Fr(hi)
    rows = [skew_losses_fast(w) for w in words]
    A, B = skew_baseline(L)
    al, bl = rows[-1]
    T, z = A - 16 * al, 8 * (B - 16 * bl)
    W = al - rows[0][0]
    Q = max(b for a, b in rows) - min(b for a, b in rows)
    G = max([0] + [v[0] - u[0] for u, v in zip(rows, rows[1:])])
    Rp = max([0] + [v[1] - u[1] for u, v in zip(rows, rows[1:])])
    ok(T >= 9 ** 7 * N and T % 2 == 1 and 0 < z <= 8 * T and W >= 0 and hi + 8 < M2, f"segment basics L={L}")
    checks = 0
    for idx, (left, right, F_, D) in enumerate(SKEW_PARTS):
        b0 = max(lo, Fr(left))
        b1 = hi if right is None else min(hi, Fr(right))
        if b0 >= b1:
            # empty, or a single shared boundary point of [lo, hi], which lies in the
            # neighbouring (nondegenerate) part and is checked there
            continue
        # side conditions of SKEW.md Section 4 on this part
        xlo, xhi = X_WINDOWS[idx]
        # part 0 needs e <= 4449997, implied by X <= C <= 4450000; the others need X < xhi strictly
        ok(b0 * (1 - 17 * b1 / T) > xlo and (xhi is None or b1 < xhi or (idx == 0 and b1 <= xhi)),
           f"X inside the sieved window (L={L}, part {idx}, C in [{b0}, {b1}])")
        ok(128 * F_ <= b0, "8f <= C/16")
        slack = Fr(1, 100) - 17 * b1 / T   # need 17C/T + (16D + 8(F-1))/C <= 1/100 on the part
        ok(slack > 0, "17C/T small")
        if D is not None:
            ok((16 * D + 8 * (F_ - 1)) / b0 <= slack, "0.99C <= s")
        else:
            ok((Fr(100) / slack) ** 4 <= b0 ** 3, "0.99C <= s (fourth root)")
        for C in (b0, b1):
            if D is not None:
                lhs = Fr(413, 200) * C + (D * T + Fr(F_ - 1, 2) * (T - Fr(z, 8)) + 8 * F_ * Q) / C
                ok(lhs <= Fr(99, 100) * (J + W), f"(3) at L={L} C={C} part {idx}")
            else:
                H = Fr(99, 100) * (J + W) - Fr(413, 200) * C - 8 * F_ * Q / C
                ok(H > 0 and (Fr(25, 4) * T) ** 4 <= H ** 4 * C ** 3, f"(3) fourth power at L={L} C={C}")
            ok(G + 8 * F_ * Rp / (Fr(99, 100) * C) + Fr(1001, 500) * C + 8 * F_ <= J, f"(4) at L={L} C={C}")
            checks += 2
    return T * lo + z, T * hi + z, checks


def check_skew_intervals():
    path = os.path.join(HERE, "skew_words.txt")
    data = {}
    for line in open(path):
        key, word = line.split()
        ok(len(word) == int(key.split("-")[0]) and set(word) <= set("0123456789"), "word format")
        data.setdefault(key, []).append(word)
    ok(list(data) == [k for k, *_ in SKEW_RANGES], "word list keys in table order")
    covered = 9 ** 20
    intervals = 0
    ineq = 0
    for key, count, lo, hi in SKEW_RANGES:
        L = int(key.split("-")[0])
        ok(len(data[key]) == count, f"row count {key}")
        if hi is None:
            hi = Fr(23 * 9 ** L, 50)
        a, b, c = skew_segment(L, lo, hi, data[key])
        ok(a <= covered < b, f"overlap at {key}")
        covered = b
        intervals += 1
        ineq += c
    for L in range(13, 68):
        N = 9 ** L
        a, b, c = skew_segment(L, Fr(9 * N, 2000), Fr(23 * N, 50), ["0" * L])
        ok(a <= covered < b, f"overlap at L={L}")
        covered = b
        intervals += 1
        ineq += c
    ok(covered >= 9 ** 144 and intervals == 64, "SKEW intervals reach 9^144")
    # cross-check own baseline and own losses against the packet (read-only import)
    sys.path.insert(0, HERE)
    try:
        import skew_counts as packet
        for L in (6, 7, 8, 12, 13, 40, 67):
            ok(packet.starting(L) == skew_baseline(L), f"baseline agrees with packet at L={L}")
        mism = sum(packet.drops(w) != skew_losses_fast(w) for ws in data.values() for w in ws)
        ok(mism == 0, "losses agree with packet")
        agree = "own baselines/losses equal the packet's values"
    except ImportError:
        agree = "packet import unavailable"
    report(f"SKEW Section 4: 64 intervals recomputed from own pencil/encoding/losses, overlapping from "
           f"9^20 to past 9^144; {ineq} endpoint inequalities (3),(4) exact; side conditions T>=9^7N, T odd, "
           f"0<z<=8T, W>=0, C+8<M2, X windows, 0.99C<=s; {agree}")


# ---------------------------------------------------------------- LARGE.md

def check_large_tables():
    # residue table of Section 3
    table = {1: ((1, 7, 17, 23), (0, 4)), 3: ((4, 8, 16, 20), (1, 7)), 5: ((5, 11, 13, 19), (2, 6)),
             7: ((2, 10, 14, 22), (1, 7)), 9: ((5, 11, 13, 19), (0, 4)), 11: ((4, 8, 16, 20), (3, 5)),
             13: ((1, 7, 17, 23), (2, 6)), 15: ((2, 10, 14, 22), (3, 5))}
    for r, (us, vs) in table.items():
        for U in us:
            for V in vs:
                s = U * U + 3 * V * V
                ok(U % 3 and s % 16 == r and s % 2 == 1, "residue table entry")
        gu = max((us[(k + 1) % 4] - us[k]) % 24 for k in range(4))
        gv = max((vs[(k + 1) % 2] - vs[k]) % 8 for k in range(2))
        ok(gu <= 10 and gv <= 6, "residue gaps")
    ok(Fr(22, 3) * 36 ** 2 < 100 ** 2, "36 sqrt(22/3) < 100")
    # bound (4) arithmetic
    ok(Fr(19, 10) * Fr(11, 9) ** 2 * (1 + Fr(2, 81)) * (1 + Fr(2, 9 ** 4)) < Fr(291, 100), "2.91 bound")
    ok(Fr(291, 100) + 162 * Fr(19, 10) * Fr(1, 9 ** 36) < 3, "A <= 3*9^m")
    ok(Fr(11, 9) ** 3 / (1 - Fr(1, 36)) < Fr(19, 10), "product bound 1.9")
    ok(27 * 16 > 300, "9^(3/2) > 300/16")

    def shape(b, r, p0, L):
        T = 3 ** r
        ok(2 ** (b - 1) * T <= L < 2 ** b * T, "L range")
        tern = [3 ** i for i in range(r)]
        binw = [T * 2 ** i for i in range(b - 1)] + [L - 2 ** (b - 1) * T + 1]
        reach = 0
        for w in tern:          # ternary contributes {0, w, 2w}
            ok(w <= reach + 1, "ternary reach")
            reach += 2 * w
        for w in binw:
            ok(1 <= w <= reach + 1, "binary reach")
            reach += w
        ok(reach == L, "all nullities up to L")
        if (b, r) in ((3, 2), (5, 1)):
            D1, D2 = 8, 2 ** (b - 3) * T
        else:
            D1, D2 = 2 ** (b // 2), 2 ** (b - b // 2)
        S = 2 * (D1 + D2) + 5 + p0
        mJ = sum(binw) + 3 * sum(tern)
        ok(mJ == L + (T - 1) // 2, "m_J")
        prod_ = Fr(1)
        for h in binw + [3 * w for w in tern]:
            prod_ *= 1 + Fr(2, 9 ** min(h, 40))  # exact for h <= 40, an upper bound beyond
        ok(prod_ < Fr(19, 10), "product < 1.9")
        return S, S + (T - 1) // 2

    rows = ((6, 0, 0, 37, 53, 54, 63, 144, 162), (6, 0, 1, 38, 54, 55, 63, 147, 163),
            (6, 0, 2, 39, 55, 56, 63, 150, 164), (6, 0, 3, 40, 57, 58, 63, 155, 165),
            (3, 2, 0, 43, 61, 62, 71, 166, 184), (5, 1, 0, 46, 65, 66, 95, 177, 235),
            (7, 0, 0, 53, 74, 75, 127, 202, 306), (8, 0, 0, 69, 95, 128, 255, 292, 578),
            (9, 0, 0, 101, 138, 256, 511, 495, 1122))
    covered = set()
    for b, r, p0, E0, a0, L0, L1, N0, N1 in rows:
        T = 3 ** r
        Es = set()
        for L in range(2 ** (b - 1) * T, 2 ** b * T):
            S, E = shape(b, r, p0, L)
            ok(S >= 37, "S >= 37")
            Es.add(E)
        ok(Es == {E0}, "E column")
        alpha = -(-4 * E0 // 3) + 3
        ok(alpha == a0, "alpha column")
        ok(max(2 ** (b - 1) * T, alpha + 1) == L0 and 2 ** b * T - 1 == L1, "L column")
        Ns = set()
        for L in range(L0, L1 + 1):
            for N in range(L + E0 + alpha, 2 * L + E0):
                m = L + E0
                ok(m + -(-4 * (m - L) // 3) + 3 <= N < m + L, "(5)")
                Ns.add(N)
        ok(min(Ns) == N0 and max(Ns) == N1 and Ns == set(range(N0, N1 + 1)), "N column")
        covered |= Ns
    ok(covered == set(range(144, 1123)), "144..1122 covered")
    top = 1122
    for b in range(10, 400):
        Eb = 2 * (2 ** (b // 2) + 2 ** (b - b // 2)) + 5
        ab = -(-4 * Eb // 3) + 3
        ok(Eb + ab + 2 <= 2 ** (b - 1), "E_b + alpha_b + 2 <= 2^(b-1)")
        if b <= 24:
            for L in (2 ** (b - 1), 2 ** b - 1):
                shape(b, 0, 0, L)
        lowN, highN = 2 ** (b - 1) + Eb + ab, 2 * (2 ** b - 1) + Eb - 1
        ok(lowN <= top + 1, f"join at b={b}")
        top = highN
    for b in range(9, 400):
        Eb = 2 * (2 ** (b // 2) + 2 ** (b - b // 2)) + 5
        Eb1 = 2 * (2 ** ((b + 1) // 2) + 2 ** (b + 1 - (b + 1) // 2)) + 5
        ok(Eb1 <= 2 * Eb - 5, "E_{b+1} <= 2E_b - 5")
    report("LARGE tables: residue table (all 64 (U,V) residue pairs, gaps 10/6), error constant "
           "36 sqrt(22/3) < 100, bound (4) constants 2.91 and 3, product < 1.9 for every L of every "
           "row (and b = 10..24 binary-only), all 9 dimension rows recomputed (E, alpha, L, N), "
           "N = 144..1122 covered with no gap, joins checked for b = 10..399 plus the induction step")


# ------------------------------------------------- shared C number theory

C_NT = r"""
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) {
  if (m < (1ULL << 32)) return (a * b) % m;
  return (uint64_t)((u128)a * b % m);
}
static uint64_t powmod(uint64_t a, uint64_t e, uint64_t m) {
  uint64_t r = 1 % m; a %= m;
  while (e) { if (e & 1) r = mulmod(r, a, m); a = mulmod(a, a, m); e >>= 1; }
  return r;
}
/* Miller-Rabin with the first twelve prime bases: deterministic below 3.3e24. */
static int is_prime(uint64_t n) {
  static const uint64_t B[12] = {2,3,5,7,11,13,17,19,23,29,31,37};
  if (n < 2) return 0;
  for (int i = 0; i < 12; i++) if (n % B[i] == 0) return n == B[i];
  uint64_t d = n - 1; int s = 0;
  while (!(d & 1)) { d >>= 1; s++; }
  for (int i = 0; i < 12; i++) {
    uint64_t x = powmod(B[i], d, n);
    if (x == 1 || x == n - 1) continue;
    int comp = 1;
    for (int r = 1; r < s; r++) { x = mulmod(x, x, n); if (x == n - 1) { comp = 0; break; } }
    if (comp) return 0;
  }
  return 1;
}
static uint64_t gcd64(uint64_t a, uint64_t b) { while (b) { uint64_t t = a % b; a = b; b = t; } return a; }
"""

C_BANDS = C_NT + r"""
/* BANDS.md Section 3 (norm gaps, combined gaps) and Section 6 (coefficients). */
#define NLIM 280000000ULL
static uint8_t *nb;
static int isnorm(uint64_t s) {
  if (s % 6 != 1 || s > NLIM) return 0;
  uint64_t p = s / 6; return (nb[p >> 3] >> (p & 7)) & 1;
}
static int frob(uint64_t e, uint64_t f) {      /* second construction of BANDS Section 2 */
  uint64_t r = e + 8;
  if (9 * f >= r || gcd64(r, f) != 1) return 0;
  uint64_t q = 1 + f * (r - 9 * f);
  if ((q - 1) % (3 * f) != 0) { printf("BAD 3f\n"); exit(9); }
  return is_prime(q);
}
int main(void) {
  nb = calloc(NLIM / 48 + 2, 1);
  for (uint64_t U = 1; U * U <= NLIM; U++)
    for (uint64_t V = 0; U * U + 3 * V * V <= NLIM; V++) {
      uint64_t s = U * U + 3 * V * V;
      if (s % 6 == 1) { uint64_t p = s / 6; nb[p >> 3] |= (uint8_t)(1u << (p & 7)); }
    }
  /* (a) every s_top in (1e7-48, 2.8e8) has a norm among s_top - 48 i, i < 24 */
  printf("NORMGAP");
  for (int c = 0; c < 8; c++) {           /* s = 48 k + 6 c + 1 */
    uint64_t base = 6 * c + 1, last = 0, maxgap = 0; int fail = 0;
    for (uint64_t s = base; s < NLIM; s += 48) {
      if (isnorm(s)) { if (last && s > 10000000ULL && s - last > maxgap) maxgap = s - last; last = s; }
      if (s > 10000000ULL - 48 && (last == 0 || s - last > 23 * 48)) fail = 1;
    }
    if (NLIM - last > maxgap) maxgap = NLIM - last;
    printf(" %llu:%llu:%d", (unsigned long long)(base % 16), (unsigned long long)maxgap, fail);
  }
  printf("\n");
  /* (b) windows of ten consecutive candidates in [3300001, 35999995] */
  printf("COMBINED");
  static const uint64_t FS[5] = {5, 7, 11, 13, 17};
  for (int c = 0; c < 8; c++) {
    uint64_t base = 6 * c + 1, first = 3300001, last = 0, maxgap = 0; int run = 0, worst = 0;
    uint64_t s0 = first + ((base + 48 - first % 48) % 48);
    for (uint64_t e = s0; e <= 35999995ULL; e += 48) {
      int use = isnorm(e);
      for (int k = 0; k < 5 && !use; k++) use = frob(e, FS[k]);
      if (use) { if (last && e - last > maxgap) maxgap = e - last; last = e; run = 0; }
      else { run++; if (run > worst) worst = run; }
    }
    printf(" %llu:%llu:%d", (unsigned long long)(base % 16), (unsigned long long)maxgap, worst);
  }
  printf("\n");
  /* (c) every e = 1 mod 6 in [479005, 4449997] */
  uint64_t count = 0, norms = 0, frobs = 0, maxf = 0, maxe = 0, missing = 0;
  for (uint64_t e = 479005; e <= 4449997ULL; e += 6) {
    count++;
    if (isnorm(e)) { norms++; continue; }
    uint64_t got = 0;
    for (uint64_t f = 5; f <= 571 && !got; f += 2) {
      if (f % 3 == 0 || 1008 * f > e + 8) continue;
      if (frob(e, f)) got = f;
    }
    if (!got) { missing++; printf("MISSING %llu\n", (unsigned long long)e); continue; }
    frobs++;
    if (got > maxf) { maxf = got; maxe = e; }
  }
  printf("COEF %llu %llu %llu %llu %llu %llu\n", (unsigned long long)count, (unsigned long long)norms,
         (unsigned long long)frobs, (unsigned long long)maxf, (unsigned long long)maxe, (unsigned long long)missing);
  return 0;
}
"""


def check_bands_sieves():
    exe = compile_c("bands", C_BANDS)
    out = subprocess.run([exe], capture_output=True, text=True, check=True).stdout.split("\n")
    lines = {ln.split()[0]: ln.split()[1:] for ln in out if ln.strip()}
    ok("MISSING" not in lines, "BANDS Section 6: no missing coefficient")
    gaps = sorted((int(r), int(g), int(f)) for r, g, f in (x.split(":") for x in lines["NORMGAP"]))
    ok(len(gaps) == 8 and sorted(r for r, _, _ in gaps) == list(range(1, 16, 2)), "eight odd residues")
    ok(all(f == 0 and g <= 1152 for _, g, f in gaps), "norm windows of 24")
    comb = sorted((int(r), int(g), int(w)) for r, g, w in (x.split(":") for x in lines["COMBINED"]))
    ok(all(w < 10 and g <= 480 for _, g, w in comb), "combined windows of 10")
    count, norms, frobs, maxf, maxe, missing = map(int, lines["COEF"])
    ok(count == 661833 and missing == 0 and norms + frobs == count and maxf <= 571, "Section 6 coverage")
    report(f"BANDS sieves (own C, direct norm enumeration + Miller-Rabin): norm gaps by s mod 16 "
           f"{[g for _, g, _ in gaps]} (<= 1152, no 24 empty candidates for 1e7 < X < 2.8e8); combined "
           f"gaps {[g for _, g, _ in comb]} (<= 480, longest empty run {max(w for *_, w in comb)} < 10 "
           f"on [3300001, 35999995]); Section 6: all {count} e = 1 mod 6 in [479005, 4449997] usable "
           f"({norms} norms, {frobs} Frobenius, max least f = {maxf} at e = {maxe}, 1008f <= e+8)")


# ---------------------------------------------------------------- SWEEP.md

C_SWEEP = C_NT + r"""
/* SWEEP.md at selected centers e: collect EVERY interval of v given by a word, a
   shift u and an admissible f, sort, and test that the union covers [0, 3T-1].
   Interval endpoints come straight from the class count (no f-monotone shortcut). */
typedef __int128 i128;
typedef struct { long long lo, hi; } IV;
static int cmp(const void *x, const void *y) {
  long long a = ((const IV *)x)->lo, b = ((const IV *)y)->lo;
  return (a > b) - (a < b);
}
int main(void) {
  long long L, N, A, B, S, low, high, F, nw, nc;
  if (scanf("%lld %lld %lld %lld %lld %lld %lld %lld %lld", &L, &N, &A, &B, &S, &low, &high, &F, &nw) != 9) return 2;
  long long *wa = malloc(sizeof(long long) * nw), *wb = malloc(sizeof(long long) * nw);
  for (long long k = 0; k < nw; k++) if (scanf("%lld %lld", &wa[k], &wb[k]) != 2) return 3;
  if (scanf("%lld", &nc) != 1) return 4;
  long long T = A - 16 * S, z = 8 * (B - 16 * S), M1 = 11 * (N - 1) / 8, M2 = N - 1, TOP = 3 * T - 1;
  size_t cap = (size_t)nw * (size_t)(F / 2 + 2) * 3;
  IV *iv = malloc(sizeof(IV) * cap);
  long long bad = 0, total = 0;
  for (long long t = 0; t < nc; t++) {
    long long c; if (scanf("%lld", &c) != 1) return 5;
    if (c % 6 != 1 || c < low || c > high) { printf("BADCENTER %lld\n", c); return 6; }
    int rad = (L == 6 && c < 30000) ? 1 : 0;
    i128 Uc = (i128)T * c + z;
    size_t cnt = 0;
    for (int d = -rad; d <= rad; d++) {
      long long e = c + 48 * d, r = e + 8;
      if (e <= 0 || r >= N - 1) { printf("BADE %lld\n", e); return 7; }
      for (long long f = 1; f <= F && 9 * f < r; f += 2) {
        if (gcd64((uint64_t)r, (uint64_t)f) != 1) continue;
        uint64_t q = 1 + (uint64_t)f * (uint64_t)(r - 9 * f);
        if (!is_prime(q)) continue;
        if ((q - 1) % (uint64_t)(3 * f)) { printf("BAD3F\n"); return 8; }
        long long s = r - 8 * f;
        if (s != f + (long long)((q - 1) / (uint64_t)f)) { printf("BADS\n"); return 9; }
        i128 span = (i128)r * M1 + (i128)s * M2 - (i128)r * s;
        for (long long k = 0; k < nw; k++) {
          i128 K = (i128)s * (A - 16 * wa[k]) + (i128)8 * f * (B - 16 * wb[k]);
          i128 diff = Uc - K;
          if (diff % 16 != 0) { printf("BADDIV\n"); return 10; }
          i128 O = diff / 16, lo = O - span, hi = O - (i128)r * s;
          if (hi < 0 || lo > TOP) continue;
          if (lo < 0) lo = 0;
          if (hi > TOP) hi = TOP;
          iv[cnt].lo = (long long)lo; iv[cnt].hi = (long long)hi; cnt++;
        }
      }
    }
    qsort(iv, cnt, sizeof(IV), cmp);
    long long cur = 0;
    for (size_t k = 0; k < cnt && cur <= TOP; k++) {
      if (iv[k].lo > cur) break;
      if (iv[k].hi + 1 > cur) cur = iv[k].hi + 1;
    }
    total += (long long)cnt;
    if (cur <= TOP) { bad++; printf("UNCOVERED %lld %lld\n", c, cur); }
  }
  printf("DONE %lld %lld %lld\n", nc, bad, total);
  return 0;
}
"""

SWEEP_SETTINGS = {6: (2400, 15500, 450000, 4300), 7: (4210, 43000, 500000, 2800)}


def sweep_constants(L):
    A, B = skew_baseline(L)
    N = 9 ** L
    anchor, lo, hi, F_ = SWEEP_SETTINGS[L]
    S = anchor * N
    T, z = A - 16 * S, 8 * (B - 16 * S)
    ok(T > 0 and T % 2 == 1 and hi + 8 < N - 1, "sweep constants")
    return A, B, N, S, T, z


def sweep_words():
    words = open(os.path.join(HERE, "sweep_words.txt")).read().split()
    ok(len(words) == len(set(words)) == 738, "738 distinct sweep words")
    by = {L: [w for w in words if len(w) == L] for L in (6, 7)}
    ok(len(by[6]) == 333 and len(by[7]) == 405, "333 + 405 words")
    return by


def check_sweep(centers_per_length=None):
    by = sweep_words()
    left, right = 45 * 10 ** 15, 9 ** 20
    spans = {}
    for L in (6, 7):
        A, B, N, S, T, z = sweep_constants(L)
        anchor, lo, hi, F_ = SWEEP_SETTINGS[L]
        spans[L] = (T * lo + z, T * (hi - 48) + z)
        for w in by[L]:
            a, b = skew_losses_fast(w)
            ok(A - 16 * a >= B - 16 * b > 0, "positive sums")
    ok(spans[6][0] <= left and spans[7][0] <= spans[6][1] and spans[7][1] >= right, "SWEEP spans cover")
    # the reduction from t to (center e, v): exact arithmetic on random targets
    rng = random.Random(1945)
    for L in (6, 7):
        A, B, N, S, T, z = sweep_constants(L)
        anchor, lo, hi, F_ = SWEEP_SETTINGS[L]
        for _ in range(2000):
            t = rng.randrange(spans[L][0], spans[L][1] + 1) | 1
            e = -(-(t - z) // T)
            while e % 6 != 1 or (T * e + z - t) % 16:
                e += 1
            v = (T * e + z - t) // 16
            ok(lo <= e <= hi and 0 <= v < 3 * T, "center and offset ranges")
    exe = compile_c("sweep", C_SWEEP)
    summary = []
    for L in (6, 7):
        A, B, N, S, T, z = sweep_constants(L)
        anchor, lo, hi, F_ = SWEEP_SETTINGS[L]
        allc = list(range(lo + (7 - lo % 6) % 6, hi + 1, 6))
        ok(len(allc) == (72416 if L == 6 else 76167), "cell count")
        k = centers_per_length or (300 if FAST else 1200)
        rng = random.Random(L)
        pick = set(allc[:k // 4]) | set(allc[-k // 4:]) | set(rng.sample(allc, k // 2))
        if L == 6:
            special = [c for c in allc if c < 30000]
            pick |= set(special[::max(1, len(special) // (k // 4))])
        pick = sorted(pick)
        rows = [skew_losses_fast(w) for w in by[L]]
        data = [L, N, A, B, S, lo, hi, F_, len(rows)] + [x for r in rows for x in r] + [len(pick)] + pick
        out = subprocess.run([exe], input=" ".join(map(str, data)), capture_output=True, text=True,
                             check=True).stdout.split()
        ok(out[-4] == "DONE" and int(out[-2]) == 0, f"SWEEP slice uncovered: {' '.join(out[:40])}")
        summary.append(f"L={L}: {len(pick)} of {len(allc)} cells, {int(out[-1])} intervals")
    report("SWEEP: spans [U(l),U(h-48)] overlap and cover [45e15, 9^20]; t -> (e, v) reduction checked on "
           "4000 random targets; own-loss exhaustive interval unions (all words, all admissible f by "
           "Miller-Rabin, sorted sweep) cover [0,3T) at sampled cells: " + "; ".join(summary))


def check_sweep_full():
    """Every one of the 148,583 cells (about 25 minutes, one thread)."""
    by = sweep_words()
    exe = compile_c("sweep", C_SWEEP)
    done = []
    for L in (6, 7):
        A, B, N, S, T, z = sweep_constants(L)
        anchor, lo, hi, F_ = SWEEP_SETTINGS[L]
        allc = list(range(lo + (7 - lo % 6) % 6, hi + 1, 6))
        rows = [skew_losses_fast(w) for w in by[L]]
        data = [L, N, A, B, S, lo, hi, F_, len(rows)] + [x for r in rows for x in r] + [len(allc)] + allc
        out = subprocess.run([exe], input=" ".join(map(str, data)), capture_output=True, text=True,
                             check=True).stdout.split()
        ok(out[-4] == "DONE" and int(out[-3]) == len(allc) and int(out[-2]) == 0,
           f"SWEEP full replay: {' '.join(out[:40])}")
        done.append(f"L={L}: all {len(allc)} cells, {int(out[-1])} intervals")
    report("SWEEP full independent replay (own losses, exhaustive sorted unions): " + "; ".join(done))


# ---------------------------------------------------------------- PRIMES.md

C_PRIMES = C_NT + r"""
/* Primes p in [lo, hi] with p > 3: least odd prime d < min(p, 8192) such that
   q = 1 + d(p - d) is prime.  Class 0 holds p <= 2^20, else the class is p mod 210.
   With a third argument, read targets from stdin and print the least d of each. */
#include <math.h>
static uint32_t ds[2000]; static int nd = 0;
static uint64_t least(uint64_t p) {
  for (int k = 0; k < nd && ds[k] < p; k++) {
    uint64_t d = ds[k];
    if (is_prime(1 + d * (p - d))) return d;
  }
  return 0;
}
int main(int argc, char **argv) {
  uint64_t lo = strtoull(argv[1], 0, 10), hi = strtoull(argv[2], 0, 10);
  uint64_t root = (uint64_t)sqrtl((long double)hi) + 2, blim = root > 8192 ? root : 8192;
  uint8_t *comp = calloc(blim + 1, 1);
  uint32_t *bp = malloc(sizeof(uint32_t) * (blim / 2 + 16)); size_t nbp = 0;
  for (uint64_t i = 2; i <= blim; i++) {
    if (comp[i]) continue;
    bp[nbp++] = (uint32_t)i;
    for (uint64_t j = i * i; j <= blim; j += i) comp[j] = 1;
  }
  for (size_t k = 0; k < nbp && bp[k] < 8192; k++) if (bp[k] > 2) ds[nd++] = bp[k];
  if (argc > 3) {
    unsigned long long t;
    while (scanf("%llu", &t) == 1) printf("%llu %llu %d\n", t, (unsigned long long)least(t), is_prime(t));
    return 0;
  }
  static uint64_t cnt[211], mx[211], ex[211];
  const uint64_t BLK = 1ULL << 22;
  uint8_t *seg = malloc(BLK);
  uint64_t total = 0;
  for (uint64_t start = lo; start <= hi; start += BLK) {
    uint64_t end = hi - start < BLK - 1 ? hi : start + BLK - 1;
    memset(seg, 0, (size_t)(end - start + 1));
    for (size_t k = 0; k < nbp; k++) {
      uint64_t p = bp[k];
      if (p * p > end) break;
      uint64_t m = (start + p - 1) / p * p;
      if (m < p * p) m = p * p;
      for (; m <= end; m += p) seg[m - start] = 1;
    }
    for (uint64_t x = start; x <= end; x++) {
      if (seg[x - start] || x < 5) continue;
      uint64_t d = least(x);
      if (!d) { printf("UNCOVERED %llu\n", (unsigned long long)x); return 1; }
      int c = x <= 1048576ULL ? 0 : (int)(x % 210);
      cnt[c]++; total++;
      if (d > mx[c]) { mx[c] = d; ex[c] = x; }
      if (d > mx[210]) { mx[210] = d; ex[210] = x; }
    }
    if (end == hi) break;
  }
  for (int c = 0; c < 210; c++)
    if (cnt[c]) printf("CLASS %d %llu %llu %llu\n", c, (unsigned long long)cnt[c],
                       (unsigned long long)mx[c], (unsigned long long)ex[c]);
  printf("TOTAL %llu %llu %llu\n", (unsigned long long)total, (unsigned long long)mx[210],
         (unsigned long long)ex[210]);
  return 0;
}
"""

C_PI = r"""
/* pi(n) by the Lucy Hedgehog recursion on the values floor(n/i). */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc, char **argv) {
  long long n = atoll(argv[1]), r = (long long)sqrtl((long double)n);
  while (r * r > n) r--;
  while ((r + 1) * (r + 1) <= n) r++;
  long long *lo = malloc(sizeof(long long) * (r + 2)), *hi = malloc(sizeof(long long) * (r + 2));
  for (long long v = 1; v <= r; v++) lo[v] = v - 1;
  for (long long i = 1; i <= r; i++) hi[i] = n / i - 1;
  for (long long p = 2; p <= r; p++) {
    if (lo[p] == lo[p - 1]) continue;
    long long sp = lo[p - 1], p2 = p * p;
    for (long long i = 1; i <= r && n / i >= p2; i++) {
      long long u = i * p;
      long long sub = u <= r ? hi[u] : lo[n / u];
      hi[i] -= sub - sp;
    }
    for (long long v = r; v >= p2; v--) lo[v] -= lo[v / p] - sp;
  }
  printf("%lld\n", hi[1]);
  return 0;
}
"""


def run_least(exe, targets):
    out = subprocess.run([exe, "0", "0", "list"], input=" ".join(map(str, targets)), capture_output=True,
                         text=True, check=True).stdout.split("\n")
    return {int(a): (int(b), int(c)) for a, b, c in (ln.split() for ln in out if ln.strip())}


def run_range(exe, lo, hi):
    out = subprocess.run([exe, str(lo), str(hi)], capture_output=True, text=True, check=True).stdout
    ok("UNCOVERED" not in out, f"prime target without witness in [{lo},{hi}]")
    stats = {}
    for ln in out.split("\n"):
        f = ln.split()
        if f and f[0] == "CLASS":
            stats[int(f[1])] = tuple(map(int, f[2:]))
        elif f and f[0] == "TOTAL":
            total = tuple(map(int, f[1:]))
    return stats, total


def check_primes(big=None):
    exe = compile_c("primes", C_PRIMES, ("-lm",))
    pi = compile_c("pi", C_PI, ("-lm",))
    # 1. the packet's own program at 10^7 against an independent computation
    pkt = os.path.join(build_dir(), "prime_targets")
    subprocess.run(["g++", "-std=c++20", "-O2", "-march=native", "-o", pkt,
                    os.path.join(HERE, "prime_targets.cpp")], check=True)
    theirs = {}
    for ln in subprocess.run([pkt, "10000000"], capture_output=True, text=True, check=True).stdout.split("\n"):
        f = ln.split()
        if f and f[0] == "class":
            theirs[int(f[1])] = (int(f[3]), int(f[9]), int(f[11]))
    mine, total7 = run_range(exe, 5, 10 ** 7)
    ok(set(theirs) == set(mine) and len(mine) == 49, "49 classes")
    for c, (n, mx, ex) in theirs.items():
        ok(mine[c][0] == n and mine[c][1] == mx and (ex == 0 or mine[c][2] == ex), f"class {c} at 1e7")
    # 2. the receipts: class totals equal pi(10^11) - 2, and every recorded maximum
    rec = []
    for name in ("prime_targets_0.txt", "prime_targets_1.txt"):
        for ln in open(os.path.join(HERE, name)):
            f = ln.split()
            if f and f[0] == "class":
                ok(f[3] == f[5], "covered equals targets")
                rec.append((int(f[1]), int(f[3]), int(f[9]), int(f[11])))
    ok(len(rec) == 49 and len({r[0] for r in rec}) == 49, "49 receipt classes")
    pi11 = int(subprocess.run([pi, str(10 ** 11)], capture_output=True, text=True, check=True).stdout)
    pi20 = int(subprocess.run([pi, str(2 ** 20)], capture_output=True, text=True, check=True).stdout)
    ok(sum(r[1] for r in rec) == pi11 - 2, "receipt totals = pi(1e11) - 2")
    ok(dict((r[0], r[1]) for r in rec)[0] == pi20 - 2 == mine[0][0], "class 0 = primes 5..2^20")
    ok(mine[0][1:] == (rec[0][2], rec[0][3]) if rec[0][0] == 0 else True, "class 0 maximum")
    least = run_least(exe, [r[3] for r in rec if r[3]] + [99173328431])
    for c, n, mx, ex in rec:
        ok(least[ex][1] == 1 and least[ex][0] == mx and (c == 0 or ex % 210 == c), f"receipt maximum class {c}")
    t = 99173328431
    q = 1 + 3079 * (t - 3079)
    ok(least[t] == (3079, 1) and q == 305354668758809 and is_prime(q) and q * 3079 == 940187025108372911
       and max(r[2] for r in rec) == 3079, "largest least complement")
    # 3. own exhaustive ranges
    hi = big or (2 * 10 ** 7 if FAST else 10 ** 8)
    stats, tot = run_range(exe, 5, hi)
    win = []
    for lo_, hi_ in ((10 ** 11 - 3 * 10 ** 6, 10 ** 11), (t - 10 ** 5, t + 10 ** 5)):
        s2, t2 = run_range(exe, lo_, hi_)
        win.append(f"[{lo_},{hi_}]: {t2[0]} primes, max least d {t2[1]}")
    # 4. small checks of the reduction (9-class group, factor rule) are in check_witnesses
    report(f"PRIMES: packet program at 1e7 agrees class-by-class with independent least-d search "
           f"(49 classes, {total7[0]} targets); receipts: 49 classes sum to pi(1e11)-2 = {pi11 - 2} "
           f"(own Lucy-Hedgehog pi), class 0 = pi(2^20)-2 = {pi20 - 2}, all 49 recorded maxima and "
           f"examples re-derived; t=99173328431 needs d=3079, q=305354668758809 prime; own search over all "
           f"{tot[0]} primes 5..{hi} (max least d {tot[1]} at {tot[2]}) and windows " + "; ".join(win))


# ------------------------------------------------------------- witnesses

def norm_rep(s):
    """U >= 1, V >= 0 with U^2 + 3V^2 = s, or None."""
    V = 0
    while 3 * V * V < s:
        U2 = s - 3 * V * V
        U = isqrt(U2)
        if U * U == U2 and U >= 1:
            return U, V
        V += 1
    return None


def literal_small(t):
    """(C_q x| C_d) x C_m with t classes, counted literally."""
    if t % 9 == 0:
        q, d, m = 19, 3, t // 9
    else:
        p = t // 3 if t % 3 == 0 else t
        p = next(h for h in range(5, p + 1, 2) if p % h == 0)
        m = t // p
        d = next(k for k in range(3, p, 2) if is_prime(k) and is_prime(1 + k * (p - k)))
        q = 1 + d * (p - d)
    elems, mul, gens = frobenius(q, d)
    E2 = [(g, k) for g in elems for k in range(m)]

    def mul2(x, y):
        return (mul(x[0], y[0]), (x[1] + y[1]) % m)
    G2 = [(g, 0) for g in gens] + [(elems[0], 1 % m)]
    inv2 = [(group_inverse(elems, mul, g[0]), (-g[1]) % m) for g in G2]
    k = count_classes(E2, mul2, G2, inv2)
    ok(k == t and len(E2) % 2 == 1 and not is_abelian(mul2, G2), f"literal small group for {t}")
    return dict(q=q, d=d, m=m, order=len(E2))


def sweep_search(t):
    by = sweep_words()
    for L in (6, 7):
        A, B, N, S, T, z = sweep_constants(L)
        anchor, lo, hi, F_ = SWEEP_SETTINGS[L]
        if not T * lo + z <= t <= T * (hi - 48) + z:
            continue
        e = -(-(t - z) // T)
        while e % 6 != 1 or (T * e + z - t) % 16:
            e += 1
        M1, M2 = 11 * (N - 1) // 8, N - 1
        rows = [(w, skew_losses_fast(w)) for w in by[L]]
        for u in ((0, -1, 1) if L == 6 and e < 30000 else (0,)):
            r = e + 48 * u + 8
            for f in range(1, F_ + 1, 2):
                if 9 * f >= r:
                    break
                if gcd(f, r) != 1 or not is_prime(1 + f * (r - 9 * f)):
                    continue
                q, s = 1 + f * (r - 9 * f), r - 8 * f
                for w, (a, b) in rows:
                    K = s * (A - 16 * a) + 8 * f * (B - 16 * b)
                    ok((t - K) % 16 == 0, "sweep divisibility")
                    D = (t - K) // 16
                    if r * s <= D <= r * M1 + s * M2 - r * s:
                        i = D * pow(r, -1, s) % s
                        j = (D - r * i) // s
                        if j > M2:
                            h = -(-(j - M2) // r)
                            i, j = i + h * s, j - h * r
                        ok(0 <= i <= M1 and 0 <= j <= M2, "sweep digits")
                        return dict(L=L, word=w, i=i, j=j, q=q, f=f, s=s, ab=(a, b))
    raise AssertionError(f"FAIL: no sweep witness for {t}")


def skew_segments():
    data = {}
    for line in open(os.path.join(HERE, "skew_words.txt")):
        key, word = line.split()
        data.setdefault(key, []).append(word)
    segs = []
    for key, count, lo, hi in SKEW_RANGES:
        L = int(key.split("-")[0])
        segs.append((L, Fr(lo), Fr(23 * 9 ** L, 50) if hi is None else Fr(hi), data[key]))
    for L in range(13, 68):
        segs.append((L, Fr(9 * 9 ** L, 2000), Fr(23 * 9 ** L, 50), ["0" * L]))
    return segs


def is_norm6(s):
    return s % 6 == 1 and norm_rep(s) is not None


def frob_f(e, fs):
    for f in fs:
        r = e + 8
        if f % 2 and f % 3 and 9 * f < r and gcd(r, f) == 1 and is_prime(1 + f * (r - 9 * f)):
            return f
    return None


def skew_search(t):
    for L, lo, hi, words in skew_segments():
        A, B = skew_baseline(L)
        rows = [skew_losses_fast(w) for w in words]
        T, z = A - 16 * rows[-1][0], 8 * (B - 16 * rows[-1][1])
        if not T * lo + z <= t <= T * hi + z:
            continue
        N = 9 ** L
        M1, M2 = 11 * (N - 1) // 8, N - 1
        J = M1 + M2
        C = Fr(t - z, T)
        X = C - 17 * C * C / T
        res = (t - z) * pow(T, -1, 16) % 16
        e = int(X)
        while e % 6 != 1 or e % 16 != res:
            e -= 1
        aux = None
        if C <= 4450000:
            ok(X - e < 48, "part 0 window")
            if is_norm6(e):
                f, aux = 1, norm_rep(e)
            else:
                f = frob_f(e, [k for k in range(5, 572, 2) if 1008 * k <= e + 8])
                aux = (1 + f * (e + 8 - 9 * f),)
        elif C <= 35000000:
            while True:
                if is_norm6(e):
                    f, aux = 1, norm_rep(e)
                    break
                f = frob_f(e, (5, 7, 11, 13, 17))
                if f:
                    aux = (1 + f * (e + 8 - 9 * f),)
                    break
                e -= 48
            ok(X - e <= 480, "part 1 window")
        elif C <= 270000000:
            while not is_norm6(e):
                e -= 48
            f, aux = 1, norm_rep(e)
            ok(X - e <= 1152, "part 2 window")
        else:
            us = [x for x in range(24) if x % 3 and any((x * x + 3 * y * y) % 16 == res for y in range(8))]
            U = isqrt(int(X)) + 1
            while not (U % 24 in us and (U + 1) ** 2 <= X):
                U -= 1
            vs = [y for y in range(8) if (U * U + 3 * y * y) % 16 == res]
            V = isqrt(int((X - U * U) / 3)) + 1
            while not (V % 8 in vs and 3 * V * V <= X - U * U):
                V -= 1
            ok(V >= 0, "V nonnegative")
            e, f, aux = U * U + 3 * V * V, 1, (U, V)
            ok((X - e) ** 4 <= 10 ** 8 * X, "part 3 error bound 100 X^(1/4)")
        s = e - 8 * (f - 1)
        ok(Fr(99, 100) * C <= s <= C and gcd(s, 8 * f) == 1 and s + 8 * f < M2, "s range")
        for w, (a, b) in zip(words, rows):
            D = t - s * (A - 16 * a) - 8 * f * (B - 16 * b)
            ok(D % 16 == 0, "skew divisibility")
            D //= 16
            if D >= s * (s + 8 * f):
                break
        ok(s * (s + 8 * f) <= D <= s * (J - s), "row selection")
        r = s + 8 * f
        i = D * pow(8 * f, -1, s) % s
        j = (D - r * i) // s
        if j > M2:
            h = -(-(j - M2) // r)
            i, j = i + h * s, j - h * r
        ok(0 <= i <= M1 and 0 <= j <= M2 and r * i + s * j == D, "skew digits")
        return dict(L=L, word=w, i=i, j=j, f=f, s=s, aux=aux, ab=(a, b))
    raise AssertionError(f"FAIL: no skew witness for {t}")


def verify_skew_like(t, wit, literal):
    """Class count of SKEW.md (2) for (word, i, j), by the closed formula with own
    table/losses and, when small enough, by literal enumeration of all ranks."""
    L, w, i, j, f, s = wit["L"], wit["word"], wit["i"], wit["j"], wit["f"], wit["s"]
    table = chain_table(L, i, j)
    A0, B0 = skew_start(L, table)
    a, b = skew_losses_fast(w)
    Ap, Bp = A0 - 16 * a, B0 - 16 * b
    ok(s * Ap + 8 * f * Bp == t, f"SKEW formula class count for {t}")
    if "q" in wit or len(wit.get("aux", ())) == 1:
        q = wit.get("q") or wit["aux"][0]
        ok(is_prime(q) and (q - 1) % (3 * f) == 0 and f % 2 == 1 and s == f + (q - 1) // f, "Frobenius kernel")
        kern = f * q
    else:
        U, V = wit["aux"]
        ok(U * U + 3 * V * V == s and gcd(s, 6) == 1 and s > 1 and f == 1, "Eisenstein kernel")
        kern = s
    order = 9 ** (L + 7) * 3 ** (L + 6) * kern
    ok(order % 2 == 1 and order > t, "odd order")
    if literal:
        ok(skew_literal(w, table) == (Ap, Bp), f"literal ranks for {t}")
    return order


def large_shape(N):
    rows = [(6, 0, p0) for p0 in range(4)] + [(3, 2, 0), (5, 1, 0)] + [(b, 0, 0) for b in range(7, 64)]
    for b, r, p0 in rows:
        T = 3 ** r
        if (b, r) in ((3, 2), (5, 1)):
            D1, D2 = 8, 2 ** (b - 3) * T
        else:
            D1, D2 = 2 ** (b // 2), 2 ** (b - b // 2)
        S = 2 * (D1 + D2) + 5 + p0
        E = S + (T - 1) // 2
        alpha = -(-4 * E // 3) + 3
        L0, L1 = max(2 ** (b - 1) * T, alpha + 1), 2 ** b * T - 1
        for L in range(L0, L1 + 1):
            if L + E + alpha <= N <= 2 * L + E - 1:
                tern = [(3, 3 ** k) for k in range(r)]
                binw = [(2, T * 2 ** k) for k in range(b - 1)] + [(2, L - 2 ** (b - 1) * T + 1)]
                coords = tern + binw
                if (b, r) in ((3, 2), (5, 1)):
                    left, right = binw[:3], tern + binw[3:]
                else:
                    left, right = coords[: b // 2], coords[b // 2:]
                return dict(left=left, right=right, pad=p0, L=L, E=E, S=S)
    raise AssertionError("no LARGE row")


def large_matrices(shp, digits_at):
    """LARGE.md Section 2: coefficient matrices (x..., u, v, w, c, y) of the S x S block R,
    built from the text (own interpolation and own DAG), and the diagonal forms of J."""
    left, right, pad = shp["left"], shp["right"], shp["pad"]
    coords = left + right
    k = len(coords)
    U_, V_, W_, C_, Y_ = range(k, k + 5)
    nv = k + 5
    binary = [h for h, (d, w) in enumerate(coords) if d == 2]
    # P on the grid x {0,1}^2, then interpolate one coordinate at a time
    doms = [range(d) for d, w in coords] + [range(2), range(2)]
    vals = {}
    for pt in product(*doms):
        x, u, v = pt[:k], pt[k], pt[k + 1]
        G = (1 + u) * (1 + v)
        for h in binary:
            G *= 1 + x[h]
        dig = digits_at.get(x, (0, 0))[u]
        e = (dig % 3, dig // 3)[v]
        vals[pt] = (-(e + 1) * G) % 3
    for pos, dom in enumerate(doms):
        new = {}
        for pt in vals:
            if pt[pos] != 0:
                continue
            f = [vals[pt[:pos] + (t,) + pt[pos + 1:]] for t in dom]
            co = [f[0], (f[1] - f[0]) % 3] if len(dom) == 2 else [f[0], (f[2] - f[1]) % 3, (-sum(f)) % 3]
            for ex, cval in enumerate(co):
                new[pt[:pos] + (ex,) + pt[pos + 1:]] = cval
        vals = new
    # vertices
    names = ["src", "pre"]
    lmon = list(product(*[range(d) for d, w in left], range(2)))
    rmon = list(product(*[range(d) for d, w in right], range(2)))
    names += [("L", m) for m in lmon] + ["A*", "B*", "D*", "E*"] + [("R", m) for m in rmon]
    idx = {nm: i for i, nm in enumerate(names)}
    edges = []  # (from, to, {var: coefficient})

    def last_var(m):
        return max(i for i, a in enumerate(m) if a)
    lvar = [h for h in range(len(left))] + [U_]
    rvar = [len(left) + h for h in range(len(right))] + [V_]
    for m in lmon:
        if any(m):
            i = last_var(m)
            par = m[:i] + (m[i] - 1,) + m[i + 1:]
            edges.append((idx[("L", par)], idx[("L", m)], {lvar[i]: 1}))
    for m in rmon:
        if any(m):
            i = last_var(m)
            par = m[:i] + (m[i] - 1,) + m[i + 1:]
            edges.append((idx[("R", m)], idx[("R", par)], {rvar[i]: 1}))
    for pt, cval in vals.items():
        if cval:
            lm = pt[:len(left)] + (pt[k],)
            rm = pt[len(left):k] + (pt[k + 1],)
            edges.append((idx[("L", lm)], idx[("R", rm)], {Y_: cval}))
    bl = lambda m, part: all(e == 0 or d == 2 for e, (d, w) in zip(m, part))
    for m in lmon:
        if bl(m, left):
            edges.append((idx[("L", m)], idx["A*"], {C_: 1}))
    for m in rmon:
        if bl(m, right):
            edges.append((idx["B*"], idx[("R", m)], {C_: 1}))
    edges.append((idx["A*"], idx["B*"], {Y_: 1}))
    edges.append((idx["A*"], idx["D*"], {Y_: 1, V_: -1}))
    edges.append((idx["D*"], idx["E*"], {W_: 1}))
    edges.append((idx["E*"], idx["B*"], {W_: -1}))
    lroot, sink = idx[("L", lmon[0])], idx[("R", rmon[0])]
    edges.append((idx["src"], lroot, {Y_: 2}))
    edges.append((idx["src"], idx["pre"], {C_: -1}))
    edges.append((idx["pre"], lroot, {C_: 1}))
    edges.append((idx["src"], sink, {C_: 1}))
    nvert = len(names)
    rows_ = [i for i in range(nvert) if i != sink]
    cols_ = [i for i in range(nvert) if i != idx["src"]]
    S = len(rows_) + pad
    ok(S == shp["S"], "S = 2(D1+D2)+5+p0")
    mats = [[[0] * S for _ in range(S)] for _ in range(nv)]
    rpos = {v: a for a, v in enumerate(rows_)}
    cpos = {v: a for a, v in enumerate(cols_)}
    for v in range(nvert):  # identity part of I - T, homogenized by y
        if v in rpos and v in cpos:
            mats[Y_][rpos[v]][cpos[v]] += 1
    for a, b, lin in edges:   # minus T
        for var, cf in lin.items():
            mats[var][rpos[a]][cpos[b]] -= cf
    for p in range(pad):
        mats[Y_][S - pad + p][S - pad + p] += 1
    mats = [[[x % 3 for x in row] for row in M] for M in mats]
    forms = []
    for h, (d, w) in enumerate(coords):
        forms.append((w, [int(i == h) for i in range(nv)]))
        if d == 3:
            forms.append((2 * w, [1 if i == h else (2 if i == Y_ else 0) for i in range(nv)]))
    return mats, forms, nv, U_


def large_grid_points(shp):
    coords = shp["left"] + shp["right"]
    order = sorted(range(len(coords)), key=lambda h: -coords[h][1])
    pts = {}
    for kk in range(shp["L"] + 1):
        x = [None] * len(coords)
        rem = kk
        for h in order:
            d, w = coords[h]
            c = min(rem // w, d - 1)
            rem -= c * w
            x[h] = (1 - c) if d == 2 else (2, 0, 1)[c]   # nullity contributions 0, w, 2w at y = 1
        ok(rem == 0, "grid point exists")
        nul = sum(w if x[h] == 0 else (2 * w if (d == 3 and x[h] == 1) else 0) for h, (d, w) in enumerate(coords))
        ok(nul == kk and tuple(x) not in pts, "nullity of x(k) at y = 1")
        pts[tuple(x)] = kk
    return pts


def large_witness(t):
    N = 0
    while 9 ** (N + 1) <= t:
        N += 1
    shp = large_shape(N)
    L, E = shp["L"], shp["E"]
    m = L + E
    mats, forms, nv, su = large_matrices(shp, {})
    A, B = sq_sums(enumerate_nullities(mats, su=su, forms=forms))
    ok(9 ** m <= A <= 3 * 9 ** m and 0 < B <= A and A % 2 == 1, "LARGE (4) for the literal A, B")
    C = Fr(t - 8 * B, A)
    X = C - 32 * C * C / A
    res = (t - 8 * B) * pow(A, -1, 16) % 16
    allowedU = [x for x in range(24) if x % 3 and any((x * x + 3 * y * y) % 16 == res for y in range(8))]
    U = isqrt(int(X)) + 1
    while not (U % 24 in allowedU and (U + 1) ** 2 <= X):
        U -= 1
    allowedV = [y for y in range(8) if (U * U + 3 * y * y) % 16 == res]
    V = isqrt(int((X - U * U) / 3)) + 1
    while not (V % 8 in allowedV and 3 * V * V <= X - U * U):
        V -= 1
    s = U * U + 3 * V * V
    ok(V >= 0 and gcd(s, 6) == 1 and s <= X and (X - s) ** 4 <= 10 ** 8 * X, "LARGE (6)")
    D = (t - s * A - 8 * B)
    ok(D % 16 == 0, "LARGE congruence")
    D //= 16
    ok(s * (s + 8) < 2 * C * C <= D <= 3 * C * 9 ** L < 9 ** (L + 1) * s, "LARGE Section 3 chain")
    i = D * pow(8, -1, s) % s
    j = (D - (s + 8) * i) // s
    ok(0 <= i < 9 ** (L + 1) and 0 <= j < 9 ** (L + 1), "LARGE digits")
    pts = large_grid_points(shp)
    dig = {}
    for x, kk in pts.items():
        dig[x] = ((i // 9 ** kk) % 9, (j // 9 ** kk) % 9)
    mats2, forms2, nv2, su2 = large_matrices(shp, dig)
    A2, B2 = sq_sums(enumerate_nullities(mats2, su=su2, forms=forms2))
    ok(s * A2 + 8 * B2 == t, f"LARGE literal class count for t ~ 9^{N}")
    n_coords = nv
    order = 9 * s * 3 ** (2 * (m) + n_coords)
    ok(order % 2 == 1, "odd order")
    return dict(N=N, L=L, S=shp["S"], m=m, U=U, V=V, vectors=3 ** nv)


def check_witnesses():
    out = []
    # small targets: literal Cayley-free counting of (C_q x| C_d) x C_m
    for t in (5, 7, 9, 11, 15, 27, 81):
        g = literal_small(t)
        out.append(f"{t}: q={g['q']},d={g['d']},m={g['m']}")
    # 10^11 - 1 by the reduction of PRIMES.md: a prime factor p > 3, Frobenius group, times C_{t/p}
    t = 10 ** 11 - 1
    p = next(h for h in range(5, 10 ** 6, 2) if t % h == 0 and is_prime(h))
    d = next(k for k in range(3, 8192, 2) if is_prime(k) and is_prime(1 + k * (p - k)))
    q = 1 + d * (p - d)
    elems, mul, gens = frobenius(q, d)
    inv = [group_inverse(elems, mul, g) for g in gens]
    ok(count_classes(elems, mul, gens, inv) == p, "Frobenius factor literal")
    out.append(f"1e11-1: C_{q} x| C_{d} (literal {p} classes) x C_{t // p}")
    # FIELD.md Section 6 example straight from the text
    c = [vec7(k) for k in (806, 740, 1331, 1274)]
    dd = [vec7(729)] * 4
    lam = [tuple((k // 3 ** e) % 3 for e in range(3)) for k in (3, 3, 4, 0, 0, 0, 0)]
    Ap, Bp = field_literal(c, dd, lam)
    f, q = 215, 59341
    s = f + (q - 1) // f
    ok((Ap, Bp) == (45653851, 45106953) and s == 491 and is_prime(q) and (q - 1) % (3 * f) == 0
       and s * Ap + 8 * f * Bp == 10 ** 11 + 1 and field_IJ(c, dd, lam) == (7564, 23920), "FIELD example")
    out.append("1e11+1: FIELD text example (2187 literal ranks)")
    # FIELD witness from the packet generator, recounted with own matrices
    try:
        sys.path.insert(0, HERE)
        import class_witness as cw
        rect = rectangles_binary()
        for t in ((10 ** 11 + 3, 45 * 10 ** 15 - 1) if FAST else (10 ** 11 + 3, 10 ** 13 + 7, 45 * 10 ** 15 - 1)):
            g = cw.middle(t, rect)
            c = [vec7(k) for k in g["c"]]
            dd = [vec7(k) for k in g["d"]]
            lam = [tuple((k // 3 ** e) % 3 for e in range(3)) for k in g["offsets"]]
            f, q = g["f"], g["q"]
            s = f + (q - 1) // f
            r = s + 8 * f
            ok(is_prime(q) and (q - 1) % (3 * f) == 0 and f % 2 == 1 and r % 6 == 3 and gcd(r, f) == 1,
               "FIELD auxiliary")
            Ap, Bp = field_literal(c, dd, lam)
            ok(s * Ap + 8 * f * Bp == t and g["order"] % 2 == 1, f"FIELD witness {t}")
            out.append(f"{t}: FIELD n={len(c)} ({3 ** (len(c) + 3)} literal ranks)")
    except ImportError as exc:
        out.append(f"FIELD generator unavailable ({exc})")
    # SWEEP and SKEW: own searches, own formula, literal ranks at L <= 7
    for t in (45 * 10 ** 15 + 1, 9 ** 20 - 2, 9 ** 20):
        wit = sweep_search(t)
        verify_skew_like(t, wit, literal=True)
        out.append(f"{t}: SWEEP L={wit['L']} f={wit['f']} ({3 ** (wit['L'] + 4)} literal ranks)")
    for t in (9 ** 20, 9 ** 20 + 2, 9 ** 144 - 2):
        wit = skew_search(t)
        lit = wit["L"] <= 7
        verify_skew_like(t, wit, literal=lit)
        out.append(f"{'9^144-2' if t == 9 ** 144 - 2 else t}: SKEW L={wit['L']} f={wit['f']}"
                   + (f" ({3 ** (wit['L'] + 4)} literal ranks)" if lit else " (closed formula)"))
    # LARGE: own shape, own DAG matrices, literal baseline and literal class count
    for t, name in ((9 ** 144, "9^144"), (9 ** 144 + 2, "9^144+2"), (10 ** 200 + 1, "10^200+1")):
        g = large_witness(t)
        out.append(f"{name}: LARGE N={g['N']} L={g['L']} S={g['S']} ({2 * g['vectors']} literal ranks)")
    report("boundary witnesses: " + "; ".join(out))


def loguniform_odd(rng, lo, hi):
    a, b = lo.bit_length(), hi.bit_length()
    while True:
        t = rng.getrandbits(rng.randint(a, b)) | 1
        if lo <= t <= hi:
            return t


def check_random():
    rng = random.Random(2051 if not FAST else 7)
    out = []
    # FIELD: packet generator, own literal recount
    sys.path.insert(0, HERE)
    import class_witness as cw
    rect = rectangles_binary()
    nf = 3 if FAST else 12
    lens = []
    for _ in range(nf):
        t = loguniform_odd(rng, 10 ** 11, 45 * 10 ** 15)
        g = cw.middle(t, rect)
        c = [vec7(k) for k in g["c"]]
        dd = [vec7(k) for k in g["d"]]
        lam = [tuple((k // 3 ** e) % 3 for e in range(3)) for k in g["offsets"]]
        f, q = g["f"], g["q"]
        s = f + (q - 1) // f
        ok(is_prime(q) and (q - 1) % (3 * f) == 0 and f % 2 == 1, "FIELD auxiliary")
        Ap, Bp = field_literal(c, dd, lam)
        ok(s * Ap + 8 * f * Bp == t, f"random FIELD target {t}")
        lens.append(len(c))
    out.append(f"{nf} FIELD targets (n = {sorted(set(lens))}) by literal ranks")
    # SWEEP: own search and formula, a few literal
    ns = 6 if FAST else 30
    for k in range(ns):
        t = loguniform_odd(rng, 45 * 10 ** 15, 9 ** 20)
        wit = sweep_search(t)
        verify_skew_like(t, wit, literal=(k < 3))
    out.append(f"{ns} SWEEP targets (own search, formula; 3 literal)")
    # SKEW: own search and formula; literal when L = 7
    nk = 40 if FAST else 300
    lit = 0
    for k in range(nk):
        t = loguniform_odd(rng, 9 ** 20, 9 ** 144)
        wit = skew_search(t)
        do_lit = wit["L"] == 7 and lit < 3
        verify_skew_like(t, wit, literal=do_lit)
        lit += do_lit
    out.append(f"{nk} SKEW targets (own search incl. all four coefficient regimes, formula; {lit} literal)")
    # LARGE: literal baselines and class counts for N up to 306 (S <= 64)
    nl = 2 if FAST else 6
    Ns = []
    for _ in range(nl):
        N = rng.randint(144, 306)
        t = (9 ** N + rng.randrange(9 ** N * 8)) | 1
        g = large_witness(t)
        Ns.append(g["N"])
    out.append(f"{nl} LARGE targets at N = {sorted(Ns)} by literal ranks")
    report("random targets: " + "; ".join(out))


SECTIONS = {
    "groups": lambda: check_groups(),
    "field": lambda: check_field_formula(check_field_pencil()),
    "skew": lambda: (check_enumerator(), check_skew_pencil(), check_skew_single(), check_skew_formula(),
                     check_skew_intervals()),
    "large": lambda: check_large_tables(),
    "bands": lambda: check_bands_sieves(),
    "sweep": lambda: check_sweep(),
    "sweepfull": lambda: check_sweep_full(),
    "primes": lambda: check_primes(),
    "primesbig": lambda: check_primes(10 ** 9),
    "witnesses": lambda: check_witnesses(),
    "random": lambda: check_random(),
}
DEFAULT = ["groups", "field", "skew", "large", "bands", "sweep", "primes", "witnesses", "random"]


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    todo = DEFAULT if not args or args == ["all"] else args
    if "full" in args:
        todo = [x if x != "primes" else "primesbig" for x in DEFAULT] + ["sweepfull"]
    start = time.time()
    for name in todo:
        if name == "full":
            continue
        ok(name in SECTIONS, f"unknown section {name}")
        t0 = time.time()
        SECTIONS[name]()
        print(f"  [{name}: {time.time() - t0:.1f} s]", flush=True)
    print(f"ALL {len(RESULTS)} CHECKS PASSED in {time.time() - start:.0f} s"
          + (" (fast mode)" if FAST else ""), flush=True)



FIELD_RECTANGLES = ((4, 1, 7540, 9690, 21500, 58300), (4, 2, 13340, 17000, 21500, 58300),
                    (4, 3, 19810, 24290, 21500, 58300), (5, 3, 198000, 207000, 175000, 515000),
                    (5, 3, 198000, 207000, 320000, 370000))   # FIELD.md Section 3 table
ROW4_FLAGS = (1, 1, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0)          # pattern 1110111110000


def check_rectangles_sample():
    """Corners and random interior pairs of the five FIELD rectangles: the packet's
    exhaustive marker supplies a preimage (--find), which is then checked here by
    condition (1), formula (2) and literal ranks of every matrix."""
    sys.path.insert(0, HERE)
    import class_witness as cw
    import field as pf
    ok(tuple(pf.RECTANGLES) == FIELD_RECTANGLES and tuple(pf.FIXED) == ROW4_FLAGS, "transcribed table")
    rect = rectangles_binary()
    rng = random.Random(27)
    per = 2 if FAST else 40
    count = 0
    for idx, (n, k, i0, i1, j0, j1) in enumerate(FIELD_RECTANGLES):
        A, B, _ = field_baseline(n)
        pairs = [(i0, j0), (i0, j1), (i1, j0), (i1, j1)]
        pairs += [(rng.randint(i0, i1), rng.randint(j0, j1)) for _ in range(per)]
        for I, J in pairs:
            c, lam = cw.recover(rect, idx, I, J)
            c = [tuple(v) for v in c]
            lam = [tuple(v) for v in lam]
            d = [FV] * n
            flags = tuple(int(dot(field_g(y), [dot(lam[e], y) for e in range(7)]) == 0) for y in FRAYS)
            ok(sum(flags[:4]) == k, "k zero offsets among the first four rays")
            if idx < 4:
                ok(all(v[6] == 1 for v in c) and condition_one(c, d), "condition (1)")
            else:
                ok(flags == ROW4_FLAGS and stronger_condition(c), "row 4 stronger condition")
            ok(field_IJ(c, d, lam) == (I, J), f"formula (2) at rectangle {idx} pair {(I, J)}")
            ok(field_literal(c, d, lam) == (A + 16 * (I + J), B + 16 * I), f"literal ranks at {(I, J)}")
            count += 1
    report(f"FIELD rectangles: {count} pairs (all 20 corners plus random interior points) realized by "
           f"vectors satisfying (1) (row 4: the stronger U-condition and fixed pattern), confirmed by own "
           f"formula (2) and literal ranks of all 3^(n+3) matrices")


FU_SIGNED = frozenset(FU) | frozenset(f27_neg(v) for v in FU)


def verify_field_witness(t, g):
    """Check one FIELD witness from first principles: auxiliary group, condition (1),
    the Section 3/4 shape, own formula (2) with own descent corrections, own
    baseline, and the class number identity.  Returns n."""
    c = [vec7(k) for k in g["c"]]
    d = [vec7(k) for k in g["d"]]
    lam = [tuple((k // 3 ** e) % 3 for e in range(3)) for k in g["offsets"]]
    n = len(c)
    f, q = g["f"], g["q"]
    ok(f > 0 and f % 2 == 1 and (q - 1) % (3 * f) == 0 and is_prime(q), f"FIELD auxiliary at {t}")
    s = f + (q - 1) // f
    r = s + 8 * f
    ok(r % 6 == 3 and gcd(r, f) == 1 and 9 * f < r and q == 1 + f * (r - 9 * f), f"FIELD r at {t}")
    ok(4 <= n <= 9 and len(d) == n and len(lam) == 7 and condition_one(c, d), f"condition (1) at {t}")
    ok(all(x == FV for x in d[:min(n, 5)]), f"d_i = V on the first positions at {t}")
    I, J = field_IJ(c, d, lam)
    if n <= 5:
        ok(all(v[6] == 1 for v in c), f"rows 0..3 use last coordinate 1 at {t}")
    else:
        dvec = d[5]
        flags = tuple(int(dot(field_g(y), [dot(lam[e], y) for e in range(7)]) == 0) for y in FRAYS)
        ok(flags == ROW4_FLAGS and stronger_condition(c[:5]), f"row 4 base at {t}")
        ok(dvec not in U_span() and next(x for x in dvec if x) == 1 and all(x == dvec for x in d[5:]),
           f"Section 4 direction at {t}")
        ok(all(tuple((a - b) % 3 for a, b in zip(ci, dvec)) in FU_SIGNED for ci in c[5:]),
           f"Section 4 appended vectors at {t}")
        dI, dJ = field_corrections(n, dvec)
        I, J = I + dI, J + dJ
    ok((I, J) == (g["I"], g["J"]), f"own formula (2) reproduces the pair at {t}")
    A, B, _ = field_baseline(n)
    ok(s * (A + 16 * (I + J)) + 8 * f * (B + 16 * I) == t and g["order"] % 2 == 1, f"class number at {t}")
    return n


def check_field_dense():
    """Dense FIELD coverage probe.  The packet's per-target search
    (class_witness.middle, which does not use the interval-union code of
    field_cover) proposes vectors; every witness is then verified here."""
    sys.path.insert(0, HERE)
    import class_witness as cw
    rect = rectangles_binary()
    lo, hi = 10 ** 11, 45 * 10 ** 15
    W = 300 if FAST else 2000
    nwin, wlen = (6, 50) if FAST else (30, 300)
    nr = 100 if FAST else 1000
    groups = [("first", range(lo + 1, lo + 2 * W, 2)), ("last", range(hi - 2 * W + 1, hi, 2))]
    for k in range(1, nwin + 1):
        start = (lo * round((hi / lo) ** (k / (nwin + 1)) * 10 ** 6) // 10 ** 6) | 1
        groups.append((f"window {k}", range(start, start + 2 * wlen, 2)))
    rng = random.Random(1951)
    groups.append(("random", [loguniform_odd(rng, lo, hi) for _ in range(nr)]))
    by_n = {}
    total = 0
    for _, ts in groups:
        for t in ts:
            ok(lo < t < hi and t % 2 == 1, "target in FIELD range")
            n = verify_field_witness(t, cw.middle(t, rect))
            by_n[n] = by_n.get(n, 0) + 1
            total += 1
    report(f"FIELD dense probe: {total} targets verified (all {W} odd t at each end of [1e11, 45e15], "
           f"{nwin} windows of {wlen} consecutive odd t at log-spaced points, {nr} random); "
           f"lengths n: {dict(sorted(by_n.items()))}; each witness re-checked by condition (1), "
           f"the Section 3/4 shape, own formula (2) and corrections, own baseline and auxiliary prime")


SECTIONS["rectangles"] = lambda: check_rectangles_sample()
SECTIONS["fielddense"] = lambda: check_field_dense()
DEFAULT.insert(DEFAULT.index("witnesses"), "rectangles")
DEFAULT.append("fielddense")


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    main()
