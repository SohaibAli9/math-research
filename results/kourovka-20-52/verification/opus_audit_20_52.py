#!/usr/bin/env python3
"""Fresh-context referee audit of the claimed exclusion |G|-k(G)=2^18 (Kourovka 20.52).

Written from the mathematics in PROOF.md sections 1-6 and SOLVABILITY.md.
Nothing is imported from verify.py, replay.py or compare.py, and none of
their code was copied. Standard library only; one thread; small memory.

    python3 verification/opus_audit_20_52.py
    python3 verification/opus_audit_20_52.py --gap GAPCMD [--gap-small 1999]

GAPCMD is any command that runs a GAP 4 script given as its last argument
with the SmallGrp package available (for instance a wrapper that calls
"gap -q"). The GAP part is an independent control on actual groups:
complete enumerations at the residual orders 263169 and 263655 (after the
hand-checked reduction to a normal Sylow subgroup), soundness tests of the
sieve sets on all small odd orders, and the POWERS.md witnesses j=34, 64.
"""
import argparse
import hashlib
import json
import os
import subprocess
import sys
import tempfile
import time
from functools import lru_cache
from math import gcd

D = 1 << 18
TOP = 27 * D // 16
RESIDUALS = [263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475]
# SHA256 printed by the authors' compare.py on this machine (cross-reference only).
AUTHOR_DIGEST = '2d50e080a23afe0074f4c8312154b2d38743faae9698f5f4bb9c60e3865164eb'

PASSES = []


def check(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + str(msg))


def ok(msg):
    PASSES.append(msg)
    print('PASS', msg, flush=True)


# --------------------------------------------------------------------------
# Elementary arithmetic
# --------------------------------------------------------------------------

@lru_cache(maxsize=None)
def fac(n):
    """Factorization of an odd n >= 1 as a tuple of (prime, exponent), increasing."""
    check(n >= 1 and n % 2 == 1, ('fac', n))
    out, m, p = [], n, 3
    while p * p <= m:
        if m % p == 0:
            e = 0
            while m % p == 0:
                m //= p
                e += 1
            out.append((p, e))
        p += 2
    if m > 1:
        out.append((m, 1))
    return tuple(out)


@lru_cache(maxsize=None)
def divs(n):
    ds = [1]
    for p, e in fac(n):
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return tuple(sorted(ds))


def vp(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def ordmod(q, p):
    """Multiplicative order of q modulo the prime p (p does not divide q)."""
    x, o = q % p, 1
    while x != 1:
        x = x * q % p
        o += 1
    return o


def nab(t, p):
    """floor(t(p^2+p-1)/p^3): class number bound for nonabelian order t, least prime p."""
    return t * (p * p + p - 1) // p ** 3


@lru_cache(maxsize=None)
def arrow_data(t):
    """Triples (p, q, v) with v = q^ord_p(q) dividing t.

    v is the order of a nontrivial irreducible F_q C_p module, so it is the
    only size a section V x| C_p can have; it is also the weakest case of (2).
    """
    out = []
    f = fac(t)
    for p, _ in f:
        for q, e in f:
            if p != q:
                o = ordmod(q, p)
                if o <= e:
                    out.append((p, q, q ** o))
    return tuple(out)


def arrows(t, a):
    """Arrows p->q of PROOF.md (2) for order t and commuting bound a/t."""
    return {(p, q) for p, q, v in arrow_data(t) if a * p * p * v <= t * (v + p * p - 1)}


@lru_cache(maxsize=None)
def arrow_cap(t):
    """Largest a for which arrows(t, a) is nonempty (-1 if never)."""
    best = -1
    for p, q, v in arrow_data(t):
        best = max(best, t * (v + p * p - 1) // (p * p * v))
    return best


def first_odd(b, r):
    """Least f >= 1 with f odd and f = b mod r (r odd)."""
    f = b % r
    if f % 2 == 0:
        f += r
    return f


# --------------------------------------------------------------------------
# The sieve of PROOF.md section 4, re-implemented from its specification.
# Options give variants: 'intersect' uses every forced small Sylow prime in
# V(t) (stronger, still valid); 'coprime=False' drops the fixed-subgroup
# refinement in L (weaker); 'lifts=False' replaces every L(h,d,c) by V(h).
# --------------------------------------------------------------------------

class Spec:
    def __init__(self, intersect=False, coprime=True, lifts=True):
        self.intersect, self.coprime, self.lifts = intersect, coprime, lifts
        self.cV, self.cS, self.cL = {}, {}, {}

    def V(self, t):
        if t in self.cV:
            return self.cV[t]
        if t == 1:
            res = frozenset([1])
        else:
            f = fac(t)
            sources = {p for p, q in arrows(t, 0)}
            small = [p for p, e in f if e <= 2 and p not in sources]
            if small:
                if self.intersect:
                    res = None
                    for p in small:
                        res = self.S(t, p) if res is None else res & self.S(t, p)
                else:
                    res = self.S(t, max(small))
            else:
                cands = range(t % 16, nab(t, f[0][0]) + 1, 16)
                if len(f) == 1:
                    res = frozenset([t, *cands])
                else:
                    prods = {1}
                    for p, e in f:
                        prods = {x * y for x in prods for y in self.V(p ** e)}
                    cap = arrow_cap(t)
                    res = frozenset(prods | {a for a in cands if a <= cap})
        self.cV[t] = res
        return res

    def L(self, h, d, c):
        key = (h, d, c)
        if key in self.cL:
            return self.cL[key]
        if d == 1:
            res = frozenset([c])
        elif not self.lifts:
            res = self.V(h)
        else:
            cur = set(self.V(h))
            for r, _ in fac(d):
                t = h // r
                below = self.L(t, d // r, c)
                allowed = None
                if self.coprime and t % r:
                    allowed = set()
                    for u in divs(t):
                        if (t - u) % r == 0:
                            allowed |= self.V(u)
                step = set()
                for b in below:
                    f = first_odd(b, r)
                    while f <= b:
                        if allowed is None or f in allowed:
                            step.add((b + (r * r - 1) * f) // r)
                        f += 2 * r
                cur &= step
                if not cur:
                    break
            res = frozenset(cur)
        self.cL[key] = res
        return res

    def one_rows(self, h, x):
        """(k, d, w, a) from (7): abelian normal Hall subgroup of order x."""
        for d in divs(gcd(h, x - 1)):
            for a in self.V(h // d):
                for w in self.L(h, d, a):
                    yield w + (x - 1) // d * a, d, w, a

    def two_rows(self, h, x, y):
        """(k, d, e, z, w, a, b, c) from (8)."""
        for d in divs(gcd(h, x - 1)):
            for e in divs(gcd(h, y - 1)):
                if x == y and d > e:
                    continue
                for z in divs(gcd(h, d * e)):
                    if z % d or z % e:
                        continue
                    for c in self.V(h // z):
                        As = self.L(h // d, z // d, c)
                        Bs = self.L(h // e, z // e, c)
                        if not As or not Bs:
                            continue
                        for a in As:
                            Wa = self.L(h, d, a)
                            for b in Bs:
                                for w in Wa & self.L(h, e, b):
                                    k = (w + (x - 1) // d * a + (y - 1) // e * b
                                         + (x - 1) * (y - 1) // z * c)
                                    yield k, d, e, z, w, a, b, c

    def S(self, t, p):
        key = (t, p)
        if key in self.cS:
            return self.cS[key]
        e = vp(t, p)
        check(e in (1, 2), ('S', t, p))
        x = p ** e
        h = t // x
        vals = {row[0] for row in self.one_rows(h, x)}
        if e == 2:
            vals |= {row[0] for row in self.two_rows(h, p, p)}
        res = frozenset(vals)
        self.cS[key] = res
        return res

    def row_in_two(self, h, x, y, row):
        """Is an actual (d,e,z,w,a,b,c) inside the sieve's row superset for (8)?"""
        d, e, z, w, a, b, c = row
        if (x - 1) % d or (y - 1) % e or h % z or z % d or z % e or (d * e) % z:
            return False
        return (c in self.V(h // z) and a in self.L(h // d, z // d, c)
                and b in self.L(h // e, z // e, c)
                and w in self.L(h, d, a) and w in self.L(h, e, b))

    def row_in_one(self, h, x, row):
        d, w, a = row
        if (x - 1) % d or h % d:
            return False
        return a in self.V(h // d) and w in self.L(h, d, a)

    def sieve(self):
        orders = [n for n in range(D + 1, TOP + 1) if n % 6 == 3]
        after, survivors = 0, []
        digest = hashlib.sha256()
        for n in orders:
            k = n - D
            check(gcd(n, k) == 1 and k <= nab(n, 3), ('range', n))
            f = fac(n)
            graph = arrows(n, k)
            src = {p for p, q in graph}
            touched = src | {q for p, q in graph}
            iso = [p for p, e in f if p not in touched and (e < 3 or k > nab(n, p))]
            if iso:
                reason = 'isolated %d' % min(iso)
            else:
                after += 1
                fails = [p for p, e in f if e <= 2 and p not in src and k not in self.S(n, p)]
                reason = ('Sylow %d' % min(fails)) if fails else 'residual'
                if not fails:
                    survivors.append(n)
            digest.update(('%d %s\n' % (n, reason)).encode('ascii'))
        return len(orders), after, survivors, digest.hexdigest()


# --------------------------------------------------------------------------
# Part A: the sieve and its variants
# --------------------------------------------------------------------------

def part_sieve():
    t0 = time.time()
    spec = Spec()
    total, after, surv, dig = spec.sieve()
    check(total == 30037 and after == 1727 and surv == RESIDUALS, (total, after, surv))
    ok('independent sieve: %d orders, %d after isolated-prime test, survivors %s (%.1fs)'
       % (total, after, surv, time.time() - t0))
    check(dig == AUTHOR_DIGEST, ('digest', dig))
    ok('per-order exclusion reasons agree with compare.py digest %s...' % dig[:16])
    # Re-derive the Section 1 range from first principles.
    lo = min(n for n in range(D + 1, D + 7) if n % 6 == 3)
    hi = max(n for n in range(TOP - 6, TOP + 1) if n % 6 == 3)
    check((lo, hi) == (262149, 442365) and all(16 * n > 27 * D for n in [TOP + 1]), (lo, hi))
    ok('Section 1 range: first order 262149, last 442365; k <= 11n/27 iff n <= 442368')

    v1 = Spec(intersect=True).sieve()
    check(v1[2] == RESIDUALS, ('intersect', v1[2]))
    ok('variant using every forced small Sylow in V(t): same 8 survivors')
    return spec


def part_variants():
    t0 = time.time()
    v2 = Spec(coprime=False).sieve()
    check(set(RESIDUALS) <= set(v2[2]), 'weaker variant lost a residual')
    ok('variant without the coprime fixed-subgroup refinement in L: %d survivors %s (%.0fs)'
       % (len(v2[2]), v2[2], time.time() - t0))


# --------------------------------------------------------------------------
# Part B: the residual rows and the hand arguments of sections 5 and 6,
# encoded independently as executable tests.
# --------------------------------------------------------------------------

def c9(b, w):
    """(f, g) in (9): 9w = b+8f+72g, 1<=g<=f<=b odd, 9 | b-f, 3 | f-g."""
    out = []
    for f in range(1, b + 1, 2):
        if (b - f) % 9:
            continue
        rest = 9 * w - b - 8 * f
        if rest <= 0 or rest % 72:
            continue
        g = rest // 72
        if g <= f and g % 2 and (f - g) % 3 == 0:
            out.append((f, g))
    return out


def gl_part(q, j, r):
    """r-part of |GL_j(q)| for a prime r different from q."""
    m = 1
    for i in range(1, j + 1):
        m *= q ** i - 1
    return r ** vp(m, r)


def fixed_orders(t, r):
    """Possible orders of the fixed subgroup of a nontrivial automorphism of order r."""
    return {u for u in divs(t) if u < t and (t - u) % r == 0}


def part_residuals(spec):
    # ---- 263169 = 3^6 19^2, k = 1025
    n, k = 263169, 263169 - D
    check(fac(n) == ((3, 6), (19, 2)) and k == 1025, n)
    check([u for u in divs(729) if u % 19 == 1] == [1], 'n_19')
    check(arrows(n, k) == {(3, 19)}, arrows(n, k))
    one = [r for r in spec.one_rows(729, 361) if r[0] == k]
    two = sorted(r[1:] for r in spec.two_rows(729, 19, 19) if r[0] == k)
    paper = sorted([(3, 9, 9, 73, 51, 17, 17), (3, 9, 27, 73, 99, 17, 27),
                    (3, 9, 27, 233, 99, 33, 11), (3, 9, 27, 41, 83, 81, 27),
                    (3, 9, 27, 41, 99, 33, 27), (3, 9, 27, 137, 67, 81, 27),
                    (3, 9, 27, 137, 83, 33, 27)])
    check(one == [] and two == paper, (one, two))
    ok('263169: (7) with x=361 gives no row; (8) with x=y=19 gives exactly the 7 rows of 5.1')
    killed = {}
    for row in two:
        d, e, z, w, a, b, c = row
        why = None
        if e == 9 and not c9(b, w):
            why = 'P1'          # (9) on H/B has no solution
        elif d == 3 and (3 * w - a) // 8 < z // d:
            why = 'P2'          # Brauer: z/d inflated A/C characters are invariant
        elif c == 729 // z and z // d == 9:
            sols = [(f, g) for f, g in c9(c, a) if not (c // g == 3 and f != c)]
            if not sols:
                why = 'P3'      # sigma^3 = 1 on abelian C when |(sigma-1)C| = 3
        killed[row] = why
    check(all(killed.values()), killed)
    expect = {73: 'P1', 233: 'P1', 41: 'P2', 137: 'P3'}
    check(all(killed[r] == expect[r[3]] for r in paper), killed)
    check(c9(17, 73) == [] and c9(33, 233) == [] and c9(27, 67) == [] and c9(27, 83) == [(9, 9)],
          'c9 values')
    ok('263169: rows 1-3 die by (9), rows 4-5 by the Brauer count (f=5,3 < 9), rows 6-7 by the C_9 argument')

    # ---- 263655 = 3^5 5 7 31 and 269325 = 3^4 5^2 7 19 (joint use of two normal Sylows)
    n, k = 263655, 263655 - D
    check(fac(n) == ((3, 5), (5, 1), (7, 1), (31, 1)), n)
    src0 = {p for p, q in arrows(n, 0)}
    check(7 not in src0 and 31 not in src0, 'normal 7, 31 for every group of this order')
    rows = sorted(r[1:] for r in spec.two_rows(1215, 7, 31) if r[0] == k)
    check(rows == [(3, 3, 9, 31, 85, 21, 55)], rows)
    check(arrows(135, 0) == set() and (3 * 21 - 55) // 8 == 1 < 5 and (5 - 1) % 3 != 0, 'row 263655')
    ok('263655: single (8) row (3,3,9,31,85,21,55); C of order 135 nilpotent, >=5 fixed classes vs (4) giving 1')

    n, k = 269325, 269325 - D
    check(fac(n) == ((3, 4), (5, 2), (7, 1), (19, 1)), n)
    src0 = {p for p, q in arrows(n, 0)}
    check(7 not in src0 and 19 not in src0, 'normal 7, 19')
    rows = sorted(r[1:] for r in spec.two_rows(2025, 7, 19) if r[0] == k)
    check(rows == [(3, 3, 9, 233, 99, 675, 225)], rows)
    check(675 == 2025 // 3 and 225 == 2025 // 9, 'B, C abelian')
    check((3 * 99 - 225) // 8 == 9 and (3 * 233 - 675) // 8 == 3, 'fixed counts 269325')
    ok('269325: single (8) row; a generator of A/C=H/B fixes 9 points of C but only 3 of B')

    # ---- 266625 = 3^3 5^3 79
    n, k = 266625, 266625 - D
    check(fac(n) == ((3, 3), (5, 3), (79, 1)) and 79 not in {p for p, q in arrows(n, k)}, n)
    rows = sorted(r[1:] for r in spec.one_rows(3375, 79) if r[0] == k)
    check(rows == [(3, 191, 165)], rows)
    check([u for u in divs(27) if u % 5 == 1] == [1], 'n_5 at 3375')
    check(gl_part(5, 3, 3) == 3 and gl_part(5, 2, 3) == 3 and gl_part(5, 1, 3) == 1, 'GL 3-parts')
    check(fixed_orders(125, 3) == {5}, 'fixed in S')
    kH = {s * t for s in (29, 125) for t in (11, 27)}
    kH |= {5 * t + (s - 5) * 9 // 3 for s in (29, 125) for t in (11, 27)}
    check(191 not in kH, kH)
    ok('266625: (7) row (3,191,165); every group of order 3375 has k in %s, not 191' % sorted(kH))

    # ---- 268119 = 3^2 31^3
    n, k = 268119, 268119 - D
    check(fac(n) == ((3, 2), (31, 3)) and arrows(n, k) == {(3, 31)}, n)
    kP = {0, (31 ** 2 + 30) % 31}
    N9 = {8 * a + 72 * b for a in (0, 1) for b in (0, 1)}
    N33 = {8 * a + 48 * b for a in range(5) for b in (0, 1)}
    reach = {(x + y) % 31 for x in kP for y in N9 | N33}
    check((9 * k) % 31 == 21 and 21 not in reach, reach)
    ok('268119: (5) modulo 31 leaves %s, never 9k = 21' % sorted(reach))

    # ---- 299475 = 3^2 5^2 11^3
    n, k = 299475, 299475 - D
    check(fac(n) == ((3, 2), (5, 2), (11, 3)) and arrows(n, k) == {(3, 5), (5, 11)}, n)
    check(k > nab(n, 11) and (5, 3) not in arrows(225, 0) and gl_part(5, 2, 3) == 3, n)
    ok('299475: P abelian (k > B(n,11)), T trivial on P, kernel of T on S central and off G\'')

    # ---- 264627 = 3^7 11^2
    n, k = 264627, 264627 - D
    check(fac(n) == ((3, 7), (11, 2)) and arrows(n, k) == {(3, 11), (11, 3)}, n)
    check(gl_part(11, 2, 3) == 3 and fixed_orders(121, 3) == {1}, '264627 normal S')
    bs = [b for b in range(1, 730) if 121 * b <= 3 * k and k <= 43 * b]
    check(bs == [58, 59, 60, 61] and all(b % 16 != 729 % 16 for b in bs), bs)
    check([u for u in divs(11) if u % 3 == 1] == [1], 'n_3 in G/O_11')
    check(gl_part(3, 7, 11) == 121 and (3 ** 5 - 1) % 121 == 0 and ordmod(11, 3) == 2, 'GL_7(3)')
    check(fixed_orders(3 ** 7, 11) == {9} and 3 ** 7 + (121 ** 2 - 1) * 9 < 121 * k, 'bound')
    ok('264627: normal S forces k(K) in 58..61 (not 9 mod 16); otherwise S=C_121 on T and (5) bound fails')

    # ---- 273375 = 3^7 5^3
    n, k = 273375, 273375 - D
    check(fac(n) == ((3, 7), (5, 3)) and arrows(n, k) == {(3, 5), (5, 3)}, n)
    check(k % 29 and k % 125, 'trivial action')
    check(5 * 2187 + 8 * 729 == 16767 != k and 5 * nab(2187, 3) + 8 * 729 == 10287 < k and k % 5 == 1,
          'normal S')
    check(gl_part(3, 7, 5) == 5 and fixed_orders(3 ** 7, 5) == {27}, 'GL_7(3) 5-part')
    check(all((5 * t + (s - 5) * f) % 5 != 1 for s in (29, 125) for f in (11, 27) for t in [0]), 'T normal')
    check(fixed_orders(25, 3) == {1} and fixed_orders(729, 5) == {9}, 'fixed orders 273375')
    check([u for u in divs(5) if u % 3 == 1] == [1] and [u for u in divs(3) if u % 5 == 1] == [1], 'Sylow')
    check(729 * 25 + 8 * 729 + 24 * 9 * 25 + 192 * 9 == 31185 < 15 * k, 'final bound')
    ok('273375: all three configurations fail (mod 5, the 10287/16767 bounds, and 15k <= 31185)')


# --------------------------------------------------------------------------
# Part C: SOLVABILITY.md, enumerated again from its two necessary conditions
# --------------------------------------------------------------------------

def part_solvability():
    cands = []
    for r in range(3, TOP + 1, 2):
        f = fac(r)
        if len(f) < 3:
            continue
        q = f[-1][0]
        good = True
        for p, a in f:
            if a > 2:
                continue
            rest = r // p ** a
            aut = 1
            for i in range(1, a + 1):
                aut *= p ** i - 1
            if not any(d >= q and d % p == 1 and gcd(rest // d, aut) > 1 for d in divs(rest)):
                good = False
                break
        if good:
            cands.append((r, q))
    pairs = []
    for r, q in cands:
        c = max(15, q)
        for n in range(r, TOP + 1, 2 * r):
            if n > D and n % 3 == 0 and (n - D) * r * c <= n * (r + c - 1):
                pairs.append((r, n // r))
    check(len(cands) == 101, len(cands))
    check(pairs == [(4725, 57), (4725, 59), (7371, 37), (7425, 37), (14175, 19)], pairs)
    for r, p in pairs[1:]:
        n = r * p
        k = n - D
        fx = fixed_orders_any(r, p)
        check(fac(p) == ((p, 1),) and r % p and max(fx, default=0) <= 99, (r, p, fx))
        check(p * k > r + 99 * (p * p - 1), (r, p))
    h, n = 14175, 269325
    k = n - D
    check([u for u in divs(h) if u % 19 == 1] == [1, h], 'n_19 options')
    check(18 + 1 + (h - 1) // 3 < k and 9 * (1 + (4725 - 1) // 15) < k, '(4725,57)')
    ok('SOLVABILITY: 101 candidate simple orders, the same 5 pairs, and every pair excluded')


def fixed_orders_any(t, r):
    return {u for u in divs(t) if u < t and (t - u) % r == 0}


# --------------------------------------------------------------------------
# Part D: minimality witnesses for j = 0..13 (PROOF.md section 7)
# --------------------------------------------------------------------------

def part_minimality():
    for j in range(14):
        target = 16 << j
        if j == 6:
            # (F_3^2 x C_43) x| C_3, matrix [[0,-1],[1,-1]] fixes 3 vectors; 43 = 1 mod 3.
            M = ((0, -1), (1, -1))
            fixed = sum(1 for x in range(3) for y in range(3)
                        if ((M[0][0] * x + M[0][1] * y) % 3, (M[1][0] * x + M[1][1] * y) % 3) == (x, y))
            check(fixed == 3 and 42 % 3 == 0, 'j=6 action')
            Y = 9 * 43
            n, k = 3 * Y, (Y + 8 * fixed) // 3
        elif j == 8:
            n, k = 21 * 201, (3 + 6 // 3) * (3 + 66 // 3)
        elif j == 10:
            n, k = 81 * 205, ((27 + 8 * 3) // 3) * (5 + 40 // 5)
        else:
            x = 1 + 6 * (1 << j)
            check(all((p ** e - 1) % 3 == 0 for p, e in fac(x)), (j, x, fac(x)))
            n, k = 3 * x, 3 + (x - 1) // 3
        check(n % 2 == 1 and n - k == target, (j, n, k))
    ok('minimality: odd-order nonabelian witnesses for every 2^j, j=0..13 (so m=16384 is the least gap)')
    # Section 7.1 table: primes 2 mod 3 to exponent exactly one.
    for j, p1, p3 in ((14, 5, 11), (34, 5, 11), (64, 29, 11)):
        for X, p in ((1 + 3 * 2 ** (j + 1), p1), (1 + 2 ** (j + 1), p3)):
            check(p % 3 == 2 and X % p == 0 and X % (p * p), (j, X, p))
    ok('section 7.1 index-three obstruction table for j=14,34,64')


# --------------------------------------------------------------------------
# Part E: POWERS.md witnesses j=34 and j=64 (arithmetic of the fiber products)
# --------------------------------------------------------------------------

POWER_CASES = {
    34: dict(profile=(123, 121, 41, 51), UV=(1202, 191), f2=3, t2=33),
    64: dict(profile=(75, 73, 121, 51), UV=(9484628, 22956613), f2=3, t2=81),
}


def part_powers():
    out = {}
    for j, data in POWER_CASES.items():
        w, a, b, c = data['profile']
        U, V = data['UV']
        x = U * U + 3 * V * V
        check(gcd(x, 6) == 1 and x > 1, (j, x))
        f2, t2 = data['f2'], data['t2']
        z2 = (t2 - f2) // 3
        kF = f2 * w + z2 * b            # matched second quotient: order 3^11
        kF1 = f2 * a + z2 * c           # its kernel of phi_1: order 3^10
        order = 2187 * 81 * x
        classes = kF + kF1 * (x - 1) // 3   # first factor Y x| C_3, f1 = 1
        check(order - classes == 1 << (j + 4), (j, order, classes))
        out[j] = (kF, kF1, x)
    check(out[34][:2] == (779, 873) and out[64][:2] == (3371, 1545), out)
    ok('POWERS j=34, 64: formula (1) gives differences 2^38 and 2^68 from the stated profiles')
    return out


# --------------------------------------------------------------------------
# Part E2: LOW.md certificates (the 27 rows), re-derived arithmetically.
# The table below is data transcribed from low_multipliers.py; the checks
# are written independently. GAP (optional) re-verifies each base profile.
# --------------------------------------------------------------------------

LOW_CYCLIC = {3: (5, 163841), 5: (9, 147457), 7: (3, 688129), 16: (3, 524289),
              19: (3, 622593), 23: (3, 2260993), 31: (3, 3047425), 43: (3, 1409025),
              47: (3, 4620289), 61: (3, 1998849), 64: (3, 2097153), 67: (3, 6586369),
              79: (3, 7766017), 83: (3, 8159233), 89: (3, 8749057), 97: (3, 9535489)}
LOW_EXTENDED = {4: ((243, 83, 33, 33, 27), 337, 13), 11: ((1701, 149, 55, 55, 29), 81, 7),
                13: ((225, 33, 11, 11, 25), 313, 49), 17: ((81, 17, 11), 19209, 0),
                29: ((9, 9, 3, 3, 1), 813, 117), 37: ((2187, 155, 105, 105, 99), 91, 49),
                41: ((9, 9, 3, 3, 1), 1213, 997), 53: ((63, 15, 5, 5, 7), 11761, 19),
                59: ((81, 17, 11, 27, 9), 27751, 7), 71: ((81, 17, 11, 27, 9), 139, 1675),
                73: ((9, 9, 3, 3, 1), 3037, 709)}


def low_module(x, d):
    """Abelian module with a C_d action free off its fixed part: returns (order, fixed points).

    Fields of order p^a with d | p^a - 1 carry a scalar of order d; for d = 3 the
    3-part 3^b is replaced by Z[w]/(1-w)^(b+1), of order 3^(b+1) with 3 fixed points.
    """
    f = 1
    for p, a in fac(x):
        if p == 3 and d == 3:
            f = 3
        else:
            check((p ** a - 1) % d == 0, ('LOW module', x, d, p, a))
    return f * x, f


def part_low():
    for r, (d, x) in LOW_CYCLIC.items():
        m, f = low_module(x, d)
        n = d * m
        k = (m + (d * d - 1) * f) // d     # (4) with the abelian kernel of order m
        check((m + (d * d - 1) * f) % d == 0 and n - k == r << 18, ('LOW cyclic', r, n, k))
    for r, (prof, x, y) in LOW_EXTENDED.items():
        h, w, a = prof[:3]
        m1, f = low_module(x, 3)
        z = f * (x - 1) // 3
        if y:
            b, c = prof[3:]
            m2, g = low_module(y, 3)
            v = g * (y - 1) // 3
        else:
            check(len(prof) == 3, prof)
            m2, g, v, b, c = 1, 1, 0, 0, 0
        n = h * m1 * m2
        k = f * g * w + z * g * a + v * f * b + z * v * c
        check(n % 2 and n - k == r << 18, ('LOW extended', r, n, k))
    primes = {p for p in range(3, 101, 2) if fac(p) == ((p, 1),)}
    check(set(LOW_CYCLIC) | set(LOW_EXTENDED) == primes | {4, 16, 64}, 'LOW coverage')
    check(not set(LOW_CYCLIC) & set(LOW_EXTENDED), 'LOW overlap')
    ok('LOW.md: all 27 certificates give deficiency 2^18 r for the 24 odd primes r < 101 and r = 4, 16, 64')


# --------------------------------------------------------------------------
# Part F: GAP controls
# --------------------------------------------------------------------------

GAP_COMMON = r'''
LoadPackage("smallgrp");;
SizeScreen([4096, 24]);;
SetPrintFormattingStatus("*stdout*", false);;
# Kernels of surjections of the abelianisation onto Z/d, one per kernel.
PPKernels := function(hom, A, gens, ords, d, p)
  local C, choices, t, j, first, res;
  C := CyclicGroup(IsPcGroup, d);
  choices := List(ords, o -> Filtered([0..d-1], c -> (o*c) mod d = 0));
  res := [];
  for t in IteratorOfCartesianProduct(choices) do
    first := First(t, c -> c mod p <> 0);
    if first = fail or first <> 1 then continue; fi;
    Add(res, PreImagesSet(hom, Kernel(GroupHomomorphismByImagesNC(A, C, gens,
         List(t, c -> C.1^c)))));
  od;
  return res;
end;;
CycKernels := function(G, dlist)
  local hom, A, gens, ords, res, d, f, parts, combo, K, cache, pp;
  hom := NaturalHomomorphismByNormalSubgroupNC(G, DerivedSubgroup(G));
  A := ImagesSource(hom);
  res := [];
  cache := rec();
  if Size(A) > 1 then
    gens := IndependentGeneratorsOfAbelianGroup(A);
    ords := List(gens, Order);
  fi;
  for d in dlist do
    if d = 1 then Add(res, [1, G, NrConjugacyClasses(G)]); continue; fi;
    if Size(A) = 1 or Exponent(A) mod d <> 0 then continue; fi;
    f := Collected(FactorsInt(d));
    parts := [];
    for pp in f do
      if not IsBound(cache.(String(pp[1]^pp[2]))) then
        cache.(String(pp[1]^pp[2])) := PPKernels(hom, A, gens, ords, pp[1]^pp[2], pp[1]);
      fi;
      Add(parts, cache.(String(pp[1]^pp[2])));
    od;
    for combo in IteratorOfCartesianProduct(parts) do
      K := Intersection(combo);
      Add(res, [d, K, NrConjugacyClasses(K)]);
    od;
  od;
  return res;
end;;
'''

GAP_263169 = GAP_COMMON + r'''
# All groups of order 263169 are C x| H with |C|=361 normal and |H|=729.
rows := [];; ones := [];; hits := 0;;
for i in [1..NumberSmallGroups(729)] do
  H := SmallGroup(729, i);
  ks := CycKernels(H, [1, 3, 9]);
  w := ks[1][3];
  for A in ks do
    v := w + 360*A[3]/A[1];
    AddSet(ones, [A[1], w, A[3], v]);
    if v = 1025 then hits := hits + 1; fi;
  od;
  for A in ks do for B in ks do
    if A[1] > B[1] then continue; fi;
    part := w + 18*A[3]/A[1] + 18*B[3]/B[1];
    if part > 1200 then continue; fi;
    C := Intersection(A[2], B[2]);
    z := 729/Size(C);
    c := NrConjugacyClasses(C);
    v := part + 324*c/z;
    if v = 1025 then hits := hits + 1; fi;
    AddSet(rows, [A[1], B[1], z, w, A[3], B[3], c, v]);
  od; od;
od;
Print("[1,", hits, ",", Length(rows), ",", Length(ones), "]\n");
for r in rows do Print("[2,", r, "]\n"); od;
for r in ones do Print("[3,", r, "]\n"); od;
QUIT;
'''

GAP_263655 = GAP_COMMON + r'''
# All groups of order 263655 are C_217 x| H with |H|=1215 (Sylow 7, 31 normal).
rows := [];; hits := 0;;
for i in [1..NumberSmallGroups(1215)] do
  H := SmallGroup(1215, i);
  ks := CycKernels(H, [1, 3, 5, 15]);
  w := ks[1][3];
  for A in Filtered(ks, x -> x[1] in [1, 3]) do for B in ks do
    part := w + 6*A[3]/A[1] + 30*B[3]/B[1];
    if part > 1700 then continue; fi;
    C := Intersection(A[2], B[2]);
    z := 1215/Size(C);
    c := NrConjugacyClasses(C);
    v := part + 180*c/z;
    if v = 1511 then hits := hits + 1; fi;
    AddSet(rows, [A[1], B[1], z, w, A[3], B[3], c, v]);
  od; od;
od;
Print("[1,", hits, ",", Length(rows), "]\n");
for r in rows do Print("[2,", r, "]\n"); od;
QUIT;
'''

GAP_SMALL = GAP_COMMON + r'''
for t in [1, 3 .. LIMIT] do
  if not SmallGroupsAvailable(t) then continue; fi;
  for i in [1..NumberSmallGroups(t)] do
    G := SmallGroup(t, i);
    k := NrConjugacyClasses(G);
    if t = 1 then e := 1; else
      e := Exponent(G/DerivedSubgroup(G)); fi;
    cq := Set(List(CycKernels(G, DivisorsInt(e)), x -> [x[1], x[3]]));
    syl := [];
    for p in Set(Filtered(FactorsInt(t), x -> x > 1)) do
      P := SylowSubgroup(G, p);
      Add(syl, [p, Size(P), IsNormal(G, P), IsAbelian(P), IsSubset(Centre(G), P)]);
    od;
    Print([t, i, k, cq, syl], "\n");
  od;
od;
QUIT;
'''

GAP_POWERS = GAP_COMMON + r'''
Profile := function(H, prof)
  # find distinct index-3 normal A, B with k(H), k(A), k(B), k(A meet B) = prof
  local ks, A, B, C;
  ks := Filtered(CycKernels(H, [1, 3]), x -> x[1] = 3);
  if NrConjugacyClasses(H) <> prof[1] then return fail; fi;
  for A in ks do for B in ks do
    if A[3] = prof[2] and B[3] = prof[3] and A[2] <> B[2] then
      C := Intersection(A[2], B[2]);
      if NrConjugacyClasses(C) = prof[4] then return [A[2], B[2]]; fi;
    fi;
  od; od;
  return fail;
end;;
Rot := function()
  local R, m;
  R := ZmodnZ(9);
  m := [[0,-1,0],[1,-1,0],[0,0,1]] * One(R);
  return Group(m, [[1,0,1],[0,1,0],[0,0,1]]*One(R), [[1,0,0],[0,1,1],[0,0,1]]*One(R));
end;;
Fiber := function(H, A, B, L, VL)
  # fiber product of H -> H/B and L -> L/VL over C_3; returns [k(F), k(F meet A x L)]
  local DP, e1, e2, p1, p2, C, qh, ql, iH, iL, gens, imgs, phi, F, F1, a1, a2;
  DP := DirectProduct(H, L);
  e1 := Embedding(DP, 1); e2 := Embedding(DP, 2);
  p1 := Projection(DP, 1); p2 := Projection(DP, 2);
  qh := NaturalHomomorphismByNormalSubgroupNC(H, B);
  ql := NaturalHomomorphismByNormalSubgroupNC(L, VL);
  C := ImagesSource(qh);
  iL := IsomorphismGroups(ImagesSource(ql), C);
  gens := GeneratorsOfGroup(DP);
  imgs := List(gens, g -> Image(qh, Image(p1, g)) * Image(iL, Image(ql, Image(p2, g)))^-1);
  phi := GroupHomomorphismByImagesNC(DP, C, gens, imgs);
  F := Kernel(phi);
  F1 := Intersection(F, PreImagesSet(p1, A));
  return [Size(F), NrConjugacyClasses(F), Size(F1), NrConjugacyClasses(F1)];
end;;
out := [];;
H := SmallGroup(2187, 7537);; ab := Profile(H, [123, 121, 41, 51]);;
L := SmallGroup(243, 28);;
VL := First(Filtered(CycKernels(L, [3]), x -> x[3] = 33), x -> true);;
Add(out, [34, ab <> fail, NrConjugacyClasses(L), VL <> fail]);
if ab <> fail and VL <> fail then Append(out[1], Fiber(H, ab[1], ab[2], L, VL[2])); fi;
H := SmallGroup(2187, 2261);; ab := Profile(H, [75, 73, 121, 51]);;
L := Image(IsomorphismPcGroup(Rot()));;
VL := First(Filtered(CycKernels(L, [3]), x -> IsAbelian(x[2]) and Exponent(x[2]) = 9), x -> true);;
Add(out, [64, ab <> fail, Size(L), VL <> fail]);
if ab <> fail and VL <> fail then Append(out[2], Fiber(H, ab[1], ab[2], L, VL[2])); fi;
for r in out do Print(r, "\n"); od;
for pr in LOWPROFILES do
  H := SmallGroup(pr[1], pr[2]);
  if Length(pr[3]) = 4 then
    Print([99, pr[1], pr[2], Profile(H, pr[3]) <> fail], "\n");
  else
    Print([99, pr[1], pr[2], NrConjugacyClasses(H) = pr[3][1] and
      ForAny(CycKernels(H, [3]), x -> x[3] = pr[3][2])], "\n");
  fi;
od;
QUIT;
'''


def run_gap(cmd, script, label, timeout=7200):
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, label + '.g')
        with open(path, 'w') as fh:
            fh.write(script)
        t0 = time.time()
        proc = subprocess.run(cmd + [path], capture_output=True, text=True, timeout=timeout)
        lines = [ln for ln in proc.stdout.splitlines() if ln.startswith('[')]
        check(proc.returncode == 0 and lines, (label, proc.returncode, proc.stderr[-2000:]))
        print('  GAP %s: %d lines in %.0fs' % (label, len(lines), time.time() - t0), flush=True)
        return [json.loads(ln) for ln in lines]


def part_gap(cmd, spec, small_limit):
    # 263169: complete enumeration over the 504 groups of order 729.
    data = run_gap(cmd, GAP_263169, 'g263169')
    head = data[0]
    rows = [r[1] for r in data if r[0] == 2]
    ones = [r[1] for r in data if r[0] == 3]
    check(head[1] == 0, ('1025 realized at order 263169!', head))
    S19 = spec.S(263169, 19)
    for d, e, z, w, a, b, c, v in rows:
        check(spec.row_in_two(729, 19, 19, (d, e, z, w, a, b, c)) and v in S19, ('row', d, e, z, w, a, b, c))
    for d, w, a, v in ones:
        check(spec.row_in_one(729, 361, (d, w, a)) and v in S19, ('one', d, w, a))
    near = sorted({r[-1] for r in rows if r[-1] <= 1200} | {r[-1] for r in ones if r[-1] <= 1200})
    lo, hi = max(v for v in near if v < 1025), min(v for v in near if v > 1025)
    ok('GAP 263169: all 504 groups H of order 729, %d (8)-tuples with partial sum <= 1200 and %d '
       '(7)-tuples; 1025 never occurs; every actual tuple lies in the sieve superset; actual class '
       'numbers <= 1200 at order 263169: %s (nearest to 1025: %d, %d)' % (len(rows), len(ones), near, lo, hi))

    data = run_gap(cmd, GAP_263655, 'g263655')
    head = data[0]
    rows = [r[1] for r in data if r[0] == 2]
    check(head[1] == 0, ('1511 realized at order 263655!', head))
    S7, S31 = spec.S(263655, 7), spec.S(263655, 31)
    for d, e, z, w, a, b, c, v in rows:
        check(spec.row_in_two(1215, 7, 31, (d, e, z, w, a, b, c)) and v in S7 and v in S31,
              ('row263655', d, e, z, w, a, b, c, v))
    near = sorted({r[-1] for r in rows if r[-1] <= 1700})
    lo, hi = max(v for v in near if v < 1511), min(v for v in near if v > 1511)
    ok('GAP 263655: all 69 groups H of order 1215, %d tuples with partial sum <= 1700; 1511 never '
       'occurs; all values lie in S(n,7) and S(n,31); actual class numbers <= 1700 at order 263655: '
       '%s (nearest to 1511: %d, %d)' % (len(rows), near, lo, hi))

    ext = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'extensions.json')))
    ids = {tuple(rec[0]): rec[1] for rec in ext['profiles']}
    lows = sorted({prof for prof, x, y in LOW_EXTENDED.values()})
    gl = '[' + ','.join('[%d,%d,%s]' % (p[0], ids[p], list(p[1:])) for p in lows) + ']'
    data = run_gap(cmd, GAP_POWERS.replace('for pr in LOWPROFILES do',
                                           'for pr in %s do' % gl), 'gpowers', timeout=3600)
    lowrows = [r for r in data if r[0] == 99]
    data = [r for r in data if r[0] != 99]
    check(len(lowrows) == len(lows) and all(r[3] is True for r in lowrows), ('LOW profiles', lowrows))
    ok('GAP LOW: the %d base profiles used by LOW.md hold in the named SmallGroups' % len(lows))
    want = part_powers_quiet()
    for row in data:
        j = row[0]
        check(row[1] is True and row[3] is True and len(row) == 8, ('powers', row))
        sizeF, kF, sizeF1, kF1 = row[4:]
        check(sizeF == 3 ** 11 and sizeF1 == 3 ** 10 and (kF, kF1) == want[j][:2], ('powers', row))
    ok('GAP POWERS: SmallGroup(2187,7537) and (2187,2261) have the stated profiles; the matched '
       'groups of order 3^11 have (k, k of kernel) = (779,873) and (3371,1545)')

    script = GAP_SMALL.replace('LIMIT', str(small_limit))
    data = run_gap(cmd, script, 'gsmall', timeout=7200)
    ngroups, orders = 0, set()
    nlift = nsyl = nnon = nab_tests = 0
    for t, i, k, cq, syl in data:
        ngroups += 1
        orders.add(t)
        check(k in spec.V(t), ('V', t, i, k))
        check((t - k) % 16 == 0 and (t % 3 == 0 or (t - k) % 48 == 0), ('Burnside', t, i, k))
        for d, c in cq:
            check(k in spec.L(t, d, c), ('L', t, i, d, c, k))
            nlift += 1
        graph = arrows(t, k)
        src = {p for p, q in graph}
        dst = {q for p, q in graph}
        for p, size, normal, abel, central in syl:
            if not normal:
                check(p in src, ('nonnormal Sylow without outgoing arrow', t, i, p))
                nnon += 1
            if normal and abel and not central:
                check(p in dst, ('abelian noncentral normal Sylow without incoming arrow', t, i, p))
                nab_tests += 1
            if normal and size <= p * p:
                check(k in spec.S(t, p), ('S', t, i, p, k))
                nsyl += 1
    ok('GAP small orders <= %d: %d groups of %d odd orders; k in V(t), %d cyclic-lift, %d '
       'small-Sylow, %d nonnormal-Sylow and %d incoming-arrow tests' %
       (small_limit, ngroups, len(orders), nlift, nsyl, nnon, nab_tests))


def part_powers_quiet():
    out = {}
    for j, data in POWER_CASES.items():
        w, a, b, c = data['profile']
        z2 = (data['t2'] - data['f2']) // 3
        out[j] = (data['f2'] * w + z2 * b, data['f2'] * a + z2 * c)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--gap', help='command that runs a GAP script file (shell-split)')
    ap.add_argument('--gap-small', type=int, default=1999)
    ap.add_argument('--variants', action='store_true', help='also run a weaker sieve variant')
    args = ap.parse_args()
    sys.setrecursionlimit(10000)
    spec = part_sieve()
    if args.variants:
        part_variants()
    part_residuals(spec)
    part_solvability()
    part_minimality()
    part_powers()
    part_low()
    if args.gap:
        part_gap(args.gap.split(), spec, args.gap_small)
    print('ALL %d CHECKS PASSED' % len(PASSES))


if __name__ == '__main__':
    main()
