#!/usr/bin/env python3
"""Reproducible checks for the Erdos 137 (k = 3) sprint.  Standard library only.

    python3 verify.py constants      numerical bound N b^3 < 2^132 from EMW Thm 15.3
    python3 verify.py reduction      2-adic case split and the elementary lemmas, exhaustively for small values
    python3 verify.py direct X       odd N <= X: (N-1)N(N+1) never powerful (independent brute force)
    python3 verify.py crosscheck     lattice hits == brute-force pairs at small heights (needs bench/ files)
    python3 verify.py partition      the K=132 job logs cover the whole parameter space
    python3 verify.py hits           every K=132 hit recomputed, deduplicated, N-1 shown non-powerful;
                                     Pell-orbit pairs planted up to 2^132 must all be hits
    python3 verify.py all [X]        everything above (default X = 10**11)

Exit status is nonzero on any failure.  Assertions must be enabled.
"""
if not __debug__:
    raise RuntimeError("assertions required")
import json
import math
import re
import sys
from fractions import Fraction as Q
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
K_MAIN = 132


# ---------------------------------------------------------------- helpers
def v2(n):
    return (n & -n).bit_length() - 1


def odd_part(n):
    return n >> v2(n)


def small_primes(lim):
    s = bytearray([1]) * (lim + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, isqrt(lim) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(lim + 1) if s[i]]


PR = small_primes(10 ** 6)


def iroot(n, k):
    r = int(round(n ** (1.0 / k))) if n < 2 ** 1000 else 1 << (n.bit_length() // k)
    while r ** k > n:
        r -= 1
    while (r + 1) ** k <= n:
        r += 1
    return r


def powerful_small(z):
    """Exact powerfulness test for z >= 1 using trial division to cbrt(z) (z < 10^18)."""
    c = iroot(z, 3)
    for p in PR:
        if p > c:
            break
        if z % p == 0:
            z //= p
            if z % p:
                return False
            while z % p == 0:
                z //= p
    s = isqrt(z)
    return s * s == z  # cofactor has <= 2 prime factors, all > cbrt


def is_sqfree_odd(b):
    if b % 2 == 0:
        return False
    for p in PR:
        if p * p > b:
            return True
        if b % (p * p) == 0:
            return False
    raise AssertionError("b too large for the prime table")


def miller_rabin(n, bases):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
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


def probable_prime(n):
    return miller_rabin(n, [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53])


def pollard_brent(n):
    if n % 2 == 0:
        return 2
    import random
    rnd = random.Random(n)
    while True:
        y, c, m = rnd.randrange(1, n), rnd.randrange(1, n), 128
        g = r = q = 1
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(abs(x - ys), n)
        if g != n:
            return g


def factor(n, out=None):
    """Full factorisation (probable primes, certified separately)."""
    out = {} if out is None else out
    for p in PR[:2000]:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if probable_prime(m):
            out[m] = out.get(m, 0) + 1
            continue
        s = isqrt(m)
        if s * s == m:
            stack += [s, s]
            continue
        d = pollard_brent(m)
        stack += [d, m // d]
    return out


# ---------------------------------------------------------------- 1. constants
def cmd_constants():
    """EMW Thm 15.3 (A:progression), b = sqrt3 interval, D = 1, N odd: A_0 log W_*(N) < 15.625.
    We show exp(15.625 / A_0) < 2^132, i.e. 15.625 < 132 * log(2) * A_0, with rational bounds."""
    # A_0 = 2 - 2/sqrt3 - 7/(6 sqrt3) = 2 - 19/(6 sqrt3); lower bound needs a lower bound on sqrt3.
    s3_lo = Q(17320508075688772, 10 ** 16)
    assert s3_lo * s3_lo < 3
    A0_lo = 2 - Q(19, 6) / s3_lo
    # check against EMW's stated enclosure 0.17172414756 < A_0 < 0.17172414757
    s3_hi = s3_lo + Q(1, 10 ** 16)
    assert s3_hi * s3_hi > 3
    A0_hi = 2 - Q(19, 6) / s3_hi
    assert Q("0.17172414756") < A0_lo <= A0_hi < Q("0.17172414757")
    # log 2 lower bound: log 2 = 2 atanh(1/3) = 2 sum_{k odd} (1/3)^k / k  (positive terms)
    ln2_lo = 2 * sum(Q(1, 3) ** k / k for k in range(1, 60, 2))
    assert Q("0.6931471805") < ln2_lo < Q("0.6931471806")
    lhs, rhs = Q("15.625"), 132 * ln2_lo * A0_lo
    assert lhs < rhs
    print("A_0 in [%.16f, %.16f] within (0.17172414756, 0.17172414757); 132*log2*A_0 > %.6f > 15.625"
          % (A0_lo, A0_hi, float(rhs)))
    # exponent actually obtained: 15.625 / (A_0 log 2) < 131.28
    assert Q("15.625") < Q("131.28") * ln2_lo * A0_lo
    print("hence W_*(N) < 2^131.28 < 2^132 for odd N with N^3 - N powerful")
    # sixth-root range of b and the a-ranges used by run.py
    assert (2 ** 22) ** 6 == 2 ** 132
    print("b <= 2^22 = %d (b^6 <= N b^3 <= 2^132)" % 2 ** 22)
    # Theorem 1.2(ii) cross-check: N < 2345^(1/chi), chi = 5/3 - sqrt(5/2)
    chi = 5 / 3 - math.sqrt(2.5)
    print("for comparison, EMW Thm 1.2(ii) alone gives N < 2345^(1/chi) = 10^%.3f = 2^%.3f"
          % (math.log10(2345) / chi, math.log2(2345) / chi))
    print("constants: OK")


# ---------------------------------------------------------------- 2. reduction
def cmd_reduction():
    # (a) even N: N-1, N, N+1 pairwise coprime; product powerful <=> each powerful.
    for N in range(2, 20001, 2):
        assert gcd(N - 1, N) == gcd(N, N + 1) == gcd(N - 1, N + 1) == 1
    # (b) odd N: product powerful <=> N, odd(N-1), odd(N+1) powerful; checked exhaustively on a range
    def powerful_exact(z):
        f = factor(z)
        return all(e >= 2 for e in f.values())
    for N in range(3, 200001, 2):
        lhs = powerful_exact((N - 1) * N * (N + 1))
        rhs = powerful_exact(N) and powerful_exact(odd_part(N - 1)) and powerful_exact(odd_part(N + 1))
        assert lhs == rhs, N
        assert not lhs, N  # and no solutions in this range
    # (c) the 2-adic split by b mod 8 for N = b h^2, b odd squarefree, h odd
    for b in range(1, 400, 2):
        if not is_sqfree_odd(b):
            continue
        for h in range(1, 400, 2):
            N = b * h * h
            if N < 3:
                continue
            e, f = v2(N + 1), v2(N - 1)
            if b % 4 == 1:
                assert e == 1 and f >= 2
            elif b % 8 == 3:
                assert e == 2 and f == 1
            else:
                assert e >= 3 and f == 1
    # (d) N = b h^2 with b | h is exactly the odd powerful numbers (b = product of primes of odd exponent)
    for N in range(1, 300001, 2):
        f = factor(N)
        pw = all(e >= 2 for e in f.values())
        b = 1
        for p, e in f.items():
            if e % 2:
                b *= p
        h2 = N // b
        h = isqrt(h2)
        assert h * h == h2
        assert pw == (h % b == 0), N
    print("reduction: OK (even/odd split, 2-adic table, N = b h^2 parametrisation)")


# ---------------------------------------------------------------- 3. direct
def cmd_direct(X):
    """Every odd powerful N <= X: show an odd prime dividing (N-1)(N+1) exactly once."""
    count = 0
    b = 1
    while b ** 3 <= X:
        if is_sqfree_odd(b):
            h = b
            while b * h * h <= X:
                N = b * h * h
                if N >= 3:
                    count += 1
                    assert not (powerful_small(odd_part(N - 1)) and powerful_small(odd_part(N + 1))), N
                h += 2 * b
        b += 2
    print("direct: all %d odd powerful N in [3, %d] fail (no solution); even N handled by EMW Thm 1.1" % (count, X))


# ---------------------------------------------------------------- 4. crosscheck
HIT_RE = re.compile(r"^hit (S1|S2a|S2b) b=(\d+) a=(\d+) B=(-?\d+) c=(\d+) r=([23]) m=(\d+) q=(\d+) f=(-?1) N=(\d+)$")
KAPPA = {"S1": 2, "S2a": 4, "S2b": 8}


def parse_hit(line):
    m = HIT_RE.match(line.strip())
    assert m, line
    mode, b, a, B, c, r, mm, q, f, N = m.groups()
    b, a, B, c, r, mm, q, f, N = map(int, (b, a, B, c, r, mm, q, f, N))
    return dict(mode=mode, b=b, a=a, B=B, c=c, r=r, m=mm, q=q, f=f, N=N)


def recheck_hit(h, K):
    """Recompute N from the printed norms and re-test every condition of a hit."""
    mode, b, r, m, q, N = h["mode"], h["b"], h["r"], h["m"], h["q"], h["N"]
    M = m ** (5 - r) * q ** r
    assert N == KAPPA[mode] * M - 1
    assert N >= 3 and N % 2 == 1 and N % b ** 3 == 0
    assert N * b ** 3 <= 2 ** K  # search bound: kappa*M <= floor(2^K/b^3)+1
    assert is_sqfree_odd(b)
    # N = b h^2 with b | h  (so N is powerful, and b is its odd-exponent part)
    h2 = N // b
    hh = isqrt(h2)
    assert hh * hh == h2 and hh % b == 0
    if mode == "S1":
        assert b % 4 == 1 and v2(N + 1) == 1
    elif mode == "S2a":
        assert b % 4 == 3 and v2(N + 1) >= 2 and v2(N + 1) != 3
    else:
        # the lattice S2b search is complete for v2(N+1) = 3; a row with v2(N+1) >= 4 is still a
        # genuine pair, since then (N+1)/4 = 2M with M powerful and even is powerful (an S2a pair)
        assert b % 8 == 7 and v2(N + 1) >= 3
    # N + 1 = kappa * m^(5-r) q^r with kappa a power of 2: the odd part of N+1 is powerful
    return N


def read_hits(paths):
    out = []
    for p in paths:
        for line in Path(p).read_text().splitlines():
            if line.startswith("hit "):
                out.append(parse_hit(line))
    return out


def cmd_crosscheck():
    bench = ROOT / "bench"
    done = 0
    for K in (40, 48, 52, 56, 60):
        bf = bench / ("brute_%d.txt" % K)
        fa, fb = bench / ("sA_%d.txt" % K), bench / ("sB_%d.txt" % K)
        if not (bf.is_file() and fa.is_file() and fb.is_file()):
            continue
        for f in (fa, fb):
            assert f.read_text().splitlines()[-1].startswith("passed "), f
        brute = set()
        for line in bf.read_text().split("\n"):
            if line.strip():
                mode, b, N = line.split()
                brute.add((mode, int(b), int(N)))
        lat, extra = set(), set()
        for h in read_hits([fa, fb]):
            recheck_hit(h, K)
            if h["mode"] == "S2b" and v2(h["N"] + 1) > 3:
                extra.add(h["N"])  # must then also be an S2a pair
            else:
                lat.add((h["mode"], h["b"], h["N"]))
        assert brute == lat, (K, sorted(brute ^ lat)[:10])
        assert extra <= {N for (md, b, N) in lat if md == "S2a"}, (K, extra)
        print("crosscheck K=%d: %d pairs, lattice search == brute force" % (K, len(brute)))
        done += 1
    assert done >= 3, "need at least three cross-check heights"
    # every brute-force pair at the largest height must reappear in the main run
    main = ROOT / ("hits-K%d.txt" % K_MAIN)
    if main.is_file():
        mains = {(h["mode"], h["b"], h["N"]) for h in read_hits([main])}
        Kmax = max(K for K in (40, 48, 52, 56, 60) if (bench / ("brute_%d.txt" % K)).is_file())
        brute = set()
        for line in (bench / ("brute_%d.txt" % Kmax)).read_text().split("\n"):
            if line.strip():
                mode, b, N = line.split()
                brute.add((mode, int(b), int(N)))
        assert brute <= mains, sorted(brute - mains)[:5]
        print("crosscheck: all %d brute-force pairs with N b^3 <= 2^%d appear among the K=%d hits" % (len(brute), Kmax, K_MAIN))
        # large b at full height: brute137 bigb 132 2^18 2^22 enumerates N = b^3 k^2 directly
        bb = bench / "bigb_132_18_22.txt"
        if bb.is_file():
            lines = bb.read_text().split("\n")
            assert "done" in lines, "bigb run incomplete"
            lo, hi = 2 ** 18, 2 ** 22
            big = set()
            for line in lines:
                if line.strip() and line != "done":
                    mode, b, N = line.split()
                    big.add((mode, int(b), int(N)))
            latbig = set()
            for h in read_hits([main]):
                if lo <= h["b"] <= hi and not (h["mode"] == "S2b" and v2(h["N"] + 1) > 3):
                    latbig.add((h["mode"], h["b"], h["N"]))
            assert big == latbig, sorted(big ^ latbig)[:5]
            print("crosscheck: b in [2^18, 2^22] at full height 2^132: brute force (%d pairs) == lattice search" % len(big))
        else:
            print("crosscheck: WARNING bench/bigb_132_18_22.txt missing (large-b full-height comparison skipped)")
    print("crosscheck: OK")


# ---------------------------------------------------------------- 5. partition
def bmax(K):
    b = iroot(2 ** K, 6)
    assert b ** 6 <= 2 ** K < (b + 1) ** 6
    return b


def amax(fam, bh):
    a, lim = 1, (4 * bh if fam == "A" else bh)
    while 3 * (a + 1) ** 2 <= lim:
        a += 1
    return a


def cmd_partition(logdir=None, K=K_MAIN):
    logdir = Path(logdir) if logdir else ROOT / "logs" / ("K%d" % K)
    names = sorted(p.name for p in logdir.glob("*.txt"))
    assert names, "no logs"
    jobs = {}
    total_hits = 0
    for n in names:
        fam, k, al, ah, bl, bh, jj, nj = n[:-4].split("-")
        assert fam in ("A", "B") and int(k) == K
        al, ah, bl, bh, jj, nj = map(int, (al, ah, bl, bh, jj, nj))
        lines = (logdir / n).read_text().splitlines()
        assert lines and lines[-1].startswith("passed "), n
        nh = int(lines[-1].split()[1])
        assert nh == len(lines) - 1 == sum(l.startswith("hit ") for l in lines), n
        total_hits += nh
        jobs.setdefault((fam, bl, bh), {}).setdefault((al, ah, nj), set()).add(jj)
    top = bmax(K)
    for fam in ("A", "B"):
        ivs = sorted((bl, bh) for (f, bl, bh) in jobs if f == fam)
        assert ivs and ivs[0][0] == 1 and ivs[-1][1] == top, (fam, ivs[:2], ivs[-1:])
        for (l1, h1), (l2, h2) in zip(ivs, ivs[1:]):
            assert l2 == h1 + 1, (fam, h1, l2)
        for bl, bh in ivs:
            blocks = jobs[(fam, bl, bh)]
            spans = sorted((al, ah) for (al, ah, nj) in blocks)
            assert spans[0][0] == 1 and spans[-1][1] >= amax(fam, bh), (fam, bl, bh, spans[-1])
            for (a1, b1), (a2, b2) in zip(spans, spans[1:]):
                assert a2 == b1 + 1, (fam, bl, bh, b1, a2)
            for (al, ah, nj), js in blocks.items():
                assert js == set(range(nj)), (fam, bl, bh, al, ah, nj)
    print("partition: %d logs cover b in [1, %d] for both families, every a-range and j-residue; %d hit rows"
          % (len(names), top, total_hits))
    return total_hits


# ---------------------------------------------------------------- 6. hits and witnesses
def prime_stream():
    """All primes in increasing order (segmented sieve, unbounded)."""
    yield from PR
    lo, seg = PR[-1] + 1, 1 << 20
    base = PR
    while True:
        hi = lo + seg
        while base[-1] ** 2 < hi:
            base = small_primes(2 * isqrt(hi) + 10)
        mark = bytearray([1]) * seg
        for p in base:
            if p * p >= hi:
                break
            st = max(p * p, (lo + p - 1) // p * p)
            mark[st - lo::p] = bytearray(len(mark[st - lo::p]))
        for i in range(seg):
            if mark[i]:
                yield lo + i
        lo = hi


def witness(N):
    """Show that the odd part R of N - 1 is not powerful (so (N-1)N(N+1) is not powerful).

    Divide R by the primes p = 3, 5, 7, ... in increasing order.  If some p divides the
    current cofactor exactly once, p is a simple prime factor of R: return it.  Otherwise
    remove the full power of p and continue while p^5 <= z (z = current cofactor).  At the
    stop every prime factor of z is >= p and z < p^5, so z has at most four prime factors
    with multiplicity; a powerful such z is 1, a square or a cube.  If z is none of these,
    R = (removed powerful part) * z with coprime factors is not powerful.  No primality
    certificates are needed: each p is prime because the stream is a sieve.
    Returns a dict describing the witness, or None if R might be powerful (a candidate!)."""
    R = odd_part(N - 1)
    z = R
    for p in prime_stream():
        if p == 2:
            continue
        if p ** 5 > z:
            break
        if z % p == 0:
            z //= p
            if z % p:
                return {"kind": "simple", "p": p}
            while z % p == 0:
                z //= p
    if z == 1:
        return None
    if isqrt(z) ** 2 == z or iroot(z, 3) ** 3 == z:
        return None
    return {"kind": "cofactor", "z": z, "bound": p}


def check_witness(N, w):
    R = odd_part(N - 1)
    if w["kind"] == "simple":
        p = w["p"]
        assert p % 2 == 1 and p > 2 and all(p % q for q in PR if q * q <= p) and p < PR[-1] ** 2
        assert R % p == 0 and (R // p) % p != 0
        return
    z, p = w["z"], w["bound"]
    assert R % z == 0 and z < p ** 5 and z > 1
    assert isqrt(z) ** 2 != z and iroot(z, 3) ** 3 != z
    A = R // z  # must be powerful, coprime to z, with all prime factors < p; z has none below p
    for q in prime_stream():
        if q >= p:
            break
        assert z % q != 0
        if A % q == 0:
            e = 0
            while A % q == 0:
                A //= q
                e += 1
            assert e >= 2
    assert A == 1


def cmd_hits(K=K_MAIN):
    main = ROOT / ("hits-K%d.txt" % K)
    rows = read_hits([main])
    logrows = read_hits(sorted((ROOT / "logs" / ("K%d" % K)).glob("*.txt")))
    key = lambda h: (h["mode"], h["b"], h["a"], h["B"], h["c"], h["r"], h["m"], h["q"], h["f"], h["N"])
    assert sorted(map(key, rows)) == sorted(map(key, logrows)), "merged file differs from logs"
    Ns = {}
    for h in rows:
        N = recheck_hit(h, K)
        Ns.setdefault(N, set()).add(h["mode"])
    for N, modes in Ns.items():
        assert len(modes) == 1 or modes == {"S2a", "S2b"}, (N, modes)
    print("hits: %d rows, %d distinct N" % (len(rows), len(Ns)))
    table, nsimple, ncof, worst = [], 0, 0, 0
    for N in sorted(Ns):
        w = witness(N)
        assert w is not None, "NO WITNESS: candidate solution N = %d" % N
        check_witness(N, w)
        row = {"N": str(N), "modes": sorted(Ns[N])}
        if w["kind"] == "simple":
            nsimple += 1
            worst = max(worst, w["p"])
            row["p"] = w["p"]
        else:
            ncof += 1
            row["cofactor"] = str(w["z"])
            row["bound"] = w["bound"]
        table.append(row)
    (ROOT / ("witnesses-K%d.json" % K)).write_text(json.dumps(table, indent=0) + "\n")
    print("hits: all %d distinct N fail: %d by a simple odd prime p || N-1 (largest p = %d), "
          "%d by a non-square, non-cube cofactor below bound^5" % (len(Ns), nsimple, worst, ncof))
    return set(Ns)


# ---------------------------------------------------------------- 7. planted solutions at full height
def pell_unit(D):
    """Fundamental solution (x, w) of x^2 - D w^2 = 1 (D > 0 not a square), by continued fractions."""
    a0 = isqrt(D)
    assert a0 * a0 != D
    m, d, a = 0, 1, a0
    p0, p1, q0, q1 = 1, a0, 0, 1
    for _ in range(200000):
        if p1 * p1 - D * q1 * q1 == 1:
            return p1, q1
        m = d * a - m
        d = (D - m * m) // d
        a = (a0 + m) // d
        p0, p1 = p1, a * p1 + p0
        q0, q1 = q1, a * q1 + q0
    return None


def planted_solutions(K, bmax=60, zmax=60, ymax=20000):
    """Pairs (N, N+1) with N = b h^2 (b | h) and N + 1 = kappa z^3 y^2, i.e. solutions of the
    generalised Pell equation P y^2 - b h^2 = 1 with P = kappa z^3, generated from small seeds by
    the units of x^2 - P b w^2 = 1, up to N b^3 <= 2^K.  Each is a pair the search must find."""
    out = {}
    H = 2 ** K
    for b in range(1, bmax + 1, 2):
        if not is_sqfree_odd(b):
            continue
        kappas = [2] if b % 4 == 1 else ([4, 8] if b % 8 == 7 else [4])
        for kappa in kappas:
            for z in range(1, zmax + 1, 2):
                if not is_sqfree_odd(z) or gcd(z, b) > 1:
                    continue
                P = kappa * z ** 3
                unit = pell_unit(P * b)
                if unit is None:
                    continue
                x, w = unit
                seeds = []
                for y in range(1, ymax + 1):
                    t = P * y * y - 1
                    if t % b == 0 and isqrt(t // b) ** 2 == t // b:
                        h = isqrt(t // b)
                        seeds += [(y, h), (y, -h)]
                for y, h in seeds:
                    for _ in range(400):
                        N = b * h * h
                        if N * b ** 3 > H and h > 0:
                            break
                        if h > 0 and h % b == 0 and N >= 3 and N * b ** 3 <= H:
                            assert P * y * y - b * h * h == 1
                            out[N] = (b, kappa, z)
                        y, h = x * y + b * w * h, x * h + P * w * y
    return out


def cmd_planted(hitN, K=K_MAIN):
    pl = planted_solutions(K)
    big = sorted(N for N in pl if N.bit_length() > 64)
    missing = sorted(N for N in pl if N not in hitN)
    assert not missing, ("search missed planted pairs", missing[:5])
    print("planted: all %d Pell-orbit pairs with N b^3 <= 2^%d are among the hits "
          "(%d with N > 2^64, largest N ~ 2^%.1f)" % (len(pl), K, len(big), math.log2(max(pl))))


def digests():
    import hashlib
    for f in ("src/search137.cpp", "src/brute137.cpp", "src/run.py", "verify.py"):
        print("sha256 %s %s" % (hashlib.sha256((ROOT / f).read_bytes()).hexdigest(), f))


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "all"
    if cmd == "constants":
        cmd_constants()
    elif cmd == "reduction":
        cmd_reduction()
    elif cmd == "direct":
        cmd_direct(int(sys.argv[2]))
    elif cmd == "crosscheck":
        cmd_crosscheck()
    elif cmd == "partition":
        cmd_partition()
    elif cmd == "hits":
        cmd_planted(cmd_hits())
    elif cmd == "planted-dry":
        pl = planted_solutions(int(sys.argv[2]))
        for N in sorted(pl):
            print(N, *pl[N])
    elif cmd == "all":
        X = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 11
        cmd_constants()
        cmd_reduction()
        cmd_direct(X)
        cmd_crosscheck()
        cmd_partition()
        cmd_planted(cmd_hits())
        digests()
        print("ALL CHECKS PASSED")
    else:
        raise SystemExit(__doc__)


if __name__ == "__main__":
    main()
