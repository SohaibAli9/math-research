"""Rigorous fallback witnesses for the k = 6 / C(n,4) (and k = 4) hit check.

Why: verify.py's rough_witness gives up on a term whose part prime to 2, 3, 5 has no simple prime below
2e6 and is larger than (2e6)^5 ~ 2^105, e.g. a term that is itself a large prime.  THEORY_AUDIT.md G1
shows a strict planted solution (family UQ, B = 3, c ~ 2^120) where this happens: verify.py hits would
abort although C(n,4) is plainly not powerful.  This module produces a checkable certificate instead.

Certificate for "x is not powerful, via a prime q >= q0 with v_q(x) = 1":
    x % q == 0, (x // q) % q != 0, and a primality certificate for q:
      * q < 3.3e24: deterministic Miller-Rabin to the first 13 prime bases (Sorenson-Webster 2015), or
      * Pocklington: q - 1 = F * R with F >= sqrt(q), F fully factored into certified primes, and for each
        prime r | F a base a with a^(q-1) = 1 mod q and gcd(a^((q-1)/r) - 1, q) = 1.
Primes q >= q0 (q0 = 7 for 6-blocks, 5 for C(n,4)) divide at most one term and not the denominator, so a
term with v_q = 1 gives v_q(product) = 1.

  python3 certify.py n N            certify C(N,4) not powerful (N >= 8)
  python3 certify.py b6 M           certify M(M+1)...(M+5) not powerful
  python3 certify.py b4 M           certify M(M+1)(M+2)(M+3) not powerful
  python3 certify.py selftest       certificates for the planted failure of THEORY_AUDIT.md G1
"""
import json
import math
import random
import sys

SMALL_PRIMES = [p for p in range(2, 50000) if all(p % d for d in range(2, math.isqrt(p) + 1))]
MR13 = SMALL_PRIMES[:13]  # 2 .. 41


def mr(n, bases):
    if n < 2:
        return False
    for p in bases:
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


def rho(n, budget):
    """Pollard-Brent; a nontrivial factor of composite n, or None after `budget` iterations."""
    if n % 2 == 0:
        return 2
    rng = random.Random(n ^ budget)
    for _ in range(8):
        y, c, m = rng.randrange(1, n), rng.randrange(1, n), 128
        g = r = q = 1
        it = 0
        x = ys = y
        while g == 1 and it <= budget:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
            it += r
            r *= 2
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
    return None


def factor(n, budget=2_000_000):
    """Dict of probable-prime factors, plus an unfactored composite remainder (1 if complete)."""
    f, rest = {}, 1
    for p in SMALL_PRIMES:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        z = stack.pop()
        if mr(z, MR13):
            f[z] = f.get(z, 0) + 1
            continue
        r = math.isqrt(z)
        if r * r == z:
            stack += [r, r]
            continue
        d = rho(z, budget)
        if d is None:
            rest *= z
        else:
            stack += [d, z // d]
    return f, rest


def prime_cert(q, depth=0):
    """A certificate that q is prime, or None."""
    if q < 2:
        return None
    if q < 3_317_044_064_679_887_385_961_981:
        return {"q": str(q), "mr13": True} if mr(q, MR13) else None
    if not mr(q, MR13) or depth > 12:
        return None
    f, rest = factor(q - 1)
    F, used = 1, []
    for r in sorted(f):
        F *= r ** f[r]
        used.append(r)
    if F * F < q:                              # factored part too small for Pocklington
        return None
    F2, need = 1, []
    for r in sorted(used):                     # smallest set of prime powers with F2^2 >= q
        F2 *= r ** f[r]
        need.append(r)
        if F2 * F2 >= q:
            break
    wit = []
    for r in need:
        sub = prime_cert(r, depth + 1)
        if sub is None:
            return None
        for a in SMALL_PRIMES[:200]:
            if pow(a, q - 1, q) != 1:
                return None                    # q composite
            if math.gcd(pow(a, (q - 1) // r, q) - 1, q) == 1:
                wit.append({"r": sub, "e": f[r], "a": a})
                break
        else:
            return None
    return {"q": str(q), "pocklington": wit}


def check_prime_cert(cert):
    q = int(cert["q"])
    if cert.get("mr13"):
        return q < 3_317_044_064_679_887_385_961_981 and mr(q, MR13)
    F = 1
    for w in cert["pocklington"]:
        r, a, e = int(w["r"]["q"]), w["a"], w["e"]
        if not check_prime_cert(w["r"]):
            return False
        if (q - 1) % (r ** e) or pow(a, q - 1, q) != 1 or math.gcd(pow(a, (q - 1) // r, q) - 1, q) != 1:
            return False
        F *= r ** e
    return (q - 1) % F == 0 and F * F >= q


def vp(p, x):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def term_cert(x, q0):
    """Certificate that some prime q >= q0 has v_q(x) = 1, or None."""
    f, rest = factor(x)
    for q in sorted(f):
        if q >= q0 and f[q] == 1:
            c = prime_cert(q)
            if c:
                return {"term": str(x), "q": str(q), "prime": c}
    return None


def check_term_cert(tc, q0):
    x, q = int(tc["term"]), int(tc["q"])
    return q >= q0 and x % q == 0 and (x // q) % q != 0 and int(tc["prime"]["q"]) == q and check_prime_cert(tc["prime"])


def cert_cn4(n):
    T = [n - 3 + i for i in range(4)]
    if sum(vp(2, t) for t in T) - 3 == 1:
        return {"kind": "cn4", "n": str(n), "local": 2}
    if sum(vp(3, t) for t in T) - 1 == 1:
        return {"kind": "cn4", "n": str(n), "local": 3}
    for t in sorted(T, key=lambda t: -t % 7):
        tc = term_cert(t, 5)
        if tc:
            return {"kind": "cn4", "n": str(n), "witness": tc}
    return None


def cert_block(m, k):
    T = [m + i for i in range(k)]
    ps = [p for p in (2, 3, 5) if p < k]
    for p in ps:
        if sum(vp(p, t) for t in T) == 1:
            return {"kind": f"b{k}", "m": str(m), "local": p}
    q0 = 7 if k == 6 else 5
    for t in T:
        tc = term_cert(t, q0)
        if tc:
            return {"kind": f"b{k}", "m": str(m), "witness": tc}
    return None


def check_cert(c):
    if c is None:
        return False
    if c["kind"] == "cn4":
        n = int(c["n"])
        T = [n - 3 + i for i in range(4)]
        if "local" in c:
            p = c["local"]
            return sum(vp(p, t) for t in T) - {2: 3, 3: 1}[p] == 1
        return int(c["witness"]["term"]) in T and check_term_cert(c["witness"], 5)
    k = int(c["kind"][1:])
    m = int(c["m"])
    T = [m + i for i in range(k)]
    if "local" in c:
        return sum(vp(c["local"], t) for t in T) == 1
    return int(c["witness"]["term"]) in T and check_term_cert(c["witness"], 7 if k == 6 else 5)


if __name__ == "__main__":
    cmd = sys.argv[1]
    if cmd == "selftest":
        n = 1005965416935259005706408914025525250
        c = cert_cn4(n)
        print(json.dumps(c, indent=1))
        assert check_cert(c), "certificate does not check"
        print("selftest: certificate for C(n,4), n ~ 2^120 (planted UQ, B = 3) checks: OK")
    else:
        x = int(sys.argv[2])
        c = cert_cn4(x) if cmd == "n" else cert_block(x, 6 if cmd == "b6" else 4)
        print(json.dumps(c))
        print("CHECK:", check_cert(c))
        sys.exit(0 if check_cert(c) else 1)
