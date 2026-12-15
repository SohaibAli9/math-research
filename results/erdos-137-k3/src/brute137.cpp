// brute137.cpp: independent brute-force enumeration, used to cross-check search137.
//
// Mode "pairs K": for every odd squarefree b and odd h with b | h, N = b h^2 >= 3,
//   N b^3 <= 2^K, print the sub-search label and N when
//     S1  b == 1 mod 4 and (N+1)/2 is odd and powerful,
//     S2a b == 3 mod 4 and (N+1)/4 is powerful,
//     S2b b == 7 mod 8, v2(N+1) = 3 and (N+1)/8 is powerful.
//   These are exactly the hit sets search137 must reproduce (as sets of N).
// Mode "direct X": every odd powerful N <= X (N = b h^2 as above, no weight) and
//   report any N for which (N-1)N(N+1) is powerful, plus a count. Even N are
//   covered by EMW Theorem 1.1 and are not enumerated.
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
using namespace std;
using u64 = unsigned long long;
using u128 = unsigned __int128;

static vector<u64> primes;
static void sieve(u64 lim) {
    vector<char> c(lim + 1, 0);
    for (u64 i = 2; i <= lim; i++) if (!c[i]) { primes.push_back(i); for (u64 j = i * i; j <= lim; j += i) c[j] = 1; }
}
static u64 isqrt(u64 z) { u64 r = (u64)sqrtl((long double)z); while (r * r > z) r--; while ((r + 1) * (r + 1) <= z) r++; return r; }
static u64 icbrt(u64 z) { u64 r = (u64)cbrtl((long double)z); while ((u128)r * r * r > z) r--; while ((u128)(r + 1) * (r + 1) * (r + 1) <= z) r++; return r; }
// z >= 1 powerful?  Remove every prime p <= T, where T is the least integer with
// (T+1)^5 > z (returning false at once if some p divides z exactly once).  Every prime
// factor of the cofactor z' then exceeds T, and z' <= z < (T+1)^5, so z' has at most four
// prime factors counted with multiplicity.  A powerful number with at most four prime
// factors is 1, p^2, p^3, p^4 or p^2 q^2: a square or a cube.  Squares and cubes are
// powerful.  Hence z is powerful iff z' is a square or a cube (1 is both).
// (Earlier runs used trial division to cbrt(z) with a square test; both versions give
// the same sets of rows at K = 40, 48, 52.)
static u64 iroot5(u64 z) {
    u64 r = (u64)powl((long double)z, 0.2L);
    auto p5 = [](u64 x) { u128 y = 1; for (int i = 0; i < 5; i++) y *= x; return y; };
    while (r > 0 && p5(r) > z) r--;
    while (p5(r + 1) <= z) r++;
    return r;
}
static bool powerful(u64 z) {
    u64 T = iroot5(z);  // largest T with T^5 <= z, so (T+1)^5 > z
    for (u64 p : primes) {
        if (p > T) break;
        if (z % p == 0) {
            z /= p;
            if (z % p) return false;
            while (z % p == 0) z /= p;
        }
    }
    u64 s = isqrt(z);
    if (s * s == z) return true;
    u64 c = icbrt(z);
    return (u128)c * c * c == z;
}
// 128-bit versions for the "bigb" mode (z < 2^100).
static u128 iroot_u128(u128 z, int k) {
    long double e = powl((long double)z, 1.0L / k);
    u128 r = (u128)e;
    auto pw = [&](u128 x) {  // x^k, saturating at 2^127
        u128 y = 1;
        for (int i = 0; i < k; i++) { if (x && y > (((u128)1 << 127) / x)) return (u128)1 << 127; y *= x; }
        return y;
    };
    while (r > 0 && pw(r) > z) r--;
    while (pw(r + 1) <= z) r++;
    return r;
}
static bool powerful128(u128 z) {
    u128 T = iroot_u128(z, 5);  // (T+1)^5 > z
    for (u64 p : primes) {
        if (p > T) break;
        if (z % p == 0) {
            z /= p;
            if (z % p) return false;
            while (z % p == 0) z /= p;
        }
    }
    if (!primes.empty() && primes.back() < T) { fprintf(stderr, "prime table too small\n"); exit(3); }
    u128 s = iroot_u128(z, 2);
    if (s * s == z) return true;
    u128 c = iroot_u128(z, 3);
    return c * c * c == z;
}
// floor(2^K / d) by binary long division (d >= 27 so the quotient is below 2^128 for K <= 132)
static u128 floor_pow2_div(int K, u128 d) {
    u128 q = 0, r = 0;
    for (int bit = K; bit >= 0; bit--) {
        r = 2 * r + (bit == K ? 1 : 0);
        q <<= 1;
        if (r >= d) { r -= d; q |= 1; }
    }
    return q;
}
static void print_u128(u128 x) {
    char buf[64]; int n = 0;
    if (!x) buf[n++] = '0';
    while (x) { buf[n++] = char('0' + (int)(x % 10)); x /= 10; }
    while (n) putchar(buf[--n]);
}
static bool sqfree_odd(u64 b) {
    if (b % 2 == 0) return false;
    for (u64 p : primes) { if (p * p > b) break; if (b % (p * p) == 0) return false; }
    return true;
}

int main(int argc, char** argv) {
    if (argc < 3) { fprintf(stderr, "usage: brute137 pairs K | direct X | bigb K bl bh\n"); return 2; }
    if (!strcmp(argv[1], "pairs")) {
        int K = atoi(argv[2]);
        if (K < 10 || K > 62) return 2;
        u128 H = (u128)1 << K;
        sieve(1 << 21);
        for (u64 b = 1; (u128)b * b * b * b * b * b <= H; b += 2) {
            if (!sqfree_odd(b)) continue;
            for (u64 h = b;; h += 2 * b) {  // odd multiples of b
                u128 N = (u128)b * h * h;
                if (N * b * b * b > H) break;
                if (N < 3) continue;
                u64 n = (u64)N;
                u64 np = n + 1;
                if (b % 4 == 1) {
                    if (np % 4 == 2 && powerful(np / 2)) printf("S1 %llu %llu\n", b, n);
                } else {
                    if (np % 4 == 0 && powerful(np / 4)) printf("S2a %llu %llu\n", b, n);
                    if (b % 8 == 7 && np % 16 == 8 && powerful(np / 8)) printf("S2b %llu %llu\n", b, n);
                }
            }
        }
        return 0;
    }
    if (!strcmp(argv[1], "bigb")) {
        // bigb K bl bh: every pair N = b h^2 (b | h, h odd) with N b^3 <= 2^K and bl <= b <= bh,
        // for K <= 132 and bl large enough that N + 1 < 2^100.  Same output format as "pairs".
        if (argc != 5) return 2;
        int K = atoi(argv[2]);
        u64 bl = strtoull(argv[3], nullptr, 10), bh = strtoull(argv[4], nullptr, 10);
        if (K > 132 || bl < 3) return 2;
        sieve(1 << 21);
        // N + 1 <= 2^K / b^3 + 1 < 2^100 needs b^3 > 2^(K-100)
        if (3 * log2l((long double)bl) < K - 99) { fprintf(stderr, "bl too small\n"); return 2; }
        long double HK = ldexpl(1.0L, K);
        for (u64 b = bl | 1; b <= bh; b += 2) {
            if (!sqfree_odd(b)) continue;
            long double b6 = powl((long double)b, 6);
            if (b6 > HK * (1 + 1e-15L)) break;
            // k odd with b^6 k^2 <= 2^K, decided exactly below
            u64 kmax = (u64)sqrtl(HK / b6) + 2;
            for (u64 k = 1; k <= kmax; k += 2) {
                // exact test b^6 k^2 <= 2^K, i.e. N = b^3 k^2 <= floor(2^K / b^3)
                u128 b3 = (u128)b * b * b;
                u128 lim = floor_pow2_div(K, b3);
                u128 N = b3 * k * k;
                if (N > lim) break;
                u128 np = N + 1;
                if (b % 4 == 1) {
                    if (np % 4 == 2 && powerful128(np / 2)) { printf("S1 %llu ", b); print_u128(N); putchar('\n'); }
                } else {
                    if (np % 4 == 0 && powerful128(np / 4)) { printf("S2a %llu ", b); print_u128(N); putchar('\n'); }
                    if (b % 8 == 7 && np % 16 == 8 && powerful128(np / 8)) { printf("S2b %llu ", b); print_u128(N); putchar('\n'); }
                }
            }
        }
        printf("done\n");
        return 0;
    }
    if (!strcmp(argv[1], "direct")) {
        u64 X = strtoull(argv[2], nullptr, 10);
        if (X > (1ULL << 62)) return 2;
        sieve(1 << 21);
        u64 count = 0, sols = 0;
        for (u64 b = 1; b * b * b <= X; b += 2) {
            if (!sqfree_odd(b)) continue;
            for (u64 h = b;; h += 2 * b) {
                u128 N = (u128)b * h * h;
                if (N > X) break;
                if (N < 3) continue;
                u64 n = (u64)N;
                ++count;
                // N odd powerful; (N-1)N(N+1) powerful iff odd parts of N-1 and N+1 are powerful
                u64 lo = n - 1, hi = n + 1;
                while (lo % 2 == 0) lo /= 2;
                while (hi % 2 == 0) hi /= 2;
                if (powerful(lo) && powerful(hi)) { printf("SOLUTION %llu\n", n); ++sols; }
            }
        }
        printf("odd powerful N tested: %llu, solutions: %llu\n", count, sols);
        return 0;
    }
    return 2;
}
