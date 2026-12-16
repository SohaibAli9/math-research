// search_k6cn4.cpp: lattice search shared by Erdos 137 (k = 6) and powerful C(n,4) (EMW harvest, Stage 2).
//
// For one family it finds every centre c with
//   c = B h^2, B squarefree in the family's residue class mod 12, bw = B / gcd(B, 6), bw | h,
//   c + 1 = kappa * M with M powerful (the sub-search fixes kappa and the 2-adic shape),
//   c * bw^3 <= H,  c of the family's parity.
// Families (PROOF_PLAN.md, Section 5):
//   TA  B == 9 mod 12, O = Z[w]  : c odd,  S1  (kappa 2, (c+1)/2 odd powerful)            target 1
//   TB  B == 3 mod 12, O = Z[th] : c odd,  S2a (kappa 4, (c+1)/4 powerful),
//                                          S2b (B == 7 mod 8, kappa 8, (c+1)/8 odd powerful) target 1
//   UE  B == 6 mod 12, O = Z[w]  : c even, kappa 1                                          target 1
//   UP  B == 9 mod 12, O = Z[w]  : c even, kappa 1                                          target 1
//   UQ  B == 3 mod 12, O = Z[th] : c even, kappa 1                                          target 2
//   VP  B == 5 mod 12, O = Z[w]  : c even, kappa 1                                          target 1
//   VQ  B == 11 mod 12, O = Z[th]: c even, kappa 1                                          target 2
// Every hit (f = +-target, parity, bw^3 | c, c bw^3 <= H) is printed; verify.py examines the
// 6-blocks and the binomials C(n,4) through c afterwards.
//
// Usage: search_k6cn4 FAM H al ah Bl Bh jj nj
//   H decimal integer; a in [al,ah]; B in [Bl,Bh]; short-vector j == jj+1 (mod nj).
//
// Lines from "#include <algorithm>" to the end of the S256 helpers are copied verbatim from
// erdos-137-k4/src/search137k4.cpp (itself verbatim from the audited k = 3 solver); bench/generic_part.sha256.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
using namespace std;
using i64 = long long;
using u64 = unsigned long long;
using i128 = __int128;
using u128 = unsigned __int128;

[[noreturn]] static void die(const char* s) {
    fflush(stdout);
    fprintf(stderr, "FATAL: %s\n", s);
    abort();
}
#define CHECK(c) do { if (!(c)) die("check failed: " #c); } while (0)

struct Narrow {};  // thrown when a 64-bit search path would overflow; the caller retries in 128 bits
template <class T> [[noreturn]] static void overflow() {
    if constexpr (sizeof(T) < 16) throw Narrow{};
    die("128-bit overflow");
}
template <class T> static inline T ad(T a, T b) { T r; if (__builtin_add_overflow(a, b, &r)) overflow<T>(); return r; }
template <class T> static inline T sb(T a, T b) { T r; if (__builtin_sub_overflow(a, b, &r)) die("sub overflow"); return r; }
template <class T> static inline T ml(T a, T b) { T r; if (__builtin_mul_overflow(a, b, &r)) die("mul overflow"); return r; }
// fast path: both factors below 2^62 in absolute value cannot overflow 128 bits
static inline bool small62(i128 x) { return x < ((i128)1 << 62) && x > -((i128)1 << 62); }
template <> inline i128 ml<i128>(i128 a, i128 b) {
    if (small62(a) && small62(b)) return a * b;
    i128 r;
    if (__builtin_mul_overflow(a, b, &r)) die("mul overflow");
    return r;
}
static inline i128 iabs(i128 x) { return x < 0 ? -x : x; }
static i128 gcd128(i128 a, i128 b) { a = iabs(a); b = iabs(b); while (b) { i128 t = a % b; a = b; b = t; } return a; }
static i64 gcd64(i64 a, i64 b) { a = a < 0 ? -a : a; b = b < 0 ? -b : b; while (b) { i64 t = a % b; a = b; b = t; } return a; }

// Exact division by a fixed positive divisor D = 2^s * o (o odd), without 128-bit division:
// y = z / 2^s (low bits checked zero), then y * o^{-1} mod 2^128, verified by multiplying back.
struct ExactDiv {
    i128 D = 1; int s = 0; i128 o = 1; u128 inv = 1;
    void set(i128 d) {
        CHECK(d > 0);
        D = d; s = 0; o = d;
        while ((o & 1) == 0) { o >>= 1; s++; }
        u128 x = (u128)o;          // Newton iteration for the inverse modulo 2^128
        for (int i = 0; i < 7; i++) x *= 2 - (u128)o * x;
        CHECK((u128)o * x == 1);
        inv = x;
    }
    i128 operator()(i128 z) const {
        if (s) { CHECK((z & (((i128)1 << s) - 1)) == 0); z >>= s; }
        i128 q = (i128)((u128)z * inv);
        CHECK(ml(q, o) == z);  // divisibility (and no wrap-around)
        return q;
    }
};

// ---------------------------------------------------------------- U256
// Minimal unsigned 256-bit integers for the height bound, which exceeds 2^128
// when b = 1.
struct U256 { u64 w[4] = {0, 0, 0, 0}; };
static U256 u256(u128 x) { U256 r; r.w[0] = (u64)x; r.w[1] = (u64)(x >> 64); return r; }
static U256 pow2(int k) { CHECK(0 <= k && k < 256); U256 r; r.w[k / 64] = 1ULL << (k % 64); return r; }
static int cmp(const U256& a, const U256& b) {
    for (int i = 3; i >= 0; i--) if (a.w[i] != b.w[i]) return a.w[i] < b.w[i] ? -1 : 1;
    return 0;
}
// a*b, setting of on overflow past 2^256
static U256 mul(const U256& a, const U256& b, bool& of) {
    U256 r; of = false;
    for (int i = 0; i < 4; i++) {
        u128 carry = 0;
        for (int j = 0; j < 4; j++) {
            u128 p = (u128)a.w[i] * b.w[j];
            if (i + j >= 4) { if (p) of = true; continue; }
            u128 s = (u128)r.w[i + j] + (u64)p + carry;
            r.w[i + j] = (u64)s;
            carry = (s >> 64) + (p >> 64);
        }
        // remaining carry goes to limb i+4 or beyond
        if (carry) { if (i + 4 <= 3) die("unreachable"); of = true; }
    }
    return r;
}
static U256 add_small(const U256& a, u64 x) {
    U256 r = a; u128 c = x;
    for (int i = 0; i < 4; i++) { u128 s = (u128)r.w[i] + c; r.w[i] = (u64)s; c = s >> 64; }
    CHECK(c == 0);
    return r;
}
static U256 sub_small(const U256& a, u64 x) {
    U256 r = a; u64 br = x;
    for (int i = 0; i < 4 && br; i++) { u64 old = r.w[i]; r.w[i] = old - br; br = old < br ? 1 : 0; }
    CHECK(br == 0);
    return r;
}
static U256 divmod_small(const U256& a, u64 d, u64& rem) {
    CHECK(d > 0);
    U256 q; u128 r = 0;
    for (int i = 3; i >= 0; i--) { u128 cur = (r << 64) | a.w[i]; q.w[i] = (u64)(cur / d); r = cur % d; }
    rem = (u64)r;
    return q;
}
static bool is_zero(const U256& a) { return !(a.w[0] | a.w[1] | a.w[2] | a.w[3]); }
static string dec(U256 a) {
    if (is_zero(a)) return "0";
    string s;
    while (!is_zero(a)) { u64 r; a = divmod_small(a, 10, r); s.push_back(char('0' + r)); }
    reverse(s.begin(), s.end());
    return s;
}
static long double to_ld(const U256& a) {
    long double r = 0;
    for (int i = 3; i >= 0; i--) r = r * 18446744073709551616.0L + (long double)a.w[i];
    return r;
}
// F * S^r as U256 (of on overflow past 2^256)
static U256 f_s_r(u128 F, u128 S, int r, bool& of) {
    U256 x = u256(F); of = false;
    for (int i = 0; i < r; i++) { bool o; x = mul(x, u256(S), o); of |= o; }
    return x;
}
// largest S >= 0 with F*S^r <= L
static u128 max_root(u128 F, int r, const U256& L) {
    CHECK(F >= 1 && r >= 2 && r <= 5);
    long double est = powl(to_ld(L) / (long double)F, 1.0L / r);
    CHECK(est >= 0 && est < 1e30L);
    u128 S = (u128)est;
    S = S > 4 ? S - 4 : 0;
    auto ok = [&](u128 s) { bool of; U256 v = f_s_r(F, s, r, of); return !of && cmp(v, L) <= 0; };
    CHECK(ok(0) || F > to_ld(L));  // F*0^r = 0 <= L always (F*1 only for S>=1)
    while (S > 0 && !ok(S)) S--;
    while (ok(S + 1)) S++;
    CHECK(ok(S));
    return S;
}

// ---------------------------------------------------------------- order
// Elements x + y*th with th^2 = Tt*th - Nth.
static i64 Tt, Nth;
struct V { i128 x = 0, y = 0; };
static inline V vadd(V a, V c) { return {ad(a.x, c.x), ad(a.y, c.y)}; }
static inline V vneg(V a) { return {-a.x, -a.y}; }
static inline V vsc(V a, i128 k) { return {ml(a.x, k), ml(a.y, k)}; }
static inline V vmul(V a, V c) {
    i128 yy = ml(a.y, c.y);
    return {sb(ml(a.x, c.x), ml(yy, (i128)Nth)), ad(ad(ml(a.x, c.y), ml(a.y, c.x)), ml(yy, (i128)Tt))};
}
static inline V vconj(V a) { return {ad(a.x, ml(a.y, (i128)Tt)), -a.y}; }
static inline i128 vnorm(V a) { return ad(ad(ml(a.x, a.x), ml(ml(a.x, a.y), (i128)Tt)), ml(ml(a.y, a.y), (i128)Nth)); }
// Tr(a * conj(c)) = N(a+c) - N(a) - N(c)
static inline i128 vb2(V a, V c) {
    return ad(ad(ml((i128)2, ml(a.x, c.x)), ml((i128)Tt, ad(ml(a.x, c.y), ml(a.y, c.x)))),
              ml(ml(ml((i128)2, (i128)Nth), a.y), c.y));
}
static inline i128 vtr(V a) { return ad(ml((i128)2, a.x), ml((i128)Tt, a.y)); }
static V vpow(V a, int k) { V r{1, 0}; for (int i = 0; i < k; i++) r = vmul(r, a); return r; }

// Lattice from generators (first one horizontal), with normalised norm q(u) = N(u)/e.
struct Gens { V g[8]; int n = 0; void add(V v) { CHECK(n < 8); g[n++] = v; } };
struct Lattice {
    V ray[4];
    i128 e;
    i128 qr[4];        // q(ray[i])
    i128 pr[3];        // 2 q(ray[i], ray[i+1])
    // For d in {2,3}, cone i, j = 0..d:  X = ray[i]^{d-j} ray[i+1]^j,  TA = Tr(X), TB = Tr(th X).
    // Then Tr(c X) = c.x TA + c.y TB for any c = c.x + c.y th.
    i128 TA[4][3][4], TB[4][3][4];
    ExactDiv E;
    i128 q(V u) const { return E(vnorm(u)); }
    i128 p(V u, V v) const { return E(vb2(u, v)); }  // = 2 q(u,v)
    Lattice(const Gens& G, i128 expected_index, int dlong) {
        CHECK(G.n >= 2 && G.g[0].y == 0 && G.g[0].x != 0);
        V u{iabs(G.g[0].x), 0}, v{0, 0};
        for (int i = 1; i < G.n; i++) {
            V w = G.g[i];
            while (w.y != 0) {
                i128 qq = v.y / w.y;
                v = vadd(v, vneg(vsc(w, qq)));
                v.x %= u.x;
                swap(v, w);
            }
            u.x = gcd128(u.x, w.x);
            v.x %= u.x;
        }
        CHECK(v.y != 0);
        if (v.y < 0) v = vneg(v);
        e = ml(u.x, v.y);
        CHECK(e == expected_index);
        E.set(e);
        // Gauss reduction for q, on raw norms N(u) = e q(u) and Tr(u conj v) = e p(u,v)
        while (true) {
            if (vnorm(u) > vnorm(v)) swap(u, v);
            if (vb2(u, v) > 0) v = vneg(v);
            i128 d = vnorm(u), pp = -vb2(u, v);
            if (pp <= d) break;
            i128 k = (pp + d) / (2 * d);
            CHECK(k >= 1);
            v = vadd(v, vsc(u, k));
        }
        CHECK(q(u) >= 1 && q(u) <= q(v) && -p(u, v) <= q(u) && p(u, v) <= 0);
        ray[0] = u; ray[1] = vadd(u, v); ray[2] = v; ray[3] = vneg(u);
        for (int i = 0; i < 4; i++) qr[i] = q(ray[i]);
        for (int i = 0; i < 3; i++) { pr[i] = p(ray[i], ray[i + 1]); CHECK(pr[i] >= 0); }
        V pw[4][4];
        for (int i = 0; i < 4; i++) { pw[i][0] = V{1, 0}; for (int k = 1; k <= 3; k++) pw[i][k] = vmul(pw[i][k - 1], ray[i]); }
        const int d = dlong;
        CHECK(d == 2 || d == 3);
        for (int i = 0; i < 3; i++)
            for (int j = 0; j <= d; j++) {
                V X = vmul(pw[i][d - j], pw[i + 1][j]);
                TA[d][i][j] = vtr(X);
                TB[d][i][j] = vtr(vmul(V{0, 1}, X));
            }
    }
};

static Gens products(const Gens& A, const Gens& B) {
    Gens r;
    for (int i = 0; i < A.n; i++) for (int j = 0; j < B.n; j++) r.add(vmul(A.g[i], B.g[j]));
    // keep a horizontal generator first
    for (int i = 0; i < r.n; i++) if (r.g[i].y == 0 && r.g[i].x != 0) { swap(r.g[0], r.g[i]); break; }
    return r;
}
static Gens powgens(i64 a, V g, int k) {  // a^{k-i} g^i
    Gens r;
    for (int i = 0; i <= k; i++) {
        i128 s = 1; for (int j = 0; j < k - i; j++) s = ml(s, (i128)a);
        r.add(vsc(vpow(g, i), s));
    }
    return r;
}

// ---------------------------------------------------------------- extra U256 helpers (new)
static U256 add256(const U256& a, const U256& b) {
    U256 r; u128 c = 0;
    for (int i = 0; i < 4; i++) { u128 s = (u128)a.w[i] + b.w[i] + c; r.w[i] = (u64)s; c = s >> 64; }
    CHECK(c == 0);
    return r;
}
static U256 sub256(const U256& a, const U256& b) {  // requires a >= b
    CHECK(cmp(a, b) >= 0);
    U256 r; u64 br = 0;
    for (int i = 0; i < 4; i++) {
        u128 x = (u128)a.w[i], y = (u128)b.w[i] + br;
        if (x >= y) { r.w[i] = (u64)(x - y); br = 0; }
        else { r.w[i] = (u64)(((u128)1 << 64) + x - y); br = 1; }
    }
    CHECK(br == 0);
    return r;
}
static U256 parse_dec(const char* s) {
    U256 r; CHECK(*s);
    for (; *s; s++) {
        CHECK(*s >= '0' && *s <= '9');
        bool of; r = mul(r, u256(10), of); CHECK(!of);
        r = add_small(r, (u64)(*s - '0'));
    }
    return r;
}
static u128 uabs128(i128 x) { CHECK(x > -(((i128)1 << 126))); return (u128)(x < 0 ? -x : x); }
// Signed 256-bit value: sign and magnitude.  Used only when a 128-bit trace coefficient overflows.
struct S256 { bool neg = false; U256 mag; };
static S256 smul(i128 x, i128 y) {
    bool of; S256 r; r.mag = mul(u256(uabs128(x)), u256(uabs128(y)), of); CHECK(!of);
    r.neg = ((x < 0) != (y < 0)) && !is_zero(r.mag);
    return r;
}
static S256 sadd(const S256& a, const S256& b) {
    S256 r;
    if (a.neg == b.neg) { r.mag = add256(a.mag, b.mag); r.neg = a.neg; }
    else if (cmp(a.mag, b.mag) >= 0) { r.mag = sub256(a.mag, b.mag); r.neg = a.neg; }
    else { r.mag = sub256(b.mag, a.mag); r.neg = b.neg; }
    if (is_zero(r.mag)) r.neg = false;
    return r;
}

// ---------------------------------------------------------------- search state
static i64 B;            // squarefree field parameter, w^2 = -B
static i64 bw;           // weight part B / gcd(B, 6); bw | h and bw^3 | c
static U256 Lb;          // bound on q_t^2 q_s^3
static bool lb_fits;     // Lb < 2^128
static u128 Lb128;       // Lb when lb_fits
static ExactDiv DEN;
static i64 delta0;       // den = delta0 * a^6
static i64 target;       // hits are f = +-target
static u64 kappa;        // c = kappa * q_t^2 q_s^3 - 1
static int cpar;         // required parity of c
static i64 filt;         // short norms must be coprime to filt
static const char* mode;
static i64 cur_a, cur_x, cur_c;
static i64 nj = 1, jj = 0;
static u128 factor_g;    // short norm ^ (5-r)
static i64 m_g;          // short norm
static int r_g;          // exponent of the long vector
static u128 stop_g;
static u64 count_hit = 0, count_f1 = 0, count_retry = 0, count_wide = 0, count_pairs = 0;

// (z / delta0) / a^6 exactly, with every remainder checked zero; the quotient must fit in i128.
static i128 sdiv_exact(S256 z) {
    U256 q = z.mag; u64 rem;
    q = divmod_small(q, (u64)delta0, rem); CHECK(rem == 0);
    for (int i = 0; i < 6; i++) { q = divmod_small(q, (u64)cur_a, rem); CHECK(rem == 0); }
    CHECK(q.w[2] == 0 && q.w[3] == 0 && (q.w[1] >> 62) == 0);
    i128 v = (i128)(((u128)q.w[1] << 64) | q.w[0]);
    return z.neg ? -v : v;
}

static void hit(i128 f, i128 qlong) {
    if (f != target && f != -target) return;
    ++count_f1;
    CHECK(qlong >= 1 && (u128)qlong <= stop_g);
    bool of;
    U256 M = f_s_r(factor_g, (u128)qlong, r_g, of);
    if (of || cmp(M, Lb) > 0) return;  // beyond the height bound (stop is an upper bound)
    U256 Nn = mul(M, u256(kappa), of);
    CHECK(!of);
    Nn = sub_small(Nn, 1);
    if (cmp(Nn, u256(2)) < 0) return;       // c >= 2 required
    if ((int)(Nn.w[0] & 1) != cpar) return;  // parity of the family
#ifndef RELAX_B3  // test builds only: RELAX_B3 drops the bw^3 | c filter to exercise every lattice path
    U256 t = Nn;
    for (int i = 0; i < 3; i++) { u64 rem; t = divmod_small(t, (u64)bw, rem); if (rem) return; }
#endif
    ++count_hit;
    printf("hit %s B=%lld a=%lld x=%lld c=%lld r=%d m=%lld q=%s f=%d kappa=%llu N=%s\n", mode, B, cur_a, cur_x, cur_c,
           r_g, m_g, dec(u256((u128)qlong)).c_str(), (int)f, kappa, dec(Nn).c_str());
}

template <int n, class T> static array<T, n> split(array<T, n>& a) {
    array<T, n> left;
    for (int i = 0; i < n; i++) {
        left[i] = a[0];
        for (int j = 0; j < n - 1 - i; j++) a[j] = ad(a[j], a[j + 1]);
    }
    return left;
}

// q-arrays hold (2q(u), 2q(u,v), 2q(v)); f-arrays the multilinear coefficients.
// Cone test: if the coefficients do not change sign, every primitive point ju+kv (j,k >= 1)
// of the open cone has |f| >= |f(u+v)| = |sum binom(d,i) f_i|; prune when that exceeds target.
template <int d, class T> static void visit(array<T, 3> q, array<T, d + 1> f) {
    if (stop_g >= ((u128)1 << (8 * sizeof(T) - 3))) overflow<T>();
    const T stop2 = (T)(2 * stop_g);
    while (true) {
        bool pos = false, neg = false;
        for (T z : f) { pos |= z > 0; neg |= z < 0; }
        if (!pos || !neg) {
            if (target == 1) return;
            T s = 0;
            for (int i = 0; i <= d; i++) {
                int bin = (i == 0 || i == d) ? 1 : d;  // binom(d,i) for d in {2,3}
                for (int k = 0; k < bin; k++) s = ad(s, f[i]);
            }
            if (s > (T)target || s < -(T)target) return;
        }
        auto l = split<3, T>(q);
        if (q[0] > stop2) return;
        auto g = split<d + 1, T>(f);
        if (f[0] == (T)target || f[0] == -(T)target) { CHECK(q[0] % 2 == 0); hit((i128)f[0], (i128)(q[0] / 2)); }
        if (l[0] < q[2]) { swap(l, q); swap(g, f); }
        visit<d, T>(l, g);
    }
}

static u128 stop_for(u128 F, int d) {
    if (!lb_fits) return max_root(F, d, Lb);
    long double X = (long double)Lb128 / (long double)F;
    long double est = d == 2 ? sqrtl(X) : cbrtl(X);
    CHECK(est >= 0 && est < 1e36L);
    return (u128)(est * (1.0L + 0x1p-40L)) + 1;
}

template <int d, class T> static void longside(const Lattice& L, V shortpt, i64 m) {
    if (gcd64(m, filt) > 1) return;
    m_g = m; r_g = d;
    u128 factor = 1;
    for (int i = 0; i < 5 - d; i++) factor = ml(factor, (u128)m);
    factor_g = factor;
    stop_g = stop_for(factor, d);
    if (stop_g == 0) return;
    V c = vpow(shortpt, 5 - d);
    auto coef = [&](int i, int j) -> i128 {  // f_j on cone i: Tr(c ray[i]^{d-j} ray[i+1]^j) / den
        i128 p1, p2, s;
        if (!__builtin_mul_overflow(c.x, L.TA[d][i][j], &p1) && !__builtin_mul_overflow(c.y, L.TB[d][i][j], &p2) &&
            !__builtin_add_overflow(p1, p2, &s))
            return DEN(s);
        ++count_wide;  // exact 256-bit path
        return sdiv_exact(sadd(smul(c.x, L.TA[d][i][j]), smul(c.y, L.TB[d][i][j])));
    };
    for (int i = 0; i < 3; i++) {
        i128 qu = L.qr[i];
        if ((u128)qu > stop_g) continue;
        i128 quv = ad(ad(qu, L.pr[i]), L.qr[i + 1]);  // q(u+v)
        if ((u128)quv > stop_g) {
            i128 f0 = coef(i, 0);
            if (f0 == target || f0 == -target) hit(f0, qu);
            continue;
        }
        array<T, 3> q;
        i128 qq[3] = {ml((i128)2, qu), L.pr[i], ml((i128)2, L.qr[i + 1])};
        for (int j = 0; j < 3; j++) { q[j] = (T)qq[j]; if ((i128)q[j] != qq[j]) overflow<T>(); }
        array<T, d + 1> f;
        for (int j = 0; j <= d; j++) {
            i128 z = coef(i, j);
            f[j] = (T)z;
            if ((i128)f[j] != z) overflow<T>();
        }
        if (f[0] == (T)target || f[0] == -(T)target) hit((i128)f[0], qu);
        visit<d, T>(q, f);
    }
}

template <int d> static void search(const Lattice& S, const Lattice& L, u128 cut) {
    for (int i = 0; i < 3; i++) {
        V u = S.ray[i], v = S.ray[i + 1];
        i128 qu = S.qr[i], puv = S.pr[i], qv = S.qr[i + 1];
        for (i64 j = 1 + jj; (u128)ml(qu, (i128)j * j) <= cut; j += nj)
            for (i64 k = 0;; k++) {
                i128 m = ad(ad(ml(qu, (i128)j * j), ml(puv, (i128)j * k)), ml(qv, (i128)k * k));
                if ((u128)m > cut) break;
                if (gcd64(j, k) == 1) {
                    V w = vadd(vsc(u, j), vsc(v, k));
                    try { longside<d, i64>(L, w, (i64)m); }
                    catch (Narrow&) { ++count_retry; longside<d, i128>(L, w, (i64)m); }
                }
            }
    }
}

// One sub-search on the current (B, a, x, c).  tg/sg generate the t- and s-lattices of indices te/se;
// f = Tr(t1 t2 s1 s2 s3) / (dl0 a^6); hits f = +-tg_; c = kap q_t^2 q_s^3 - 1 of parity par.
static void run_one(const char* md, const Gens& tg, i128 te, const Gens& sg, i128 se, i64 dl0, i64 tgt, u64 kap,
                    int par, i64 fl, const U256& H) {
    mode = md; kappa = kap; filt = fl; delta0 = dl0; target = tgt; cpar = par;
    i128 a6 = 1; for (int i = 0; i < 6; i++) a6 = ml(a6, (i128)cur_a);
    DEN.set(ml((i128)dl0, a6));
    // Lb = floor((floor(H / bw^3) + 1) / kappa): kappa M - 1 = c <= floor(H / bw^3)
    U256 x = H; u64 rem;
    for (int i = 0; i < 3; i++) x = divmod_small(x, (u64)bw, rem);
    x = add_small(x, 1);
    Lb = divmod_small(x, kap, rem);
    lb_fits = Lb.w[2] == 0 && Lb.w[3] == 0;
    Lb128 = ((u128)Lb.w[1] << 64) | Lb.w[0];
    // c = B h^2 with bw | h, so c >= B bw^2; nothing to do if kappa*Lb - 1 < B bw^2
#ifndef RELAX_B3
    u128 cmin = (u128)B * (u128)bw * (u128)bw;
#else
    u128 cmin = (u128)B;  // test builds: h >= 1 only
#endif
    if (lb_fits && Lb128 < ((u128)1 << 120) && Lb128 * kap < cmin + 1) return;
    ++count_pairs;
    Lattice t(tg, te, 2), s(sg, se, 3);
    u128 cut = (u128)(powl(to_ld(Lb), 0.2L) * (1.0L + 0x1p-40L)) + 1;  // >= floor(Lb^(1/5))
    search<3>(t, s, cut);
    search<2>(s, t, cut);
}

int main(int argc, char** argv) {
    if (argc != 9) die("usage: search_k6cn4 FAM H al ah Bl Bh jj nj");
    const string F = argv[1];
    CHECK(F == "TA" || F == "TB" || F == "UE" || F == "UP" || F == "UQ" || F == "VP" || F == "VQ");
    const U256 H = parse_dec(argv[2]);
    i64 al = atoll(argv[3]), ah = atoll(argv[4]), Bl = atoll(argv[5]), Bh = atoll(argv[6]);
    jj = atoll(argv[7]); nj = atoll(argv[8]);
    CHECK(1 <= al && al <= ah && 1 <= Bl && Bl <= Bh && 0 <= jj && jj < nj && nj <= 1024);
    CHECK(Bh <= (1LL << 26));
    CHECK(H.w[3] == 0 && !is_zero(H));
    // residue of B mod 12 and the ring: Z[w] needs B == 1, 2 mod 4, Z[th] needs B == 3 mod 4
    const i64 r12 = F == "TA" || F == "UP" ? 9 : F == "TB" || F == "UQ" ? 3 : F == "UE" ? 6 : F == "VP" ? 5 : 11;
    const bool theta = r12 % 4 == 3;
    vector<char> skip(Bh + 1, 0);  // skip[n] = 1 iff p^2 | n for some p >= 2
    for (i64 i = 2; i * i <= Bh; i++)
        for (i64 j = i * i; j <= Bh; j += i * i) skip[j] = 1;
    auto setB = [&](i64 BB) { B = BB; bw = BB / gcd64(BB, 6); };
    // run the family's sub-searches on (B, a, x, c); xsym = x >= 0 (Z[w]) or B' > 0 (Z[th]) picks one of
    // each conjugate pair, used only where conjugation is a symmetry of the sub-search.
    auto work = [&](const Gens& tg1, const Gens& sg1, i128 a2, i128 a3, bool xsym) {
        if (F == "TA") {
            if (!xsym) return;
            Gens I; I.add({2, 0}); I.add({1, 1});  // I = (2, 1 + w), I^2 = 2O
            run_one("S1", tg1, a3, products(I, sg1), 2 * a2, 4, 1, 2, 1, 2 * B, H);
        } else if (F == "TB") {
            if (xsym) run_one("S2a", tg1, a3, sg1, a2, 1, 1, 4, 1, B, H);
            if (B % 8 == 7) {
                Gens q; q.add({2, 0}); q.add({0, 1});      // q = (2, th), contains gamma when h == 1 mod 4
                Gens qb; qb.add({2, 0}); qb.add({1, -1});  // conj(q) = (2, 1 - th)
                run_one("S2b", products(qb, tg1), 2 * a3, products(q, sg1), 2 * a2, 4, 1, 8, 1, 2 * B, H);
            }
        } else {
            if (!xsym) return;
            if (theta) run_one(F.c_str(), tg1, a3, sg1, a2, 1, 2, 1, 0, 2 * B, H);
            else run_one(F.c_str(), tg1, a3, sg1, a2, 2, 1, 1, 0, 2 * B, H);
        }
    };
    if (!theta) {
        Tt = 0;
        for (i64 a = al; a <= ah && 3 * a * a <= 4 * Bh; a++)
            for (i64 x = -((a - 1) / 2); 2 * x <= a; x++)  // x runs over a residue system mod a
                for (i64 c = max(a, (Bl + x * x + a - 1) / a);; c++) {
                    i64 BB = a * c - x * x;
                    if (BB > Bh) break;
                    if (BB < Bl || BB % 12 != r12 || skip[BB] || gcd64(gcd64(a, 2 * x), c) > 1) continue;
                    setB(BB); Nth = BB; cur_a = a; cur_x = x; cur_c = c;
                    V g{x, 1}, gb = vconj(g);
                    i128 a2 = (i128)a * a, a3 = a2 * a;
                    work(powgens(a, g, 3), powgens(a, gb, 2), a2, a3, x >= 0);
                }
    } else {
        Tt = 1;
        for (i64 a = al; a <= ah && 3 * a * a <= Bh; a++)
            for (i64 Bp = -a; Bp <= a; Bp++) {
                if ((Bp & 1) == 0) continue;
                for (i64 c = max(a, (Bl + Bp * Bp + 4 * a - 1) / (4 * a));; c++) {
                    i64 BB = 4 * a * c - Bp * Bp;
                    if (BB > Bh) break;
                    CHECK(BB % 4 == 3);
                    if (BB < Bl || BB % 12 != r12 || skip[BB] || gcd64(gcd64(a, Bp), c) > 1) continue;
                    setB(BB); Nth = (1 + BB) / 4; cur_a = a; cur_x = Bp; cur_c = c;
                    i64 x = (Bp - 1) / 2;
                    CHECK(2 * x + 1 == Bp);
                    V g{x, 1}, gb = vconj(g);
                    i128 a2 = (i128)a * a, a3 = a2 * a;
                    work(powgens(a, g, 3), powgens(a, gb, 2), a2, a3, Bp > 0);
                }
            }
    }
    printf("passed %llu f1=%llu retry=%llu wide=%llu pairs=%llu\n", count_hit, count_f1, count_retry, count_wide,
           count_pairs);
    return 0;
}
