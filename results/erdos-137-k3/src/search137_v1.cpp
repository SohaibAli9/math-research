// search137.cpp: lattice search for Erdos Problem 137 with k = 3, odd centre N.
//
// Adapts the EMW search (OpenAI, Dec 14 2026, Section 16, step2.cpp) to the
// configuration: N odd, N = b h^2 with b odd squarefree, b | h, and
//   S1  (b == 1 mod 4): (N+1)/2 is an odd powerful number,
//   S2a (b == 3 mod 4): (N+1)/4 is powerful,
//   S2b (b == 7 mod 8): (N+1)/8 is an odd powerful number,
// with N b^3 <= 2^K.  Every hit (f = +-1 and b^3 | N) is printed; the third
// term N-1 is examined afterwards by verify.py.  See PROOF.md for the lemmas.
//
// Usage: search137 FAMILY K al ah bl bh jj nj
//   FAMILY = A (b == 1 mod 4, sub-search S1) or B (b == 3 mod 4: S2a and S2b)
//   K      = log2 of the height bound H = 2^K (132 for the theorem)
//   a in [al,ah], b in [bl,bh] (odd squarefree), short-vector j == jj+1 (mod nj).
//
// All integer arithmetic on the search path is overflow-checked: an overflow
// aborts the program instead of wrapping.  Assertions are always on.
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
static inline i128 iabs(i128 x) { return x < 0 ? -x : x; }
static i128 gcd128(i128 a, i128 b) { a = iabs(a); b = iabs(b); while (b) { i128 t = a % b; a = b; b = t; } return a; }
static i64 gcd64(i64 a, i64 b) { a = a < 0 ? -a : a; b = b < 0 ? -b : b; while (b) { i64 t = a % b; a = b; b = t; } return a; }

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
struct Lattice {
    V ray[4];
    i128 e;
    i128 q(V u) const { i128 n = vnorm(u); CHECK(n % e == 0); return n / e; }
    i128 p(V u, V v) const { i128 n = vb2(u, v); CHECK(n % e == 0); return n / e; }  // = 2 q(u,v)
    Lattice(const vector<V>& gens, i128 expected_index) {
        CHECK(gens.size() >= 2 && gens[0].y == 0 && gens[0].x != 0);
        V u{iabs(gens[0].x), 0}, v{0, 0};
        for (size_t i = 1; i < gens.size(); i++) {
            V w = gens[i];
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
        // Gauss reduction for q
        while (true) {
            if (q(u) > q(v)) swap(u, v);
            if (p(u, v) > 0) v = vneg(v);
            i128 d = q(u), pp = -p(u, v);
            if (pp <= d) break;
            i128 k = (pp + d) / (2 * d);
            CHECK(k >= 1);
            v = vadd(v, vsc(u, k));
        }
        CHECK(q(u) >= 1 && q(u) <= q(v) && -p(u, v) <= q(u) && p(u, v) <= 0);
        ray[0] = u; ray[1] = vadd(u, v); ray[2] = v; ray[3] = vneg(u);
    }
};

static vector<V> products(const vector<V>& A, const vector<V>& B) {
    vector<V> r;
    for (V x : A) for (V y : B) r.push_back(vmul(x, y));
    // keep a horizontal generator first
    for (size_t i = 0; i < r.size(); i++) if (r[i].y == 0 && r[i].x != 0) { swap(r[0], r[i]); break; }
    return r;
}
static vector<V> powgens(i64 a, V g, int k) {  // a^{k-i} g^i
    vector<V> r;
    for (int i = 0; i <= k; i++) {
        i128 s = 1; for (int j = 0; j < k - i; j++) s = ml(s, (i128)a);
        r.push_back(vsc(vpow(g, i), s));
    }
    return r;
}

// ---------------------------------------------------------------- search state
static i64 b;            // squarefree parameter
static int K;            // height bound H = 2^K
static U256 Lb;          // bound on q_t^2 q_s^3
static i128 den;         // f = Tr(t^2 s^3) / den
static u64 kappa;        // N = kappa * q_t^2 q_s^3 - 1
static i64 filt;         // short norms must be coprime to filt
static const char* mode; // "S1", "S2a", "S2b"
static i64 cur_a, cur_B, cur_c;
static i64 nj = 1, jj = 0;
static u128 factor_g;    // short norm ^ (5-r)
static i64 m_g;          // short norm
static int r_g;          // exponent of the long vector
static u128 stop_g;
static u64 count_hit = 0, count_f1 = 0, count_retry = 0;

static void hit(i128 f, i128 qlong) {
    if (f != 1 && f != -1) return;
    ++count_f1;
    CHECK(qlong >= 1 && (u128)qlong <= stop_g);
    bool of;
    U256 M = f_s_r(factor_g, (u128)qlong, r_g, of);
    CHECK(!of && cmp(M, Lb) <= 0);
    U256 Nn = mul(M, u256(kappa), of);
    CHECK(!of);
    Nn = sub_small(Nn, 1);
    if (cmp(Nn, u256(3)) < 0) return;  // N >= 3 required
    U256 t = Nn;
    for (int i = 0; i < 3; i++) { u64 rem; t = divmod_small(t, (u64)b, rem); if (rem) return; }
    ++count_hit;
    printf("hit %s b=%lld a=%lld B=%lld c=%lld r=%d m=%lld q=%s f=%d N=%s\n", mode, b, cur_a, cur_B, cur_c, r_g,
           m_g, dec(u256((u128)qlong)).c_str(), (int)f, dec(Nn).c_str());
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
template <int d, class T> static void visit(array<T, 3> q, array<T, d + 1> f) {
    if (stop_g >= ((u128)1 << (8 * sizeof(T) - 3))) overflow<T>();
    const T stop2 = (T)(2 * stop_g);
    while (true) {
        bool pos = false, neg = false;
        for (T z : f) { pos |= z > 0; neg |= z < 0; }
        if (!pos || !neg) return;
        auto l = split<3, T>(q);
        if (q[0] > stop2) return;
        auto g = split<d + 1, T>(f);
        if (f[0] == 1 || f[0] == -1) { CHECK(q[0] % 2 == 0); hit((i128)f[0], (i128)(q[0] / 2)); }
        if (l[0] < q[2]) { swap(l, q); swap(g, f); }
        visit<d, T>(l, g);
    }
}

template <int d, class T> static void longside(const Lattice& L, V shortpt, i64 m) {
    if (gcd64(m, filt) > 1) return;
    m_g = m; r_g = d;
    u128 factor = 1;
    for (int i = 0; i < 5 - d; i++) factor = ml(factor, (u128)m);
    factor_g = factor;
    stop_g = max_root(factor, d, Lb);
    if (stop_g == 0) return;
    V c = vpow(shortpt, 5 - d);
    for (int i = 0; i < 3; i++) {
        V u = L.ray[i], v = L.ray[i + 1];
        i128 qu = L.q(u);
        if ((u128)qu > stop_g) continue;
        array<T, 3> q;
        i128 qq[3] = {ml((i128)2, qu), L.p(u, v), ml((i128)2, L.q(v))};
        for (int j = 0; j < 3; j++) { q[j] = (T)qq[j]; if ((i128)q[j] != qq[j]) overflow<T>(); }
        array<T, d + 1> f;
        for (int j = 0; j <= d; j++) {
            i128 z = vtr(vmul(vmul(c, vpow(u, d - j)), vpow(v, j)));
            CHECK(z % den == 0);
            z /= den;
            f[j] = (T)z;
            if ((i128)f[j] != z) overflow<T>();
        }
        hit((i128)f[0], qu);
        visit<d, T>(q, f);
    }
}

template <int d> static void search(const Lattice& S, const Lattice& L, u128 cut) {
    for (int i = 0; i < 3; i++) {
        V u = S.ray[i], v = S.ray[i + 1];
        i128 qu = S.q(u), puv = S.p(u, v), qv = S.q(v);
        for (i64 j = 1 + jj; (u128)ml(qu, (i128)j * j) <= cut; j += nj)
            for (i64 k = 0;; k++) {
                // q(ju+kv) = j^2 q(u) + 2jk q(u,v) + k^2 q(v), and puv = 2 q(u,v)
                i128 m = ad(ad(ml(qu, (i128)j * j), ml(puv, (i128)j * k)), ml(qv, (i128)k * k));
                if ((u128)m > cut) break;
                if (gcd64(j, k) == 1) {
                    V w = vadd(vsc(u, j), vsc(v, k));
                    CHECK(S.q(w) == m);
                    // 64-bit arrays first; on any 64-bit overflow redo this short vector in 128 bits.
                    // (Hits printed before the overflow are printed again; duplicates are harmless.)
                    try { longside<d, i64>(L, w, (i64)m); }
                    catch (Narrow&) { ++count_retry; longside<d, i128>(L, w, (i64)m); }
                }
            }
    }
}

// floor(2^K / b^3), then Lb = floor((that + 1) / kappa)
static U256 bound_for(i64 bb, u64 kap) {
    U256 x = pow2(K);
    u64 rem;
    for (int i = 0; i < 3; i++) x = divmod_small(x, (u64)bb, rem);
    x = add_small(x, 1);
    x = divmod_small(x, kap, rem);
    return x;
}

static void run_one(const char* md, const vector<V>& tg, i128 te, const vector<V>& sg, i128 se, i128 dn, u64 kap, i64 fl) {
    mode = md; den = dn; kappa = kap; filt = fl;
    Lb = bound_for(b, kap);
    // b^3 <= N  (b | h, h >= b)  requires kappa*Lb - 1 >= b^3 (otherwise nothing to do)
    {
        bool of; U256 nmax = mul(Lb, u256(kap), of); CHECK(!of);
        U256 b3 = u256((u128)b * b * b);
        if (cmp(nmax, add_small(b3, 1)) < 0) return;
    }
    Lattice t(tg, te), s(sg, se);
    u128 cut = max_root(1, 5, Lb);
    search<3>(t, s, cut);
    search<2>(s, t, cut);
}

int main(int argc, char** argv) {
    if (argc != 9) die("usage: search137 FAMILY K al ah bl bh jj nj");
    char fam = argv[1][0];
    K = atoi(argv[2]);
    i64 al = atoll(argv[3]), ah = atoll(argv[4]), bl = atoll(argv[5]), bh = atoll(argv[6]);
    jj = atoll(argv[7]); nj = atoll(argv[8]);
    CHECK(fam == 'A' || fam == 'B');
    CHECK(20 <= K && K <= 140);
    CHECK(1 <= al && al <= ah && 1 <= bl && bl <= bh && 0 <= jj && jj < nj && nj <= 1024);
    // b^6 <= 2^K
    CHECK(bh <= (1LL << 24));
    vector<char> skip(bh + 1, 0);  // odd multiples of odd squares
    for (i64 i = 3; i * i <= bh; i += 2)
        for (i64 j = i * i; j <= bh; j += 2 * i * i) skip[j] = 1;
    auto b6ok = [&](i64 bb) { bool of; U256 v = f_s_r(1, (u128)bb, 6, of); return !of && cmp(v, pow2(K)) <= 0; };
    if (fam == 'A') {
        Tt = 0;
        for (i64 a = al; a <= ah && 3 * a * a <= 4 * bh; a++)
            for (i64 x = 0; 2 * x <= a; x++)
                for (i64 c = max(a, (bl + x * x + a - 1) / a);; c++) {
                    b = a * c - x * x;
                    if (b > bh) break;
                    if (b < bl || b % 4 != 1 || skip[b] || gcd64(gcd64(a, 2 * x), c) > 1) continue;
                    if (!b6ok(b)) continue;
                    Nth = b;
                    cur_a = a; cur_B = 2 * x; cur_c = c;
                    V g{x, 1}, gb = vconj(g);
                    vector<V> I = {{2, 0}, {1, 1}};
                    i128 a2 = (i128)a * a, a3 = a2 * a, a6 = a3 * a3;
                    run_one("S1", powgens(a, g, 3), a3, products(I, powgens(a, gb, 2)), 2 * a2, 4 * a6, 2, 2 * b);
                }
    } else {
        Tt = 1;
        for (i64 a = al; a <= ah && 3 * a * a <= bh; a++)
            for (i64 B = -a; B <= a; B++) {
                if ((B & 1) == 0) continue;
                for (i64 c = max(a, (bl + B * B + 4 * a - 1) / (4 * a));; c++) {
                    b = 4 * a * c - B * B;
                    if (b > bh) break;
                    CHECK(b % 4 == 3);
                    if (b < bl || skip[b] || gcd64(gcd64(a, B), c) > 1) continue;
                    if (!b6ok(b)) continue;
                    Nth = (1 + b) / 4;
                    cur_a = a; cur_B = B; cur_c = c;
                    i64 x = (B - 1) / 2;  // B = 2x+1
                    CHECK(2 * x + 1 == B);
                    V g{x, 1}, gb = vconj(g);
                    i128 a2 = (i128)a * a, a3 = a2 * a, a6 = a3 * a3;
                    if (B > 0) run_one("S2a", powgens(a, g, 3), a3, powgens(a, gb, 2), a2, a6, 4, b);
                    if (b % 8 == 7) {
                        vector<V> q = {{2, 0}, {0, 1}};       // (2, th)
                        vector<V> qb = {{2, 0}, {1, -1}};     // (2, 1 - th) = conj
                        run_one("S2b", products(qb, powgens(a, g, 3)), 2 * a3, products(q, powgens(a, gb, 2)), 2 * a2,
                                4 * a6, 8, 2 * b);
                    }
                }
            }
    }
    printf("passed %llu f1=%llu retry=%llu\n", count_hit, count_f1, count_retry);
    return 0;
}
