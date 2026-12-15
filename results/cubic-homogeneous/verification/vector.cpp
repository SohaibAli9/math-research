// Fast snarkhunter filter for cubic graphs on at most 28 vertices.
// One AVX-512 byte per vertex holds the four-colour domain.
// All acceptances are checked independently against the raw generator rows.
// Any graph lacking a verified colouring or a prism certificate is emitted.
#include <bit>
#include <cstdint>
#include <cstdio>
#include <immintrin.h>
#include <stdexcept>
using namespace std;

using Vec = __m256i;
using Byte = unsigned char;
using Row = Byte[4];
static uint64_t count_all = 0, sat = 0, prisms = 0;
static int order = 0;

struct Search {
    Vec i, j, k;
    unsigned active;
    uint64_t rounds = 0;
    const Row *rows;
    int n;
    Vec answer;
    bool prism = false;

    Vec neighbours(Vec x) const {
        return _mm256_ternarylogic_epi32(_mm256_permutexvar_epi8(i, x),
                                         _mm256_permutexvar_epi8(j, x),
                                         _mm256_permutexvar_epi8(k, x), 0xfe);
    }
    bool has_prism() const {
        unsigned adj[32] = {};
        for (int u = 0; u < n; u++)
            for (int l = 0; l < 3; l++)
                adj[u] |= 1u << rows[u][l];
        for (int a = 0; a < n; a++)
            for (int p = 0; p < 3; p++)
                for (int q = p + 1; q < 3; q++) {
                    int b = rows[a][p], c = rows[a][q];
                    if (b < a || c < a || !(adj[b] & (1u << c)))
                        continue;
                    unsigned tri = 1u << a | 1u << b | 1u << c;
                    unsigned out = (adj[a] | adj[b] | adj[c]) & ~tri;
                    if (popcount(out) != 3)
                        continue;
                    for (unsigned r = out; r; r &= r - 1) {
                        int z = countr_zero(r);
                        unsigned ends = adj[z] & out;
                        if (popcount(ends) != 2)
                            continue;
                        int x = countr_zero(ends), y = countr_zero(ends & (ends - 1));
                        if (adj[x] & adj[y] & ~(out | tri))
                            return true;
                    }
                }
        return false;
    }
    bool solve(Vec d) {
        const Vec one = _mm256_set1_epi8(1), two = _mm256_set1_epi8(2),
                  zero = _mm256_setzero_si256();
        for (;;) {
            if (++rounds == 80 && has_prism()) {
                prism = true;
                return false;
            }
            // Use only singleton domains. Repeated rounds handle all implications.
            unsigned fixed = _mm256_cmpeq_epi8_mask(_mm256_popcnt_epi8(d), one) & active;
            Vec known = _mm256_maskz_mov_epi8(fixed, d);
            Vec a = _mm256_permutexvar_epi8(i, known), b = _mm256_permutexvar_epi8(j, known),
                c = _mm256_permutexvar_epi8(k, known);
            Vec used = _mm256_ternarylogic_epi32(a, b, c, 0xfe);
            Vec size = _mm256_popcnt_epi8(used);
            Vec same = _mm256_ternarylogic_epi32(a, b, c, 0x80);
            unsigned invalid =
                (_mm256_cmpgt_epi8_mask(size, two) | _mm256_test_epi8_mask(same, same)) & active;
            if (invalid)
                return false;
            d = _mm256_andnot_si256(used, d);
            // A repeated colour is forbidden to the remaining neighbour.
            // Two distinct colours forbid their complement. A completed row
            // has no unresolved neighbour, so cannot impose a spurious ban.
            Vec twice = _mm256_ternarylogic_epi32(a, b, c, 0xe8);
            Vec banned = _mm256_mask_mov_epi8(twice, _mm256_cmpeq_epi8_mask(size, two),
                                              _mm256_xor_si256(used, _mm256_set1_epi8(-1)));
            d = _mm256_mask_mov_epi8(d, ~fixed, _mm256_andnot_si256(neighbours(banned), d));
            Vec newsize = _mm256_popcnt_epi8(d);
            if (_mm256_cmpeq_epi8_mask(d, zero) & active)
                return false;
            if (fixed == active) {
                answer = d;
                return true;
            }
            unsigned updated = _mm256_cmpeq_epi8_mask(newsize, one) & active;
            // Newly forced vertices can propagate in the next round.
            // Branch only at a vertex that still has at least two choices.
            if (updated == active)
                continue;
            unsigned which = _mm256_cmpeq_epi8_mask(newsize, two) & active;
            if (!which) {
                which = _mm256_cmpeq_epi8_mask(newsize, _mm256_set1_epi8(3)) & active;
                if (!which)
                    which = active & ~updated;
            }
            unsigned slot = which & -which;
            unsigned choices =
                _mm_cvtsi128_si32(_mm256_castsi256_si128(_mm256_maskz_compress_epi8(slot, d))) & 15;
            while (choices) {
                unsigned x = choices & -choices;
                choices ^= x;
                Vec child = _mm256_mask_set1_epi8(d, slot, x);
                if (!choices) {
                    d = child;
                    break;
                }
                if (solve(child))
                    return true;
                if (prism)
                    return false;
            }
        }
    }
    // The generator has three neighbours and a padding byte per vertex.
    void read() {
        alignas(32) Byte a[32] = {}, b[32] = {}, c[32] = {};
        for (int v = 0; v < n; v++) {
            a[v] = rows[v][0];
            b[v] = rows[v][1];
            c[v] = rows[v][2];
        }
        i = _mm256_load_si256((Vec *)a);
        j = _mm256_load_si256((Vec *)b);
        k = _mm256_load_si256((Vec *)c);
        active = (1u << n) - 1;
        const Vec labels =
            _mm256_setr_epi8(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
                             20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31);
        auto valid_index = [&](Vec p) {
            return _mm256_cmplt_epu8_mask(p, _mm256_set1_epi8(n)) &
                   _mm256_cmpneq_epi8_mask(p, labels);
        };
        unsigned ok = valid_index(i) & valid_index(j) & valid_index(k) &
                      _mm256_cmpneq_epi8_mask(i, j) & _mm256_cmpneq_epi8_mask(j, k) &
                      _mm256_cmpneq_epi8_mask(i, k);
        auto symmetric = [&](Vec p) {
            return _mm256_cmpeq_epi8_mask(labels, _mm256_permutexvar_epi8(p, i)) |
                   _mm256_cmpeq_epi8_mask(labels, _mm256_permutexvar_epi8(p, j)) |
                   _mm256_cmpeq_epi8_mask(labels, _mm256_permutexvar_epi8(p, k));
        };
        ok &= symmetric(i) & symmetric(j) & symmetric(k);
        if ((ok & active) != active)
            throw runtime_error("invalid incidence");
    }
    bool run() {
        read();
        Vec d = _mm256_set1_epi8(15);
        d = _mm256_mask_set1_epi8(d, 1, 1);
        d = _mm256_mask_set1_epi8(d, 1u << rows[0][0], 2);
        return solve(d);
    }
    bool valid() const {
        alignas(32) Byte c[32];
        _mm256_store_si256((Vec *)c, answer);
        for (int v = 0; v < n; v++) {
            unsigned h = c[v];
            if (!has_single_bit(h) || h > 8)
                return false;
            unsigned used = c[rows[v][0]] | c[rows[v][1]] | c[rows[v][2]];
            if ((h & used) || popcount(used) != 2)
                return false;
        }
        return true;
    }
};

extern "C" int audit_graph(const Row *rows, int n) {
    if (n < 4 || n > 28 || (order && order != n))
        throw runtime_error("order");
    order = n;
    if (++count_all % 50000000 == 0)
        fprintf(stderr, "progress %llu\n", (unsigned long long)count_all);
    Search s;
    s.rows = rows;
    s.n = n;
    if (s.run()) {
        if (!s.valid())
            throw runtime_error("invalid witness");
        ++sat;
        return 0;
    }
    if (s.prism || s.has_prism()) {
        ++prisms;
        return 0;
    }
    return 1;
}
extern "C" void audit_summary() {
    fprintf(stderr, "n=%d total=%llu checked_witness=%llu prism=%llu remaining=%llu\n", order,
            (unsigned long long)count_all, (unsigned long long)sat, (unsigned long long)prisms,
            (unsigned long long)(count_all - sat - prisms));
}
