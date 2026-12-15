// Read 'stream m+1 only'. Screen all pairs of order-m forests for equality
// after grafting a common positive number of roots. Emit unresolved pairs.
// Requires C++17 and the GCC/Clang 128-bit integer extension.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
using Wide = __int128_t;
constexpr U num_forests[] = {1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842,
    4766, 12486, 32973, 87811, 235381, 634847, 1721159, 4688676};
U binom[20][20];

// E(j,k) = (m-j)! [y^(m-j) z^(m-j-k)] f_F(1+y,-z), j+k <= 2.
// For m<=18 the entries are bounded by 18! times binom(18,2).
struct Top {
    U m = 0, e00 = 1, e01 = 0, e10 = 0, e02 = 0, e11 = 0, e20 = 0;
    Top graft() const {
        return {m + 1, e00, e01 + (m + 1) * e00, e10 + e00,
                e02 + (m + 1) * e01, e11 + e01 + m * e10, e20 + e10};
    }
    Top times(const Top& b) const {
        if (!m) return b;
        const U n = m + b.m;
        const U w = binom[n][m], w10 = binom[n-1][m-1], w01 = binom[n-1][m];
        return {n, w * e00 * b.e00, w * (e01 * b.e00 + e00 * b.e01),
                w10 * e10 * b.e00 + w01 * e00 * b.e10,
                w * (e02 * b.e00 + e01 * b.e01 + e00 * b.e02),
                w10 * (e11 * b.e00 + e10 * b.e01)
                  + w01 * (e01 * b.e10 + e00 * b.e11),
                (m >= 2 ? binom[n-2][m-2] * e20 * b.e00 : 0)
                  + binom[n-2][m-1] * e10 * b.e10
                  + (b.m >= 2 ? binom[n-2][m] * e00 * b.e20 : 0)};
    }
};

struct Forest {
    U code;
    I L, h, w, a, b, c;
    bool operator<(const Forest& y) const {
        return L != y.L ? L < y.L : w != y.w ? w < y.w : code < y.code;
    }
};

Forest read_tree(int m, const U* row) {
    // Drop the enclosing root bits. Parse independent left-to-right products.
    U code = row[0];
    Top stack[20];
    int k = 0;
    for (int i = 2 * m; i > 0; --i) {
        if ((code >> i) & 1) {
            if (++k > m) throw std::logic_error("code depth");
            stack[k] = {};
        } else {
            if (k == 0) throw std::logic_error("code balance");
            Top child = stack[k--].graft();
            stack[k] = stack[k].times(child);
        }
    }
    auto x = stack[0];
    const U n = m + 1;
    if (k || x.m != U(m) || row[n] != x.e00 || row[n-1] != n*x.e10 - x.e01
        || row[n-2] != n*(n-1)*x.e20 - n*x.e11 + x.e02)
        throw std::logic_error("independent coefficient check failed");
    return {code, I(x.e00), I(x.e01), I(x.e10), I(x.e20),
            -I(x.e20) - I(x.e11), I(x.e02)};
}

U pairs = 0, lines = 0, integers = 0, flats = 0, leftovers = 0;
int m;

void keep(const Forest& x, const Forest& y, I n) {
    ++leftovers;
    std::printf("%d %llu %llu %lld\n", m, (unsigned long long)x.code,
                (unsigned long long)y.code, (long long)n);
}

void quadratic(const Forest& x, const Forest& y, I a, I b, I c) {
    ++flats;
    if (!a) {
        if (!b) {
            if (!c) keep(x, y, 0); // all possible orders, to be checked in Python
        } else if (-c % b == 0 && -c / b > m) {
            keep(x, y, -c / b);
        }
        return;
    }
    const Wide delta = Wide(b)*b - 4*Wide(a)*c;
    if (delta < 0) return;
    I root = I(std::sqrt(static_cast<long double>(delta)));
    while (Wide(root)*root > delta) --root;
    while (Wide(root+1)*(root+1) <= delta) ++root;
    if (Wide(root)*root != delta) return;
    for (int s : {-1, 1}) {
        if (!root && s == 1) break;
        const Wide v = -Wide(b) + s*Wide(root), d = 2*Wide(a);
        if (v % d == 0 && v/d > m) keep(x, y, I(v/d));
    }
}

int main(int argc, char** argv) {
    m = argc == 2 ? std::atoi(argv[1]) : 0;
    if (m < 2 || m > 18) return 2;
    for (int n = 0; n <= 18; ++n) {
        binom[n][0] = binom[n][n] = 1;
        for (int j = 1; j < n; ++j) binom[n][j] = binom[n-1][j-1] + binom[n-1][j];
    }
    std::vector<Forest> rows;
    rows.reserve(num_forests[m]);
    U row[20];
    while (std::fread(row, sizeof(U), m+2, stdin) == std::size_t(m+2))
        rows.push_back(read_tree(m, row));
    if (rows.size() != num_forests[m]) throw std::logic_error("row count");
    std::sort(rows.begin(), rows.end());
    for (std::size_t i = 0; i < rows.size();) {
        auto j = i + 1;
        while (j < rows.size() && rows[j].L == rows[i].L) ++j;
        pairs += (j-i) * (j-i-1) / 2;
        for (auto u = i; u < j; ++u) {
            const auto& x = rows[u];
            for (auto v = u + 1; v < j; ++v) {
                const auto& y = rows[v];
                I h = y.h - x.h, w = y.w - x.w;
                if (w == 0) {
                    if (h == 0) quadratic(x, y, y.a-x.a, y.b-x.b, y.c-x.c);
                    continue;
                }
                if (h <= m*w) continue;
                ++lines;
                if (h % w) continue;
                ++integers;
                U n = U(h / w);
                // Modulo 2^64 can reject a candidate, never confirm one.
                if ((U(y.a-x.a)*n + U(y.b-x.b))*n + U(y.c-x.c) == 0)
                    keep(x, y, I(n));
            }
        }
        i = j;
    }
    std::fprintf(stderr, "m=%d forests=%zu tied_lead=%llu flat=%llu "
                 "rational_candidates=%llu integer_candidates=%llu survivors=%llu\n",
                 m, rows.size(), (unsigned long long)pairs, (unsigned long long)flats,
                 (unsigned long long)lines, (unsigned long long)integers,
                 (unsigned long long)leftovers);
}
