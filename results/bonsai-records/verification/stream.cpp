// Emit all tree record-count polynomials through order 20, as native uint64_t.
// A forest is a concatenation of parenthesized trees, with bits 1=open, 0=close.
// Plain C++17. Arithmetic on intermediate coefficients is modulo 2^64.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
constexpr int N = 20;
constexpr U counts[] = {0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842,
    4766, 12486, 32973, 87811, 235381, 634847, 1721159, 4688676, 12826228};
using Row = std::array<U, N + 1>;
using Table = std::array<Row, N + 1>;

// A[j][k] = j! [y^j z^k] f_F(1+y,-z). Only k<=j is stored.
int bound;
bool discard = false;
bool only = false;
Table choose{};
Table ratios{};
Row seen{};

struct Tree {
    int n;
    U code;
    Table A;
};
std::vector<Tree> small;

U enclose(U code, int n) {
    return (U(2) << (2 * n)) | (code << 1);
}

void graft(Table& dest, const Table& a, int n) {
    dest[0][0] = 1;
    for (int j = 1; j <= n + 1; ++j) {
        for (int k = 0; k <= j; ++k) {
            U x = j <= n ? a[j][k] : 0;
            if (k < j) x += U(j) * a[j - 1][k];
            if (k) x += a[j - 1][k - 1];
            dest[j][k] = x;
        }
    }
}

void multiply(Table& dest, const Table& a, int n, const Tree& t) {
    for (int j = 0; j <= n + t.n; ++j) {
        std::fill_n(dest[j].begin(), j + 1, U(0));
    }
    for (int h = 0; h <= t.n; ++h) {
        for (int i = 0; i <= n; ++i) {
            for (int l = 0; l <= h; ++l) {
                const U c = choose[i + h][h] * t.A[h][l];
                for (int k = 0; k <= i; ++k) {
                    dest[i + h][k + l] += c * a[i][k];
                }
            }
        }
    }
}

// Build the possible smallest components of a forest with at least two trees.
void build_branches(int target, int n, U code, int first, const Table& a) {
    if (n == target - 1) {
        Tree t{target, enclose(code, n), {}};
        graft(t.A, a, n);
        small.push_back(t);
        return;
    }
    for (int id = first; id < int(small.size()); ++id) {
        const int size = small[id].n;
        if (n + size >= target) break;
        Table next;
        multiply(next, a, n, small[id]);
        build_branches(target, n + size, (code << (2 * size)) | small[id].code, id, next);
    }
}

int id_for(int n, U code) {
    if (n > (bound - 1) / 2) return int(small.size());
    const auto it = std::lower_bound(small.begin(), small.end(), code,
        [](const Tree& t, U c) { return t.code < c; });
    if (it == small.end() || it->code != code) throw std::logic_error("branch code");
    return int(it - small.begin());
}

// F has n vertices. Output [code of B(F), coefficients of t^1 ... t^(n+1)].
void emit(int n, U tree_code, const Table& a) {
    ++seen[n + 1];
    if (only && n + 1 != bound) return;
    Row record{};
    record[0] = tree_code;
    for (int j = 0; j <= n; ++j) {
        U factor = ratios[n + 1][j + 1];
        if (j % 2) factor = -factor;
        for (int k = 0; k <= j; ++k) {
            record[k + 1] += factor * a[j][k];
        }
    }
    U left = ratios[n + 1][0];
    for (int k = 0; k <= n; ++k) {
        if (k % 2) record[k + 1] = -record[k + 1];
        if (!record[k + 1] || record[k + 1] > left) throw std::logic_error("coefficient");
        left -= record[k + 1];
    }
    if (left != 0 || record[1] != ratios[n][0]) throw std::logic_error("normalization");
    if (!discard && std::fwrite(record.data(), sizeof(U), n + 2, stdout) != std::size_t(n + 2))
        throw std::runtime_error("write failed");
}

// Every nonempty forest is uniquely a single graft or a smallest tree plus
// a nonempty forest of trees at least as large in the fixed total order.
void visit(int n, U code, int smallest, const Table& a) {
    const U top = enclose(code, n);
    emit(n, top, a);
    if (n + 1 >= bound) return;
    Table next;
    graft(next, a, n);
    visit(n + 1, top, id_for(n + 1, top), next);
    for (int id = 0; id <= smallest && id < int(small.size()); ++id) {
        const Tree& t = small[id];
        if (n + t.n >= bound) break;
        multiply(next, a, n, t);
        visit(n + t.n, (t.code << (2 * n)) | code, id, next);
    }
}

int main(int argc, char** argv) {
    bound = argc > 1 ? std::atoi(argv[1]) : 0;
    if (bound < 1 || bound > N || argc > 3) {
        std::fprintf(stderr, "usage: stream BOUND [discard|only]\n");
        return 2;
    }
    if (argc == 3) {
        const std::string mode(argv[2]);
        discard = mode == "discard";
        only = mode == "only";
        if (!only && !discard) return 2;
    }
    for (int n = 0; n <= N; ++n) {
        choose[n][0] = choose[n][n] = ratios[n][n] = 1;
        for (int j = 1; j < n; ++j) choose[n][j] = choose[n-1][j-1] + choose[n-1][j];
        for (int j = n; j > 0; --j) ratios[n][j-1] = ratios[n][j] * U(j);
    }
    Table empty{};
    empty[0][0] = 1;
    for (int n = 1; n <= (bound - 1) / 2; ++n) {
        const auto start = small.size();
        build_branches(n, 0, 0, 0, empty);
        if (small.size() - start != counts[n]) throw std::logic_error("table size");
        std::sort(small.begin() + start, small.end(),
                  [](const Tree& x, const Tree& y) { return x.code < y.code; });
    }
    visit(0, 0, -1, empty);
    U total = 0;
    for (int n = 1; n <= bound; ++n) {
        if (seen[n] != counts[n]) throw std::logic_error("tree count");
        total += seen[n];
    }
    std::fprintf(stderr, "PASS stream %s order %d, %llu trees\n",
                 only ? "at" : "through", bound,
                 static_cast<unsigned long long>(only ? seen[bound] : total));
}
