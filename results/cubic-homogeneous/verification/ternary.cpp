// Cross-check the no-cut-vertex part of TERNARY.md with all offsets.
// Each column has three entries equal to +1 or -1. Scale its first
// nonzero entry to +1. Sort columns and remove proportional copies.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

using Vector = array<int, 6>;
using Table = array<uint8_t, 729>;
struct Column {
    Vector entry;
    unsigned support;
    array<unsigned short, 729> add, subtract;
};

struct Check {
    int m, q;
    vector<Column> columns;
    const Column *curr[4];
    int64_t total = 0, constant_count = 0, impossible = 0;
    explicit Check(int dimension) : m(dimension), q(1) {
        for (int i = 0; i < m; i++)
            q *= 3;
        for (int j = 1; j < q; j++) {
            auto c = digits(j);
            unsigned support = 0;
            for (int i = 0; i < m; i++)
                if (c[i])
                    support |= 1u << i;
            if (popcount(support) != 3 || c[countr_zero(support)] != 1)
                continue;
            Column col{c, support, {}, {}};
            for (int x = 0; x < q; x++) {
                int a = 0, b = 0;
                auto d = digits(x);
                for (int i = m - 1; i >= 0; i--) {
                    a = 3 * a + (d[i] + c[i]) % 3;
                    b = 3 * b + (d[i] + 2 * c[i]) % 3;
                }
                col.add[x] = a;
                col.subtract[x] = b;
            }
            columns.push_back(col);
        }
    }
    Vector digits(int x) const {
        Vector z{};
        for (int i = 0; i < m; i++) {
            z[i] = x % 3;
            x /= 3;
        }
        return z;
    }
    bool robust(int k) const {
        unsigned adj[6]{};
        for (int i = 0; i < k; i++) {
            int b = curr[i]->support;
            for (int v = 0; v < m; v++)
                if (b >> v & 1)
                    adj[v] |= b;
        }
        unsigned full = (1u << m) - 1;
        for (int removed = 0; removed < m; removed++) {
            unsigned wanted = full ^ (1u << removed);
            unsigned seen = wanted & -wanted;
            while (true) {
                unsigned next = seen;
                for (unsigned bits = seen; bits; bits &= bits - 1)
                    next |= adj[countr_zero(bits)];
                next &= wanted;
                if (next == seen)
                    break;
                seen = next;
            }
            if (seen != wanted)
                return false;
        }
        return true;
    }
    // Predict the homogeneous obstructions by incidence shape and
    // coefficients alone. The auxiliary span table gives the rank.
    bool homogeneous(int k, int rank) const {
        if (m == 4) {
            if (rank != 2)
                return false;
            for (int x = 0; x < m; x++)
                for (int y = 0; y < x; y++)
                    for (int a : {1, 2}) {
                        bool same = true;
                        for (int j = 0; j < k; j++)
                            same &= curr[j]->entry[x] == a * curr[j]->entry[y] % 3;
                        if (same)
                            return false;
                    }
            return true;
        }
        if (m != 6 || (k != 3 && k != 4))
            return false;
        unsigned edges = 0;
        int signs = 1;
        for (int r = 0; r < m; r++) {
            unsigned mask = 0;
            int local = 1;
            for (int i = 0; i < k; i++) {
                int t = curr[i]->entry[r];
                if (t) {
                    mask |= 1u << i;
                    local = local * t % 3;
                }
            }
            if (popcount(mask) == 1 && k == 3)
                continue;
            if (popcount(mask) != 2 || (edges >> mask & 1))
                return false;
            edges |= 1u << mask;
            signs = signs * local % 3;
        }
        if (k == 3)
            return popcount(edges) == 3 && signs == 2;
        // A complete set of pair rows is switchable to differences
        // exactly when its kernel contains a nonzero vector. In this
        // connected support graph such a vector has no zero entries.
        return popcount(edges) == 6 && rank == 3;
    }
    void visit(int start, int k, const Table &sol, const Table &span) {
        if (k && robust(k)) {
            ++total;
            constant_count += q;
            int rank = 0;
            for (int size = count(span.begin(), span.begin() + q, 1); size > 1; size /= 3)
                ++rank;
            bool blocked = homogeneous(k, rank);
            for (int b = 0; b < q; b++) {
                bool fail = blocked && span[b];
                if (m == 3 && k == 1) {
                    unsigned used = 0;
                    auto off = digits(b);
                    for (int i = 0; i < m; i++)
                        used |= 1u << (off[i] * curr[0]->entry[i] % 3);
                    fail = used == 7;
                }
                if (fail == bool(sol[b]))
                    throw runtime_error("classification mismatch");
                impossible += fail;
            }
        }
        if (k == 4)
            return;
        for (int i = start; i < (int)columns.size(); i++) {
            auto &x = columns[i];
            curr[k] = &x;
            Table a{}, b{};
            // Try all three coefficients of the new column for each
            // of the offsets. This recurrence is independent of the proof.
            for (int j = 0; j < q; j++) {
                a[j] = sol[j] | sol[x.add[j]] | sol[x.subtract[j]];
                b[j] = span[j] | span[x.add[j]] | span[x.subtract[j]];
            }
            visit(i + 1, k + 1, a, b);
        }
    }
    void run() {
        Table sol{}, span{};
        span[0] = 1;
        for (int x = 0; x < q; x++) {
            auto c = digits(x);
            sol[x] = find(c.begin(), c.begin() + m, 0) == c.begin() + m;
        }
        visit(0, 0, sol, span);
        cout << "PASS rows=" << m << " matrices=" << total << " offsets=" << constant_count
             << " impossible=" << impossible << endl;
    }
};
int main() {
    for (int m = 3; m <= 6; m++)
        Check(m).run();
}
