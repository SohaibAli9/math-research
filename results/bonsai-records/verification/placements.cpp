// Necessary conditions on two distinct base forests under a common
// sequence of arbitrary side forests and grafts. Read 'stream m+1 only'.
// Each output row is m, two enclosing tree codes, a, N. Zeros in both
// last fields denote a pair needing unrestricted symbolic checks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr U num_forests[] = {1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842,
    4766, 12486, 32973, 87811, 235381, 634847, 1721159, 4688676, 12826228};
constexpr U P = (U(1) << 61) - 1;
constexpr int MAX_N = 1600;
int m, upper, a;
U inv[MAX_N];
U flats = 0, mean_pairs = 0, tested = 0, kept = 0, tests = 0;

U add(U x, U y) {
    U v = x + y;
    return v >= P ? v - P : v;
}

struct Row {
    U code, lead, w;
    int mask, sum;
};

struct Profile {
    std::array<U, 19> parts{};
    std::array<int, 19> size{};
    int count = 0;
    explicit Profile(U code) {
        int stack[19], k = 0, depth = 0, start = 0;
        for (int i = 2*m; i > 0; --i) {
            if ((code >> i) & 1) {
                if (!depth) start = i;
                stack[depth++] = k++;
            } else {
                --depth;
                size[stack[depth]] = k - stack[depth];
                if (!depth) parts[count++] = (code >> i) & ((U(1) << (start-i+1)) - 1);
            }
        }
        if (depth || k != m) throw std::logic_error("parse");
    }
    bool disjoint(const Profile& b) const {
        int i = 0, j = 0;
        while (i < count && j < b.count) {
            if (parts[i] == b.parts[j]) return false;
            if (parts[i] < b.parts[j]) ++i;
            else ++j;
        }
        return true;
    }
    U moment(int n) const {
        U v = 0;
        for (int i = 0; i < m; ++i) v = add(v, inv[n-size[i]]);
        return v;
    }
};

void retain(const Row& x, const Row& y, int h, int n) {
    ++kept;
    std::printf("%d %llu %llu %d %d\n", m, (unsigned long long)x.code,
                (unsigned long long)y.code, h, n);
}

// x and y have equal leading coefficient and different total depths.
// The first noncancelled reversed coefficient requires
// v/u = product_i S_i/(S_i-1), for m<S_1<...<S_a=N.
void test(const Row& x, const Row& y) {
    ++mean_pairs;
    if (y.w <= x.w) return;
    const int d = y.sum - x.sum;
    const U u = m * (y.w - x.w), v = x.lead * U(d);
    if (v <= u) return;
    int high = m + upper/d;
    int low = m + a;
    if (low > high) return;
    // Smallest product for fixed N,a is N/(N-a). Largest takes
    // S_1,...,S_(a-1) as small as possible and S_a=N.
    const Wide bottom = (Wide(v)*a + v-u-1)/(v-u);
    if (bottom > U(high)) return;
    low = std::max(low, int(bottom));
    const Wide lhs = Wide(v)*m, rhs = Wide(u)*(m+a-1);
    if (lhs > rhs) high = int(std::min(Wide(high), lhs/(lhs-rhs)));
    if (low > high) return;
    const Profile f(x.code), g(y.code);
    if (!f.disjoint(g)) return;
    for (int n = low; n <= high; ++n) {
        ++tested;
        if (f.moment(n) == g.moment(n)) retain(x, y, a, n);
    }
}

// Encode a sorted depth list by the positions where the depth increases.
// All compositions of m occur in this (possibly overinclusive) sieve.
struct Slot { U value = 0; int depth_sum = 0; int head = -1; };
std::vector<Slot> slots;
std::vector<int> bucket;
bool useful;
U hash_value(U x) {
    x ^= x >> 30; x *= 0xbf58476d1ce4e5b9ull;
    x ^= x >> 27; x *= 0x94d049bb133111ebull;
    return x ^ (x >> 31);
}
void profiles(int used, int depth, int sum, int mask, U residue) {
    if (used == m) {
        const U mask_bits = slots.size() - 1;
        U j = hash_value(residue) & mask_bits;
        while (slots[j].depth_sum && slots[j].value != residue)
            j = (j+1) & mask_bits;
        auto& slot = slots[j];
        if (!slot.depth_sum) slot = {residue, sum, -1};
        else if (slot.depth_sum != sum) {
            useful = true;
            slot.depth_sum = -1;
        }
        bucket[mask] = int(j);
        return;
    }
    profiles(used+1, depth, sum+depth, mask, add(residue, inv[a+depth]));
    profiles(used+1, depth+1, sum+depth+1, mask | (1 << (used-1)),
             add(residue, inv[a+depth+1]));
}

struct Group { int first, end, next; };
int main(int argc, char** argv) {
    m = argc == 2 ? std::atoi(argv[1]) : 0;
    if (m < 2 || m > 19) return 2;
    upper = m*(m-1)*(m-1)/4;
    if (m + upper >= MAX_N) return 2;
    inv[1] = 1;
    for (int j = 2; j < MAX_N; ++j) {
        inv[j] = P - Wide(P/j) * inv[P%j] % P;
        if (Wide(j)*inv[j] % P != 1) throw std::logic_error("inverse");
    }
    std::vector<Row> rows;
    rows.reserve(num_forests[m]);
    U row[21];
    while (std::fread(row, sizeof(U), m+2, stdin) == std::size_t(m+2)) {
        int depth = 0, sum = 0, levels[20]{};
        for (int i = 2*m; i > 0; --i) {
            if ((row[0] >> i) & 1) {
                if (++depth > m) return 3;
                sum += depth;
                ++levels[depth];
            } else if (--depth < 0) return 3;
        }
        int mask = 0;
        for (int i = 1, k = 0; i < m && levels[i+1]; ++i) {
            k += levels[i];
            mask |= 1 << (k-1);
        }
        const U numer = row[m] + U(sum)*row[m+1];
        if (depth || numer % (m+1)) throw std::logic_error("top coefficient");
        rows.push_back({row[0], row[m+1], numer/(m+1), mask, sum});
    }
    if (rows.size() != num_forests[m]) throw std::logic_error("row count");
    const int size = int(rows.size());
    std::sort(rows.begin(), rows.end(), [](const Row& x, const Row& y) {
        if (x.lead != y.lead) return x.lead < y.lead;
        if (x.sum != y.sum) return x.sum < y.sum;
        if (x.w != y.w) return x.w < y.w;
        return x.code < y.code;
    });
    for (int i = 0; i < size;) {
        int j = i + 1;
        while (j < size && rows[j].lead == rows[i].lead && rows[j].sum == rows[i].sum
               && rows[j].w == rows[i].w) ++j;
        for (int u = i; u < j; ++u) for (int v = u+1; v < j; ++v) {
            ++flats;
            if (Profile(rows[u].code).disjoint(Profile(rows[v].code)))
                retain(rows[u], rows[v], 0, 0);
        }
        i = j;
    }
    const U flat_kept = kept;
    std::sort(rows.begin(), rows.end(), [](const Row& x, const Row& y) {
        if (x.lead != y.lead) return x.lead < y.lead;
        if (x.sum != y.sum) return x.sum < y.sum;
        if (x.mask != y.mask) return x.mask < y.mask;
        return x.code < y.code;
    });
    std::vector<Group> groups;
    groups.reserve(rows.size());
    for (int i = 0; i < size;) {
        int j = i+1;
        while (j < size && rows[j].lead == rows[i].lead && rows[j].mask == rows[i].mask)
            ++j;
        groups.push_back({i, j, -1});
        i = j;
    }
    slots.resize(1 << m);
    bucket.resize(1 << (m-1));
    for (a = 1; a <= upper; ++a) {
        std::fill(slots.begin(), slots.end(), Slot{});
        useful = false;
        profiles(1, 1, 1, 0, inv[a+1]);
        if (!useful) continue;
        ++tests;
        for (int i = 0; i < int(groups.size()); ++i) {
            Group& cur = groups[i];
            const Row& y = rows[cur.first];
            Slot& slot = slots[bucket[y.mask]];
            if (slot.depth_sum != -1) continue;
            cur.next = slot.head;
            slot.head = i;
            for (int j = cur.next; j >= 0; j = groups[j].next) {
                const Group& old = groups[j];
                const Row& x = rows[old.first];
                if (x.lead != y.lead) break;
                if (x.sum == y.sum) continue;
                if (a * (y.sum - x.sum) > int(upper)) continue;
                for (int u = old.first; u < old.end; ++u)
                    for (int v = cur.first; v < cur.end; ++v)
                        test(rows[u], rows[v]);
            }
        }
    }
    std::fprintf(stderr, "m=%d forests=%d flat=%llu flat_kept=%llu "
        "active_depths=%llu mean_pairs=%llu size_tests=%llu kept=%llu\n", m, size,
        (unsigned long long)flats, (unsigned long long)flat_kept, (unsigned long long)tests,
        (unsigned long long)mean_pairs, (unsigned long long)tested, (unsigned long long)kept);
}
