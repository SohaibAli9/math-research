// Read and verify a finite closure certificate for the translated
// triple lemmas or for Diwan's bound at k = 7. This implementation uses neither
// predecessor linkages nor speculative projections. Each row is checked afresh.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;

using Bits = unsigned;
using Wide = uint64_t;
using Byte = uint8_t;
using Row = array<Byte, 35>;
constexpr int M = 14; // masks on active marks
constexpr int N = 62; // vertices in an explicit continuation
constexpr Bits all = 127;

void check(bool yes, const string &reason) {
    if (!yes)
        throw runtime_error(reason);
}

constexpr int mod(int a) {
    return (a + 140) % 7;
}
int take(Bits &q) {
    int a = countr_zero(q);
    q &= q - 1;
    return a;
}
int pop(Wide &q) {
    int a = countr_zero(q);
    q &= q - 1;
    return a;
}
Bits shift(Bits q, int a) {
    a = mod(a);
    return ((q << a) | (q >> (7 - a))) & all;
}
Bits one(int x) {
    return 1U << mod(x);
}
Byte rank_of[128], orbit[128], sum_holes[128][128], turn[7][128];
void init() {
    for (Bits p = 0; p <= all; p++) {
        rank_of[p] = popcount(p);
        orbit[p] = p;
        for (int c = 0; c < 7; ++c) {
            orbit[p] = min(orbit[p], Byte(shift(p, c)));
            for (Bits r = p; r;)
                turn[c][p] |= one(c * take(r));
        }
        for (Bits q = 0; q <= all; ++q)
            for (Bits i = all ^ p; i;) {
                int x = take(i);
                for (Bits j = all ^ q; j;)
                    sum_holes[p][q] |= one(x + take(j));
            }
    }
}

struct Counts {
    Wide rows = 0, triple_rows = 0, nodes = 0, stars = 0, by_row = 0, by_triple = 0, quartets = 0,
         restored = 0;
    int width = 0, depth = 0, order = 0;
} stats;

int mode, root_rank;

// The lookup index contains no proof decisions. Matching all 27 masks includes
// the case of equality. A hash collision never suffices.
vector<Row> records;
vector<Wide> tests;
unordered_map<Wide, vector<unsigned>> groups;
unordered_set<Wide> triple_index;
Wide index4(const Row &r) {
    Wide q = 0;
    for (int i = 0; i < 4; i++)
        q = 8 * q + r[i];
    for (int i = 8; i < 32; i += 4)
        q = 128 * q + r[i];
    return q;
}
bool lookup4(const Row &candidate) {
    auto it = groups.find(index4(candidate));
    if (it == groups.end())
        return false;
    for (unsigned idx : it->second) {
        const Row &r = records[idx];
        bool ok = true;
        for (int t = 34; t >= 8; --t)
            if (r[t] & ~candidate[t]) {
                ok = false;
                break;
            }
        if (ok)
            return true;
    }
    return false;
}
void load_table(const string &path, int expected) {
    ifstream input(path, ios::binary);
    string magic, line;
    check(bool(input >> magic >> mode) && magic == "DIWAN7" && mode == expected, "header");
    root_rank = mode;
    getline(input, line);
    while (getline(input, line)) {
        check(!line.empty(), "empty record");
        for (size_t i = 1; i < line.size(); ++i)
            check(Byte(line[i]) >= 33 && Byte(line[i]) <= 160, "alphabet");
        if (line[0] == 'F' && line.size() == 36) {
            Row r;
            for (int i = 0; i < 35; ++i)
                r[i] = Byte(line[i + 1]) - 33;
            for (int i = 0; i < 4; ++i) {
                check(r[i] >= root_rank && r[i] <= 7 && !r[4 + i], "four headers");
                if (i)
                    check(r[i] >= r[i - 1], "cap order");
            }
            check(r[0] == r[1], "distinct low caps");
            for (int x = 8; x < 32; x += 4) {
                check(r[x] && r[x] != 127, "pair rank");
                check(((r[x + 1] | r[x + 2]) & ~r[x]) == 0 &&
                          (r[x + 3] & ~(r[x + 1] & r[x + 2])) == 0,
                      "inconsistent avoidance masks");
            }
            check(records.empty() || records.back() < r, "four-record order");
            groups[index4(r)].push_back(records.size());
            records.push_back(r);
        } else if (line[0] == 'T' && line.size() == 11) {
            int kind = Byte(line[1]) - 33;
            check(kind >= 8 && kind <= 13, "triple kind");
            Wide w = kind;
            for (int t = 2; t <= 8; t += 3) {
                int a = Byte(line[t]) - 33, p = Byte(line[t + 1]) - 33, b = Byte(line[t + 2]) - 33;
                check(!a && p > 0 && p < 127 && !(b & ~p), "triple entries");
                w = (w << 14) | (p << 7) | b;
            }
            check(tests.empty() || tests.back() < w, "triple-record order");
            tests.push_back(w);
            triple_index.insert(w);
        } else
            throw runtime_error("unrecognized record");
    }
    check(input.eof(), "read error");
}

// An overlay is a graph of added stars, plus an initial table on at most
// four ports. A simple path can use an old segment between two ports. A second
// such segment needs both remaining ports. Endpoints of segments are distinct.
struct Overlay {
    int ports = 0;
    int label[N]{};
    int edge[N][N]{};
    Wide adj[N]{};
    Byte single[16][16]{};
    Byte joint[16]{};
    void insert(int x, int y, int c) {
        edge[x][y] = edge[y][x] = mod(c);
        adj[x] |= Wide(1) << y;
        adj[y] |= Wide(1) << x;
    }
    void remove(int x, int y) {
        adj[x] &= ~(Wide(1) << y);
        adj[y] &= ~(Wide(1) << x);
    }
    void put(int i, int j, int ban, int mask) { single[(1 << i) | (1 << j)][ban] = mask; }
    // A real edge contributes its edge label and the arriving vertex.
    // On a virtual segment remove the departing label and postpone accounting
    // for both ends until the whole path system has been enumerated.
    Bits walk(int here, int goal, int next, int end, Wide seen, int jumps, int cost,
              Bits out) const {
        if (here == goal) {
            if (next >= 0)
                return walk(next, end, -1, -1, seen | (Wide(1) << next), jumps,
                            mod(cost + label[next]), out);
            if (!jumps)
                return out | one(cost);
            if (jumps >= 16)
                return out | shift(joint[jumps - 16], cost);
            int ban = int(seen & ((1U << ports) - 1)) & ~jumps;
            return out | shift(single[jumps][ban], cost);
        }
        Wide unavailable = seen;
        if (next >= 0)
            unavailable |= (Wide(1) << next) | (Wide(1) << end);
        Wide edges = adj[here] & ~unavailable;
        while (edges && out != all) {
            int y = pop(edges);
            out = walk(y, goal, next, end, seen | (Wide(1) << y), jumps,
                       mod(cost + edge[here][y] + label[y]), out);
        }
        if (here < ports && jumps < 16 && !(jumps & (1 << here))) {
            Wide free = ((1U << ports) - 1) & ~unavailable;
            while (free && out != all) {
                int y = pop(free);
                int tag = jumps ? 16 + jumps : ((1 << here) | (1 << y));
                out = walk(y, goal, next, end, seen | (Wide(1) << y), tag, mod(cost - label[here]),
                           out);
            }
        }
        return out;
    }
    Bits paths(int i, int j, Wide forbidden = 0, int next = -1, int end = -1) const {
        return walk(i, j, next, end, forbidden | (Wide(1) << i), 0, label[i], 0);
    }
};

struct Frame {
    Overlay &g;
    int n = 0, v = 0, depth = 0;
    int pos[M]{}, d[M]{};
    Bits p[M][M]{};
    unordered_map<unsigned, Byte> cache;
    explicit Frame(Overlay &graph) : g(graph) {}
    int a(int i) const { return g.label[pos[i]]; }
    void push(int y, int cap) {
        if (n >= M)
            throw runtime_error("too many marks");
        pos[n] = y;
        d[n++] = cap;
    }
    Bits avoid(int i, int j, int z, int w = -1) {
        if (i > j)
            swap(i, j);
        if (w >= 0 && z > w)
            swap(z, w);
        unsigned k = 1U + (i << 13) + (j << 9) + (z << 5) + (w + 1);
        auto it = cache.find(k);
        if (it != cache.end())
            return it->second;
        Wide ban = Wide(1) << pos[z];
        if (w >= 0)
            ban |= Wide(1) << pos[w];
        Bits r = g.paths(pos[i], pos[j], ban);
        cache.emplace(k, r);
        return r;
    }
    Bits both(int i, int j, int u, int v) {
        if (i > j)
            swap(i, j);
        if (u > v)
            swap(u, v);
        if (i > u) {
            swap(i, u);
            swap(j, v);
        }
        unsigned k = (1U << 21) + (i << 12) + (j << 8) + (u << 4) + v;
        auto it = cache.find(k);
        if (it != cache.end())
            return it->second;
        Bits r = g.paths(pos[i], pos[j], 0, pos[u], pos[v]);
        cache.emplace(k, r);
        return r;
    }
    static bool wins_pair(Bits bits, int x, int y) {
        return rank_of[bits] > max(x, y) || bits == all;
    }
    bool read() {
        for (int i = 1; i < n; ++i)
            for (int j = 0; j < i; ++j) {
                Bits q = g.paths(pos[i], pos[j]);
                if (!q)
                    throw runtime_error("empty unrestricted mask");
                if (wins_pair(q, d[i], d[j]))
                    return false;
                p[i][j] = p[j][i] = q;
            }
        return true;
    }

    bool immediate() {
        for (int z = 0; z < n; ++z)
            if (d[z] <= 6)
                for (int i = 1; i < n; ++i)
                    if (i != z)
                        for (int j = 0; j < i; ++j)
                            if (j != z) {
                                Bits mask = p[i][j];
                                int r = rank_of[mask];
                                if (r == 6 && min(d[i], d[j]) <= 6 && rank_of[p[i][z]] == 6 &&
                                    rank_of[p[j][z]] == 6) {
                                    int w = countr_zero(all ^ p[i][z]) +
                                            countr_zero(all ^ p[j][z]) - a(z);
                                    if (!(mask & one(w)) || (avoid(i, j, z) & one(w)))
                                        return true;
                                }
                                if (r > root_rank && r <= 5 && max({d[i], d[j], d[z]}) <= r &&
                                    orbit[mask] == orbit[p[i][z]] &&
                                    orbit[mask] == orbit[p[j][z]]) {
                                    if (avoid(i, j, z) == mask)
                                        return true;
                                }
                            }
        return false;
    }

    bool quartet() {
        // If a quartet has no common opposite-pair sum, only splits with
        // disjoint limbs need be considered.
        for (int a = 3; a < n; ++a)
            for (int b = 2; b < a; ++b)
                for (int c = 1; c < b; ++c)
                    for (int e = 0; e < c; ++e) {
                        int x[3] = {b, c, e};
                        Bits sums[3];
                        for (int t = 0; t < 3; ++t)
                            sums[t] = sum_holes[p[a][x[t]]][p[x[(t + 1) % 3]][x[(t + 2) % 3]]];
                        if (sums[0] & sums[1] & sums[2])
                            continue;
                        bool possible = false;
                        for (int t = 0; t < 3 && !possible; ++t) {
                            int y = (t + 1) % 3, z = (t + 2) % 3;
                            if (!(sums[y] & sums[z]))
                                continue;
                            Bits forbid = both(a, x[y], x[t], x[z]) | both(a, x[z], x[t], x[y]);
                            possible = (sums[t] & ~forbid) != 0;
                        }
                        if (!possible) {
                            ++stats.quartets;
                            return true;
                        }
                    }
        return false;
    }

    bool match_four(array<int, 4> old) {
        Row best;
        best.fill(255);
        array<int, 4> perm = {0, 1, 2, 3};
        unsigned original[4][4][16]{}, link[4][4]{};
        int delta[4], dt = 0;
        for (int i = 0; i < 4; i++) {
            delta[i] = 3 * a(old[i]);
            dt += delta[i];
        }
        for (int i = 1; i < 4; i++)
            for (int j = 0; j < i; j++) {
                Bits rest = 15U ^ (1U << i) ^ (1U << j);
                int k = take(rest), l = take(rest);
                int u = old[i], v = old[j];
                int y = delta[i] + delta[j];
                original[i][j][0] = shift(p[u][v], y);
                original[i][j][1 << k] = shift(avoid(u, v, old[k]), y);
                original[i][j][1 << l] = shift(avoid(u, v, old[l]), y);
                original[i][j][(1 << l) | (1 << k)] = shift(avoid(u, v, old[k], old[l]), y);
                link[i][j] = link[j][i] = shift(both(u, v, old[k], old[l]), dt);
            }
        do {
            Row row{};
            for (int i = 0; i < 4; ++i)
                row[i] = d[old[perm[i]]];
            if (!is_sorted(row.begin(), row.begin() + 4))
                continue;
            int pos = 8;
            for (int i = 1; i < 4; i++)
                for (int j = 0; j < i; j++) {
                    int x = max(perm[i], perm[j]), y = min(perm[i], perm[j]);
                    for (int s = 0; s < 16; ++s)
                        if (!(s & ((1 << i) | (1 << j)))) {
                            int forbid = 0;
                            for (int t = 0; t < 4; ++t)
                                if (s >> t & 1)
                                    forbid |= 1 << perm[t];
                            row[pos++] = original[x][y][forbid];
                        }
                }
            for (int i = 1; i < 4; i++)
                row[pos++] = link[perm[0]][perm[i]];
            for (int u = 1; u < 7; u++) {
                Row test = row;
                for (int j = 8; j < 35; j++)
                    test[j] = turn[u][row[j]];
                best = min(best, test);
            }
        } while (next_permutation(perm.begin(), perm.end()));
        return lookup4(best);
    }
    bool can_project(int low) {
        if (n < 4 || low > 6)
            return false;
        // Projecting onto any checked weaker row is sufficient. The chosen order
        // of search only affects running time.
        for (int i = 3; i < n; ++i)
            for (int j = 2; j < i; ++j)
                for (int k = 1; k < j; ++k)
                    for (int l = 0; l < k; ++l) {
                        if ((d[i] == low) + (d[j] == low) + (d[k] == low) + (d[l] == low) < 2)
                            continue;
                        if (match_four({l, k, j, i})) {
                            ++stats.by_row;
                            return true;
                        }
                    }
        return false;
    }

    bool small(int level);
    void visit(int level, bool initial = false);
};
struct ProbeCache {
    Wide raw = 0;
    bool solved = false;
};
ProbeCache recent[1 << 19];
bool Frame::small(int level) {
    const int limit = level;
    for (int x = 0; x < n; ++x)
        if (d[x] <= limit + 1)
            for (int y = 1; y < n; ++y)
                if (y != x && d[y] <= limit)
                    for (int z = 0; z < y; ++z)
                        if (z != x && d[z] <= limit && (d[x] > limit || x > y)) {
                            int ls = rank_of[p[x][y]], lt = rank_of[p[x][z]], lu = rank_of[p[y][z]];
                            if (max({ls, lt, lu}) < level ||
                                ls + lt + lu < 3 * level - 2 - int(level == 6))
                                continue;
                            bool high = d[x] > limit;
                            int idx[3] = {x, y, z};
                            int start[3], extras[3];
                            int delta[3];
                            for (int j = 0; j < 3; ++j)
                                delta[j] = 3 * a(idx[j]);
                            for (int j = 0; j < 3; ++j) {
                                int i = (j + 1) % 3, k = (j + 2) % 3;
                                start[j] = shift(p[idx[i]][idx[k]], delta[i] + delta[k]);
                                extras[j] =
                                    shift(avoid(idx[i], idx[k], idx[j]), delta[i] + delta[k]);
                            }
                            Wide raw = 2 * level + high;
                            for (int j = 0; j < 3; ++j)
                                raw = (raw << 14) | (start[j] << 7) | extras[j];
                            auto &slot = recent[(raw * 0x918387de032bf529ULL) >> (64 - 19)];
                            if (slot.raw == raw) {
                                if (slot.solved)
                                    return true;
                                continue;
                            }
                            Wide best = ~Wide(0);
                            for (int u = 1; u < 7; ++u) {
                                array<int, 3> h;
                                for (int i = 0; i < 3; ++i)
                                    h[i] = (turn[u][start[i]] << 7) | turn[u][extras[i]];
                                if (high) {
                                    if (h[1] > h[2])
                                        swap(h[1], h[2]);
                                } else
                                    sort(h.begin(), h.end());
                                Wide q = 2 * level + high;
                                for (int b : h)
                                    q = (q << 14) | b;
                                best = min(best, q);
                            }
                            bool yes = triple_index.contains(best);
                            slot = {raw, yes};
                            if (yes)
                                return true;
                        }
    return false;
}

// Verification has no search over proof strategies. It tries every legal star.
// If no finishing lemma or certified projection applies, it keeps every mark.
struct Star {
    Frame &s;
    int level;
    Bits hit = 0, stay = 0;
    int f[M]{}, b[M]{}, c = 0, h = 0;
    Bits to_center[M]{};
    int raised(int i) const { return s.d[i] + ((hit >> i) & 1); }
    void add() {
        Overlay &g = s.g;
        Frame t(g);
        t.depth = s.depth + 1;
        int v = s.v;
        t.v = v + 1;
        if (v >= N)
            throw runtime_error("center capacity");
        g.label[v] = c;
        int points[M];
        for (int i = 0; i < s.n; ++i) {
            int x = s.pos[i];
            if (hit >> i & 1) {
                if ((stay >> i & 1) && b[i] != s.a(i)) {
                    if (t.v >= N)
                        throw runtime_error("bead capacity");
                    x = t.v++;
                    g.label[x] = b[i];
                    g.insert(s.pos[i], x, -b[i]);
                }
                g.insert(x, v, f[i] - c);
            }
            if (stay >> i & 1)
                t.push(x, raised(i));
            points[i] = x;
        }
        t.push(v, h);
        if (t.read())
            t.visit(level);
        for (Bits r = hit; r;) {
            int i = take(r);
            g.remove(points[i], v);
            if (points[i] != s.pos[i])
                g.remove(points[i], s.pos[i]);
        }
    }

    void mark(Bits left) {
        if (!left) {
            add();
            return;
        }
        int i = take(left);
        for (int a = 0; a < 7; ++a) {
            if (Frame::wins_pair(to_center[i] | one(a + f[i]), h, raised(i)))
                continue;
            bool ok = true;
            for (Bits r = stay & ~(1U << i); r && ok;) {
                int j = take(r);
                Bits q = s.p[i][j];
                if (j < i && (hit >> j & 1))
                    q |= one(a + b[j] + f[i] + f[j] - c);
                for (Bits rest = hit & ~((1U << i) | (1U << j)); rest;) {
                    int z = take(rest);
                    Bits seen = a == s.a(i) ? s.avoid(z, j, i) : s.p[z][j];
                    q |= shift(seen, a + f[i] + f[z] - c);
                }
                if (Frame::wins_pair(q, raised(i), raised(j)))
                    ok = false;
            }
            if (ok) {
                b[i] = a;
                mark(left);
            }
        }
    }
    void assign(Bits left) {
        if (left) {
            int i = take(left);
            for (int t = 0; t < 7; ++t) {
                bool ok = true;
                for (Bits r = hit & ~(left | (1U << i)); r;) {
                    int j = take(r);
                    if (s.p[i][j] & one(c - t - f[j])) {
                        ok = false;
                        break;
                    }
                }
                if (ok) {
                    f[i] = t;
                    assign(left);
                }
            }
            return;
        }
        ++stats.stars;
        if (h >= 8)
            throw runtime_error("uncovered star at cap eight");
        for (Bits r = stay; r;) {
            int i = take(r);
            Bits q = 0;
            for (Bits t = hit & ~(1U << i); t;) {
                int j = take(t);
                q |= shift(s.p[i][j], f[j]);
            }
            if (Frame::wins_pair(q, raised(i), h))
                return;
            to_center[i] = q;
        }
        // Two old positions and the center can already realize the sufficient
        // translated sets, with the old pair avoiding the center.
        for (Bits r = stay; r;) {
            int i = take(r);
            for (Bits q = r; q;) {
                int j = take(q);
                Bits mask = s.p[i][j];
                int rank = rank_of[mask];
                if (rank == 6 && min(raised(i), raised(j)) <= 6 && h <= 6 &&
                    rank_of[to_center[i]] == 6 && rank_of[to_center[j]] == 6)
                    return;
                if (rank > root_rank && rank <= 5 && max(raised(i), raised(j)) <= rank &&
                    orbit[mask] == orbit[to_center[i]] && orbit[mask] == orbit[to_center[j]])
                    return;
            }
        }
        mark(stay & hit);
    }
    bool has_copy(Bits set, Bits sample) {
        for (int r = 0; r < 7; ++r)
            if ((shift(sample, r) & ~set) == 0)
                return true;
        return false;
    }
    void all_hits() {
        for (hit = 3; hit < (1U << s.n); ++hit) {
            if (popcount(hit) < 2)
                continue;
            stay = 0;
            h = 8;
            Bits unchanged = 0;
            for (int i = 0; i < s.n; i++) {
                int d = raised(i);
                if (d < 8)
                    stay |= 1U << i;
                if (d == root_rank)
                    unchanged |= 1U << i;
                h = min(h, d);
            }
            if (popcount(hit) > h)
                continue;
            if (popcount(unchanged) >= 2) {
                if (root_rank > 2) {
                    int i = take(unchanged), j = take(unchanged), a = countr_zero(hit);
                    Bits sample = s.p[i][j];
                    // The old pair avoids the new center. Two paths reaching the
                    // same hit suffice to certify the other two translates.
                    if (rank_of[sample] != root_rank || !has_copy(s.p[i][a], sample) ||
                        !has_copy(s.p[j][a], sample))
                        throw runtime_error("unsupported restart");
                }
                ++stats.restored;
                continue;
            }
            int pivot = bit_width(hit) - 1;
            f[pivot] = 0;
            for (c = 0; c < 7; ++c)
                assign(hit ^ (1U << pivot));
        }
    }
};
void Frame::visit(int level, bool initial) {
    ++stats.nodes;
    if (depth > 32)
        throw runtime_error("unverified continuation beyond depth limit");
    if (n < 2)
        throw runtime_error("missing marks");
    int low = *min_element(d, d + n);
    if (count(d, d + n, low) < 2)
        throw runtime_error("missing minimum cap tie");
    if (immediate())
        return;
    if (low >= 4 && n >= 4 && quartet())
        return;
    if (!tests.empty())
        for (int k = 6; k > max(3, max(level, root_rank)); --k)
            if (small(k)) {
                ++stats.by_triple;
                return;
            }
    if (!initial && level == 0 && can_project(low))
        return;
    stats.depth = max(stats.depth, depth);
    stats.width = max(stats.width, n);
    stats.order = max(stats.order, v);
    Star engine{*this, level};
    engine.all_hits();
}

void check_triple(Wide code) {
    ++stats.triple_rows;
    int part[3];
    for (int i = 2; i >= 0; --i) {
        part[i] = int(code & 16383);
        code >>= 14;
    }
    int level = int(code >> 1);
    Overlay net;
    net.ports = 3;
    Frame f(net);
    f.v = 3;
    for (int i = 0; i < 3; ++i) {
        net.label[i] = 0;
        f.push(i, level + int(i == 0 && (code & 1)));
        int j = (i + 1) % 3, k = (i + 2) % 3;
        net.put(j, k, 0, (part[i] >> 7) & 127);
        net.put(j, k, 1 << i, part[i] & 127);
    }
    if (f.read())
        f.visit(level, true);
}
void check_row(const Row &r) {
    Overlay net;
    net.ports = 4;
    Frame f(net);
    f.v = 4;
    for (int i = 0; i < 4; i++) {
        net.label[i] = r[4 + i];
        f.push(i, r[i]);
    }
    int t = 8;
    for (int i = 1; i < 4; ++i)
        for (int j = 0; j < i; ++j) {
            int ids = (1 << i) | (1 << j);
            for (int avoid = 0; avoid < 16; avoid++)
                if (!(ids & avoid))
                    net.single[ids][avoid] = r[t++];
        }
    for (int i = 1; i < 4; i++) {
        int pair = 1 | (1 << i);
        net.joint[pair] = net.joint[15 ^ pair] = r[t++];
    }
    if (t != 35)
        throw runtime_error("row length");
    if (f.read())
        f.visit(0, true);
    ++stats.rows;
}
void roots() {
    if (mode == 2) {
        for (int l = 1; l <= 1; ++l) {
            Overlay net;
            net.ports = 3;
            Frame f(net);
            f.v = 3;
            net.label[2] = 7 - l;
            for (int i = 0; i < 3; i++)
                f.push(i, 2);
            for (int i = 1; i < 3; ++i)
                for (int j = 0; j < i; ++j) {
                    net.put(i, j, 0, (i == 1 && j == 0) ? (1 | (1 << l)) : 1);
                    net.put(i, j, 1 << (3 - i - j), 1);
                }
            check(f.read(), "initial triangle");
            f.visit(0, true);
        }
        return;
    }
    vector<int> reps =
        mode == 3 ? vector<int>{14, 22} : (mode == 4 ? vector<int>{30, 46} : vector<int>{62});
    for (int shape : reps)
        for (int x = 0; x < 7; ++x)
            for (int y = 0; y < 7; ++y) {
                Overlay net;
                net.ports = 3;
                net.label[0] = x;
                net.label[1] = y;
                Frame f(net);
                f.v = 3;
                for (int i = 0; i < 3; ++i) {
                    f.push(i, mode);
                    for (int j = 0; j < i; ++j)
                        net.put(i, j, 0, shape);
                }
                net.put(0, 1, 4, shape);
                check(f.read(), "initial translated triple");
                f.visit(0, true);
            }
}
int main(int argc, char **argv) {
    try {
        check(argc == 3, "usage: check7 MODE CERTIFICATE");
        int selected = stoi(argv[1]);
        check(selected >= 2 && selected <= 5, "mode");
        init();
        load_table(argv[2], selected);
        for (auto it = tests.rbegin(); it != tests.rend(); ++it)
            check_triple(*it);
        cerr << "checked " << stats.triple_rows << " triple records\n";
        for (const auto &r : records) {
            try {
                check_row(r);
            } catch (const exception &e) {
                cerr << "bad row " << stats.rows;
                for (auto b : r)
                    cerr << " " << int(b);
                cerr << "\n";
                throw;
            }
            if (stats.rows % 10000 == 0)
                cerr << "checked " << stats.rows << " of " << records.size() << " nodes "
                     << stats.nodes << " stars " << stats.stars << "\n";
        }
        roots();
        cout << "PASS mode=" << mode << " four_rows=" << stats.rows
             << " triple_rows=" << stats.triple_rows << " visits=" << stats.nodes
             << " stars=" << stats.stars << " resets=" << stats.restored
             << " projections=" << stats.by_row << " triple_finishes=" << stats.by_triple
             << " quartet_finishes=" << stats.quartets << " max_depth=" << stats.depth
             << " max_width=" << stats.width << " max_vertices=" << stats.order << "\n";
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << "\n";
        return 1;
    }
}
