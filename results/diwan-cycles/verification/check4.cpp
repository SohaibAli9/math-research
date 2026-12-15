// Check order-four closure tables by explicit star graphs and disjoint DFS.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Bits = unsigned;
using Wide = uint64_t;
using Byte = uint8_t;
using Row = array<Byte, 35>;
constexpr int M = 12, N = 62, all = 15, root_rank = 2;
bool klein;
set<Row> records;
struct Counters {
    Wide nodes = 0, stars = 0, projections = 0, restored = 0, rows = 0;
    int depth = 0, width = 0;
} stats;
void check(bool x, const char *s) {
    if (!x)
        throw runtime_error(s);
}
int take(Bits &s) {
    int a = countr_zero(s);
    s &= s - 1;
    return a;
}
int pop(Wide &s) {
    int a = countr_zero(s);
    s &= s - 1;
    return a;
}
// Represent a group element as two binary digits. In the cyclic case the
// product of the low digits produces a carry into the high digit.
int sum(int a, int b) {
    return (a ^ b) ^ (klein ? 0 : ((a & b & 1) << 1));
}
int minus_one(int a) {
    return klein ? a : (4 - a) % 4;
}
Bits shift(Bits q, int off) {
    Bits out = 0;
    while (q)
        out |= 1U << sum(take(q), off);
    return out;
}
Bits one(int x) {
    return 1U << x;
}
void read_table(string group, const char *file) {
    check(group == "cyclic" || group == "klein", "group");
    klein = (group == "klein");
    ifstream input(file);
    string line;
    check(bool(getline(input, line)) && line == "DIWAN4 " + group, "header");
    while (getline(input, line)) {
        check(line.size() == 35, "row length");
        Row row;
        for (int i = 0; i < 35; i++) {
            check(line[i] >= 33 && line[i] <= 48, "digit");
            row[i] = line[i] - 33;
        }
        check(row[0] == row[1], "cap tie");
        for (int i = 0; i < 4; i++)
            check(row[i] >= 2 && row[i] <= 4 && row[i + 4] < 4, "caps or labels");
        for (int i = 8; i < 32; i += 4) {
            check(row[i] && row[i] < 15, "pair");
            check(!((row[i + 1] | row[i + 2]) & ~row[i]) &&
                      !(row[i + 3] & ~(row[i + 1] & row[i + 2])),
                  "avoidance");
        }
        check(records.insert(row).second, "duplicate");
    }
    check(input.eof(), "input error");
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
        edge[x][y] = edge[y][x] = c;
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
                            sum(cost, label[next]), out);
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
                       sum(sum(cost, edge[here][y]), label[y]), out);
        }
        if (here < ports && jumps < 16 && !(jumps & (1 << here))) {
            Wide free = ((1U << ports) - 1) & ~unavailable;
            while (free && out != all) {
                int y = pop(free);
                int tag = jumps ? 16 + jumps : ((1 << here) | (1 << y));
                out = walk(y, goal, next, end, seen | (Wide(1) << y), tag,
                           sum(cost, minus_one(label[here])), out);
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
        return popcount(bits) > max(x, y) || bits == all;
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
            if (d[z] <= 3)
                for (int i = 1; i < n; ++i)
                    if (i != z && popcount(p[i][z]) == 3)
                        for (int j = 0; j < i; ++j)
                            if (j != z && min(d[i], d[j]) <= 3 && popcount(p[j][z]) == 3 &&
                                popcount(p[i][j]) == 3) {
                                int h = sum(countr_zero(all ^ p[i][z]), countr_zero(all ^ p[j][z]));
                                int target = sum(h, minus_one(a(z)));
                                if (!(p[i][j] & one(target)) || (avoid(i, j, z) & one(target)))
                                    return true;
                            }
        return false;
    }
    bool project() {
        for (int i = 3; i < n; ++i)
            for (int j = 2; j < i; ++j)
                for (int k = 1; k < j; ++k)
                    for (int r = 0; r < k; ++r) {
                        array<int, 4> order = {r, k, j, i};
                        do {
                            Row row;
                            int t = 0;
                            for (int x : order)
                                row[t++] = d[x];
                            if (row[0] != row[1] || !is_sorted(row.begin(), row.begin() + 4))
                                continue;
                            for (int x : order)
                                row[t++] = a(x);
                            for (int u = 1; u < 4; u++)
                                for (int w = 0; w < u; w++) {
                                    int x = order[u], y = order[w];
                                    Bits rest = 15U - (1U << u) - (1U << w);
                                    int z = order[take(rest)], l = order[take(rest)];
                                    row[t++] = p[x][y];
                                    row[t++] = avoid(x, y, z);
                                    row[t++] = avoid(x, y, l);
                                    row[t++] = avoid(x, y, z, l);
                                }
                            for (int u = 1; u < 4; u++) {
                                Bits rest = 14U - (1U << u);
                                int z = order[take(rest)], l = order[take(rest)];
                                row[t++] = both(order[0], order[u], z, l);
                            }
                            if (records.contains(row)) {
                                ++stats.projections;
                                return true;
                            }
                        } while (next_permutation(order.begin(), order.end()));
                    }
        return false;
    }
    void visit(int level, bool initial = false);
};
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
                    g.insert(s.pos[i], x, minus_one(b[i]));
                }
                g.insert(x, v, sum(f[i], minus_one(c)));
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
        for (int a = 0; a < 4; ++a) {
            if (Frame::wins_pair(to_center[i] | one(sum(a, f[i])), h, raised(i)))
                continue;
            bool ok = true;
            for (Bits r = stay & ~(1U << i); r && ok;) {
                int j = take(r);
                Bits q = s.p[i][j];
                if (j < i && (hit >> j & 1))
                    q |= one(sum(sum(a, b[j]), sum(sum(f[i], f[j]), minus_one(c))));
                for (Bits rest = hit & ~((1U << i) | (1U << j)); rest;) {
                    int z = take(rest);
                    Bits seen = a == s.a(i) ? s.avoid(z, j, i) : s.p[z][j];
                    q |= shift(seen, sum(sum(a, minus_one(c)), sum(f[i], f[z])));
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
            for (int t = 0; t < 4; ++t) {
                bool ok = true;
                for (Bits r = hit & ~(left | (1U << i)); r;) {
                    int j = take(r);
                    if (s.p[i][j] & one(sum(c, minus_one(sum(t, f[j]))))) {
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
        if (h >= 5)
            throw runtime_error("uncovered star at cap five");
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
        mark(stay & hit);
    }
    void all_hits() {
        for (hit = 3; hit < (1U << s.n); ++hit) {
            if (popcount(hit) < 2)
                continue;
            stay = 0;
            h = 5;
            Bits unchanged = 0;
            for (int i = 0; i < s.n; i++) {
                int d = raised(i);
                if (d < 5)
                    stay |= 1U << i;
                if (d == root_rank)
                    unchanged |= 1U << i;
                h = min(h, d);
            }
            if (popcount(hit) > h)
                continue;
            if (popcount(unchanged) >= 2) {
                ++stats.restored;
                continue;
            }
            int pivot = countr_zero(hit);
            f[pivot] = 0;
            for (c = 0; c < 4; ++c)
                assign(hit ^ (1U << pivot));
        }
    }
};

void Frame::visit(int level, bool initial) {
    ++stats.nodes;
    if (depth > 32 || n < 2)
        throw runtime_error("uncovered continuation");
    int low = *min_element(d, d + n);
    check(count(d, d + n, low) >= 2, "minimum tie");
    if (immediate())
        return;
    if (!initial && low <= 3 && n >= 4 && project())
        return;
    stats.depth = max(stats.depth, depth);
    stats.width = max(stats.width, n);
    Star engine{*this, level};
    engine.all_hits();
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

int main(int argc, char **argv) {
    try {
        check(argc == 3, "usage: check4 {cyclic|klein} INPUT");
        read_table(argv[1], argv[2]);
        for (auto r : records)
            check_row(r);
        for (int t = 1; t <= (klein ? 1 : 2); ++t) {
            Overlay net;
            net.ports = 3;
            net.label[2] = minus_one(t);
            Frame q(net);
            q.v = 3;
            for (int i = 0; i < 3; i++) {
                q.push(i, 2);
                for (int j = 0; j < i; ++j) {
                    net.put(i, j, 0, i == 1 ? 1 | one(t) : 1);
                    net.put(i, j, 1 << (3 - i - j), 1);
                }
            }
            check(q.read(), "initial ranks");
            q.visit(0, true);
        }
        cout << "PASS " << argv[1] << " threshold=5 rows=" << stats.rows
             << " visits=" << stats.nodes << " stars=" << stats.stars
             << " projections=" << stats.projections << " resets=" << stats.restored
             << " depth=" << stats.depth << " width=" << stats.width << "\n";
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << "\n";
        return 1;
    }
}
