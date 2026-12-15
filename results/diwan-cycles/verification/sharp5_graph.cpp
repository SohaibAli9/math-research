// Sharp modulo-five proof using explicit path enumeration.
// The auxiliary three-terminal input is represented by allowed segments.
// All ordinary model paths and disjoint-path sums are computed by DFS.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint32_t;
using L = uint64_t;
constexpr int k = 5, full = 31, D = 6, N = 62, B = 15;

struct Stats {
    L nodes = 0, stars = 0, hitsets = 0, resets = 0, triads = 0, aligned = 0, reused = 0,
      failed = 0, larger = 0;
    int depth = 0, width = 0;
} stats;

set<string> memo, forbidden;
vector<string> memoed;
map<unsigned, bool> proved;
L proven = 0;
struct Failed {};

int mod(int x) {
    return (x + 100 * k) % k;
}
int rot(int m, int t) {
    int s = mod(t);
    return (m >> (k - s) | m << s) & full;
}
int bit(U &b) {
    int x = countr_zero(b);
    b &= b - 1;
    return x;
}
int bit(L &b) {
    int x = countr_zero(b);
    b &= b - 1;
    return x;
}

enum class Phase { Ordinary, Aligned, Probe };
struct Graph {
    Phase phase = Phase::Ordinary;
    int budget = 200;
    int all[3][3]{}, free_of_third[3][3]{};
    static constexpr L USED = L(1) << 63;
    int a[N]{}, edgecost[N][N]{};
    L adj[N]{};
    void add(int x, int y, int w) {
        edgecost[x][y] = edgecost[y][x] = mod(w);
        adj[x] |= 1ULL << y;
        adj[y] |= 1ULL << x;
    }
    void del(int x, int y) {
        adj[x] &= ~(1ULL << y);
        adj[y] &= ~(1ULL << x);
    }
    int paths(int x, int y, L avoid, int cost, int ans = 0) {
        if (adj[x] >> y & 1)
            ans |= 1 << mod(cost + a[y] + edgecost[x][y]);
        avoid |= 1ULL << x;
        L avail = adj[x] & ~avoid;
        while (avail && ans != full) {
            int z = bit(avail);
            ans = paths(z, y, avoid, mod(cost + a[z] + edgecost[x][z]), ans);
        }
        // At most one abstract nontrivial segment can occur on a path.
        // A weight needing the third original position consumes it as well.
        if (phase != Phase::Ordinary && x < 3 && !(avoid & USED)) {
            for (int z = 0; z < 3 && ans != full; ++z)
                if (z != x && (z == y || !(avoid >> z & 1))) {
                    int other = 3 - x - z;
                    U mask = all[x][z];
                    if (avoid >> other & 1)
                        mask = free_of_third[x][z];
                    if (z == y) {
                        ans |= rot(mask, cost - a[x]);
                        continue;
                    }
                    while (mask) {
                        int w = bit(mask);
                        L banned = avoid | USED;
                        if (!(free_of_third[x][z] >> w & 1))
                            banned |= L(1) << other;
                        ans = paths(z, y, banned, mod(cost - a[x] + w), ans);
                    }
                }
        }
        return ans;
    }
    int two(int x, int y, int z, int t, L seen, int cost, int ans = 0) {
        if (x == y)
            return ans | rot(paths(z, t, seen | (1ULL << t), a[z]), cost);
        L avail = adj[x] & ~(seen | (1ULL << z) | (1ULL << t));
        while (avail && ans != full) {
            int j = bit(avail);
            ans = two(j, y, z, t, seen | (1ULL << j), mod(cost + a[j] + edgecost[x][j]), ans);
        }
        return ans;
    }
};
int times_mask(int m, int sign) {
    int out = 0;
    for (int i = 0; i < 5; ++i)
        if (m >> i & 1)
            out |= 1 << mod(i * sign);
    return out;
}
int needed(int d, int e) {
    int y = max(d, e);
    return y <= D - 4 ? 3 : y <= D - 3 ? 4 : 5;
}
bool enough(int mask, int d, int e) {
    return popcount(U(mask)) >= needed(d, e);
}

struct Frame {
    Graph &G;
    explicit Frame(Graph &net) : G(net) {}
    int dep = 0, n = 0, m = 0;
    int x[B]{}, d[B]{}, p[B][B]{};
    int u[B]{}, f[B]{}, b[B]{}, g, h;
    int8_t avoid[B * B * B];
    int extra[B][B]{};
    U hit, keep;
    int raised(int i) const { return d[i] + int(hit >> i & 1); }
    bool aligned(int x, int y) {
        if (popcount(unsigned(x)) != 3 || popcount(unsigned(y)) != 3)
            return false;
        for (int i = 0; i < 5; ++i)
            if (rot(x, i) == y)
                return true;
        return false;
    }
    bool triple(int i, int j, int z, bool high) {
        int q[] = {i, j, z};
        int P[3], A[3];
        for (int r = 0; r < 3; ++r) {
            int y = q[(r + 1) % 3], t = q[(r + 2) % 3];
            int val = G.paths(x[y], x[t], (1ULL << x[q[r]]) | (1ULL << x[t]), G.a[x[y]]);
            int shift = -3 * (G.a[x[y]] + G.a[x[t]]);
            P[r] = rot(p[y][t], shift);
            A[r] = rot(val, shift);
        }
        unsigned part[3];
        for (int r = 0; r < 3; ++r)
            part[r] = 32 * P[r] + A[r];
        if (high) {
            if (part[1] > part[2])
                swap(part[1], part[2]);
        } else
            sort(part, part + 3);
        unsigned key = (high ? 1U << 30 : 0U) | (part[0] << 20) | (part[1] << 10) | part[2];
        auto found = proved.find(key);
        if (found != proved.end())
            return found->second;
        Graph aux;
        aux.phase = Phase::Probe;
        Frame t(aux);
        t.n = t.m = 3;
        for (int i = 0; i < 3; ++i) {
            t.x[i] = i;
            t.d[i] = 4 + int(high && i == 0);
            for (int j = 0; j < i; ++j) {
                unsigned code = part[3 - i - j];
                aux.all[i][j] = aux.all[j][i] = code >> 5;
                aux.free_of_third[i][j] = aux.free_of_third[j][i] = code & 31;
            }
        }
        if (!t.record())
            throw logic_error("initial probe ranks");
        bool ok = true;
        try {
            t.search();
        } catch (Failed) {
            ok = false;
        }
        proved.emplace(key, ok);
        if (ok)
            ++proven;
        return ok;
    }
    bool triples_win() {
        for (int i = 0; i < m; ++i)
            for (int j = 1; j < m; ++j)
                if (d[j] <= 4 && i != j)
                    for (int z = 0; z < j; ++z)
                        if (d[z] <= 4 && i != z && (d[i] == 5 || i > j)) {
                            int a = popcount(U(p[i][j])), b = popcount(U(p[i][z])),
                                c = popcount(U(p[j][z]));
                            if (max({a, b, c}) < 4 || a + b + c < 9)
                                continue;
                            if (triple(i, j, z, int(d[i] == 5)))
                                return true;
                        }
        return false;
    }
    bool wins() {
        if (G.phase == Phase::Ordinary)
            for (int i = 1; i < m; ++i)
                if (d[i] <= 3)
                    for (int j = 0; j < i; ++j)
                        if (d[j] <= 3 && popcount(U(p[i][j])) == 3)
                            for (int z = 0; z < m; ++z)
                                if (i != z && j != z && d[z] <= 3 && aligned(p[i][j], p[i][z]) &&
                                    aligned(p[i][j], p[j][z]))
                                    if (G.paths(x[i], x[j], (1ULL << x[z]) | (1ULL << x[j]),
                                                G.a[x[i]]) == p[i][j]) {
                                        ++stats.aligned;
                                        return true;
                                    }
        for (int i = 1; i < m; ++i)
            for (int j = 0; j < i; ++j) {
                int r = popcount(U(p[i][j]));
                if (r != 4 || min(d[i], d[j]) > 4)
                    continue;
                for (int z = 0; z < m; ++z)
                    if (z != i && z != j && d[z] <= 4) {
                        if (popcount(U(p[i][z])) == 4 && popcount(U(p[j][z])) == 4) {
                            int w = mod(countr_zero(U(full ^ p[i][z])) +
                                        countr_zero(U(full ^ p[j][z])) - G.a[x[z]]);
                            if (w == countr_zero(U(full ^ p[i][j])) ||
                                (G.paths(x[i], x[j], (1ULL << x[z]) | (1ULL << x[j]), G.a[x[i]]) >>
                                     w &
                                 1)) {
                                ++stats.triads;
                                return true;
                            }
                        }
                    }
            }
        return false;
    }
    bool record() {
        for (int i = 1; i < m; ++i)
            for (int j = 0; j < i; ++j) {
                p[i][j] = p[j][i] = G.paths(x[i], x[j], 1ULL << x[j], G.a[x[i]]);
                if (enough(p[i][j], d[i], d[j]))
                    return false;
                if (!p[i][j])
                    throw logic_error("disconnected");
            }
        return true;
    }
    string key4() {
        // Full matching information on four terminals: paths avoiding selected
        // other terminals and the three possible two-path linkages.
        int masks[4][4][16]{};
        int joint[4][4]{};
        for (int i = 1; i < 4; ++i)
            for (int j = 0; j < i; ++j) {
                for (int z = 0; z < 16; ++z)
                    if (!(z & ((1 << i) | (1 << j)))) {
                        L seen = 1ULL << x[j];
                        for (int l = 0; l < 4; ++l)
                            if (z >> l & 1)
                                seen |= 1ULL << x[l];
                        masks[i][j][z] = masks[j][i][z] =
                            z == 0 ? p[i][j] : G.paths(x[i], x[j], seen, G.a[x[i]]);
                    }
            }
        for (int i = 1; i < 4; ++i) {
            U rest = 14U ^ (1U << i);
            int j = bit(rest), l = bit(rest);
            joint[0][i] = joint[i][0] = joint[j][l] = joint[l][j] =
                G.two(x[0], x[i], x[j], x[l], 1ULL << x[0], G.a[x[0]]);
        }
        string best(31, 127);
        array<int, 4> order = {0, 1, 2, 3};
        do {
            if (d[order[0]] > d[order[1]] || d[order[1]] > d[order[2]] || d[order[2]] > d[order[3]])
                continue;
            for (int sign : {1, 2, 3, 4}) {
                constexpr int h = 0;
                string key;
                int t[4];
                for (int i = 0; i < 4; ++i) {
                    int c = mod(sign * G.a[x[order[i]]] + h);
                    t[i] = mod(-3 * c);
                    key += char(d[order[i]]);
                }
                for (int i = 1; i < 4; ++i)
                    for (int j = 0; j < i; ++j) {
                        int id[2], pos = 0;
                        for (int l = 0; l < 4; ++l)
                            if (l != i && l != j)
                                id[pos++] = order[l];
                        for (int y = 0; y < 4; ++y) {
                            int z = ((y & 1) << id[0]) | (((y >> 1) & 1) << id[1]);
                            key += char(rot(times_mask(masks[order[i]][order[j]][z], sign),
                                            h + t[i] + t[j]));
                        }
                    }
                for (int i = 1; i < 4; ++i)
                    key += char(rot(times_mask(joint[order[0]][order[i]], sign),
                                    2 * h + t[0] + t[1] + t[2] + t[3]));
                if (key.size() != 31)
                    throw logic_error("incomplete signature");
                if (key < best)
                    best = key;
            }
        } while (next_permutation(order.begin(), order.end()));
        if (best[0] > 5)
            throw logic_error("missing signature");
        return best;
    }
    bool compress() {
        int minimum = *min_element(d, d + m);
        if (m < 4 || minimum >= 4)
            return false;
        if (m == 4) {
            string key = key4();
            if (forbidden.contains(key))
                throw Failed{};
            if (!memo.insert(key).second) {
                ++stats.reused;
                return true;
            }
            memoed.push_back(key);
            return false;
        }
        vector<pair<int, int>> choices;
        for (int i = 3; i < m; ++i)
            for (int j = 2; j < i; ++j)
                for (int k = 1; k < j; ++k)
                    for (int l = 0; l < k; ++l) {
                        int ids[] = {i, j, k, l};
                        int nm = 0, score = 0;
                        for (int y = 0; y < 4; ++y) {
                            int u = ids[y];
                            if (d[u] == minimum)
                                ++nm;
                            score -= 80 * d[u];
                            for (int z = 0; z < y; ++z)
                                score += popcount(U(p[u][ids[z]]));
                        }
                        if (nm >= 2)
                            choices.push_back({score, (1 << i) | (1 << j) | (1 << k) | (1 << l)});
                    }
        sort(choices.rbegin(), choices.rend());
        for (auto [score, mask] : choices) {
            Frame q(G);
            q.n = n;
            q.dep = dep;
            for (int i = 0; i < m; ++i)
                if (mask >> i & 1) {
                    q.x[q.m] = x[i];
                    q.d[q.m] = d[i];
                    ++q.m;
                }
            if (!q.record())
                throw logic_error("projected pair");
            string key = q.key4();
            if (memo.contains(key)) {
                ++stats.reused;
                return true;
            }
            if (forbidden.contains(key))
                continue;
            size_t pos = memoed.size();
            L save[N];
            copy_n(G.adj, n, save);

            memo.insert(key);
            memoed.push_back(key);
            try {
                q.expand();
                return true;
            } catch (Failed) {
                ++stats.failed;
                copy_n(save, n, G.adj);
                fill(G.adj + n, G.adj + N, L(0));
                while (memoed.size() > pos) {
                    memo.erase(memoed.back());
                    memoed.pop_back();
                }
                forbidden.insert(key);
            }
        }
        ++stats.larger;
        return false;
    }

    void apply() {
        if (h >= D)
            throw Failed{};
        Frame q(G);
        q.dep = dep + 1;
        q.n = n + 1;
        G.a[n] = g;
        int ext[B]{};
        for (int i = 0; i < m; ++i) {
            ext[i] = x[i];
            if (hit >> i & 1) {
                if ((keep >> i & 1) && b[i] != G.a[x[i]]) {
                    ext[i] = q.n++;
                    G.a[ext[i]] = b[i];
                    G.add(x[i], ext[i], -b[i]);
                }
                G.add(n, ext[i], f[i] - g);
            }
            if (keep >> i & 1) {
                q.x[q.m] = ext[i];
                q.d[q.m++] = d[i] + (int)(hit >> i & 1);
            }
        }
        q.x[q.m] = n;
        q.d[q.m++] = h;
        if (q.record())
            q.search();
        for (int i = 0; i < m; ++i) {
            if (hit >> i & 1) {
                G.del(n, ext[i]);
                if (ext[i] != x[i])
                    G.del(x[i], ext[i]);
            }
        }
    }
    void choose(U rem) {
        if (!rem) {
            apply();
            return;
        }
        int i = bit(rem);
        for (int w = 0; w < k; ++w) {
            if (enough(u[i] | (1 << mod(f[i] + w)), raised(i), h))
                continue;
            bool grow = false;

            // Directly through the new vertex from i, then through an old
            // terminal z to j. When i has a nontrivial bead, a path can use
            // i's old location. Without a bead it must avoid that location.
            for (U s = keep & ~(1U << i); s;) {
                int j = bit(s);
                int mask = 0;
                for (U t = hit & ~((1U << i) | (1U << j)); t;) {
                    int z = bit(t);
                    int v = p[z][j];
                    if (w == G.a[x[i]]) {
                        auto &cache = avoid[(i * m + j) * m + z];
                        if (cache < 0)
                            cache = G.paths(x[z], x[j], (1ULL << x[j]) | (1ULL << x[i]), G.a[x[z]]);
                        v = cache;
                    }
                    mask |= rot(v, f[z]);
                }
                extra[i][j] = rot(mask, f[i] + w - g);
                int all = extra[i][j] | p[i][j];
                if (j < i && (hit >> j & 1)) {
                    all |= extra[j][i] | (1 << mod(f[i] + f[j] - g + w + b[j]));
                }
                if (enough(all, raised(i), raised(j))) {
                    grow = true;
                    break;
                }
            }

            if (!grow) {
                b[i] = w;
                choose(rem);
            }
        }
    }
    void fix(U rem) {
        if (!rem) {
            ++stats.stars;
            for (U s = keep; s;) {
                int i = bit(s);
                u[i] = 0;
                for (U t = hit & ~(1U << i); t;) {
                    int j = bit(t);
                    u[i] |= rot(p[i][j], f[j]);
                }
                if (enough(u[i], raised(i), h))
                    return;
            }
            choose(keep & hit);
            return;
        }
        int i = bit(rem);
        for (int z = 0; z < k; ++z) {
            bool ok = true;
            for (U t = hit & ((1U << i) - 1); t;) {
                int j = bit(t);
                if (p[i][j] >> mod(g - z - f[j]) & 1) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                f[i] = z;
                fix(rem);
            }
        }
    }

    void search() {
        ++stats.nodes;
        if (G.phase == Phase::Probe && (--G.budget < 0 || dep >= 5))
            throw Failed{};
        if (m < 2)
            throw logic_error("lost every terminal");
        int minimum = *min_element(d, d + m);
        if (count(d, d + m, minimum) < 2)
            throw logic_error("unique minimum");
        if (wins())
            return;
        if (G.phase == Phase::Ordinary) {
#ifndef NO_PROBE
            if (triples_win())
                return;
#endif
            if (compress())
                return;
        }
        expand();
    }
    void expand() {
        if (m >= B - 1 || n + m + 2 >= N)
            throw logic_error("insufficient network capacity");
        stats.width = max(stats.width, m);
        stats.depth = max(stats.depth, dep);
        fill_n(avoid, m * m * m, int8_t(-1));
        for (U subset = (U(1) << m) - 1; subset; --subset) {
            if (popcount(subset) < 2)
                continue;
            hit = subset;
            h = D;
            keep = 0;
            int low = 0;
            for (int i = 0; i < m; ++i) {
                int e = raised(i);
                h = min(h, e);
                if (e < D)
                    keep |= U(1) << i;
                if (e == (G.phase == Phase::Aligned ? 3 : 2))
                    ++low;
            }
            if (h < popcount(subset))
                continue;
            if (low >= 2) {
                ++stats.resets;
                continue;
            }
            ++stats.hitsets;
            int z = countr_zero(hit);
            f[z] = 0;
            for (g = 0; g < k; ++g)
                fix(hit ^ (U(1) << z));
        }
    }
};

void report(const string &label) {
    cout << "PASS " << label << " states=" << stats.nodes << " stars=" << stats.stars
         << " hitsets=" << stats.hitsets << " resets=" << stats.resets
         << " aligned=" << stats.aligned << " triads=" << stats.triads << " cached=" << memo.size()
         << " reused=" << stats.reused << " rejected=" << stats.failed
         << " enlarged=" << stats.larger << " probes=" << proved.size() << " proven=" << proven
         << " depth=" << stats.depth << " width=" << stats.width << "\n"
         << flush;
}
int main(int argc, char **argv) {
    try {
        for (int i = 0; i < 5; ++i)
            for (int j = 0; j < 5; ++j) {
                Graph net;
                net.phase = Phase::Aligned;
                net.a[0] = i;
                net.a[1] = j;
                Frame t(net);
                t.n = t.m = 3;
                for (int x = 0; x < 3; ++x) {
                    t.x[x] = x;
                    t.d[x] = 3;
                    for (int y = 0; y < x; ++y)
                        net.all[x][y] = net.all[y][x] = 28;
                }
                net.free_of_third[0][1] = net.free_of_third[1][0] = 28;
                if (!t.record())
                    throw logic_error("initial aligned ranks");
                t.search();
            }
        report("aligned triple");
        stats = Stats{};
        for (int i = 0; i < 5; ++i)
            for (int j = i; j < 5; ++j)
                for (int l = j; l < 5; ++l)
                    if ((i + j + l) % 5) {
                        Graph net;
                        Frame t(net);
                        t.n = t.m = 3;
                        int r[] = {i, j, l};
                        for (int x = 0; x < 3; ++x) {
                            t.x[x] = x;
                            t.d[x] = 2;
                            net.a[x] = mod(-r[x]);
                            for (int y = 0; y < x; ++y)
                                net.add(x, y, r[x] + r[y]);
                        }
                        if (!t.record())
                            throw logic_error("initial triangle ranks");
                        t.search();
                        cerr << "triangle " << i << j << l << " total states " << stats.nodes
                             << " records " << memo.size() << "\n";
                    }
        if (argc > 1) {
            ofstream trace(argv[1]);
            for (const auto &record : memo) {
                trace << "K";
                for (unsigned char c : record)
                    trace << " " << int(c);
                trace << "\n";
            }
            for (const auto &[key, accepted] : proved)
                trace << "T " << key << " " << accepted << "\n";
            trace.close();
            if (!trace)
                throw runtime_error("cannot export records");
        }
        report("k=5 degree=6");
    } catch (Failed) {
        cerr << "INCOMPLETE extinction, visits " << stats.nodes << "\n";
        return 1;
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << "\n";
        return 1;
    }
}
