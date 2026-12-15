// Carving width four. See WIDTH.md for the induction and the bridge cases.
// No graph catalogue is needed by this closure calculation.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <deque>
#include <iostream>
#include <vector>
#include <map>
using namespace std;

using Bits = uint64_t;
struct Mask {
    array<Bits, 14> w{};
    void set(int j) { w[j >> 6] |= Bits(1) << (j & 63); }
    bool has(int j) const { return (w[j >> 6] >> (j & 63)) & 1; }
    int size() const {
        int n = 0;
        for (auto x : w)
            n += popcount(x);
        return n;
    }
    bool contains(const Mask &t) const {
        for (int i = 0; i < 14; ++i)
            if (t.w[i] & ~w[i])
                return false;
        return true;
    }
    bool meets(const Mask &t) const {
        for (int i = 0; i < 14; ++i)
            if (t.w[i] & w[i])
                return true;
        return false;
    }
    auto operator<=>(const Mask &) const = default;
};
using Perm = array<int, 4>;
int power[] = {1, 12, 144, 1728, 20736};
int node[12], out[12], label[4][4];
int id[5][20736], num[5];
vector<Perm> perms[5];
vector<vector<int>> maps[5];
vector<Perm> keys[5];
Mask root[8], start3;
int state(Perm a, int n) {
    int j = 0;
    for (int i = 0; i < n; ++i)
        j = 12 * j + a[i];
    return j;
}
Perm digits(int cell, int n) {
    Perm p{};
    for (int i = n - 1; i >= 0; --i) {
        p[i] = cell % 12;
        cell /= 12;
    }
    return p;
}
Perm normalize(Perm a, int n) {
    int names[4] = {-1, -1, -1, -1}, cnt = 0;
    for (int i = 0; i < n; ++i) {
        int u = node[a[i]], v = out[a[i]];
        if (names[u] < 0)
            names[u] = cnt++;
        if (names[v] < 0)
            names[v] = cnt++;
        a[i] = label[names[u]][names[v]];
    }
    return a;
}
// One proper ordered colour pair has 12 values. Compress tuples by the
// order of first colour occurrence, then tabulate all port permutations.
void setup() {
    int j = 0;
    for (int i = 0; i < 4; ++i)
        for (int t = 0; t < 4; ++t)
            if (i != t) {
                node[j] = i;
                out[j] = t;
                label[i][t] = j++;
            }
    for (int n : {3, 4}) {
        map<Perm, int> codes;
        for (int a = 0; a < power[n]; ++a) {
            auto p = normalize(digits(a, n), n);
            auto it = codes.emplace(p, (int)codes.size());
            if (it.second)
                keys[n].push_back(p);
            id[n][a] = it.first->second;
        }
        num[n] = codes.size();
        Perm p{0, 1, 2, 3};
        do {
            perms[n].push_back(p);
            vector<int> lookup;
            for (auto t : keys[n]) {
                Perm z{};
                for (int i = 0; i < n; ++i)
                    z[i] = t[p[i]];
                lookup.push_back(id[n][state(z, n)]);
            }
            maps[n].push_back(move(lookup));
        } while (next_permutation(p.begin(), p.begin() + n));
    }
    assert(num[3] == 74 && num[4] == 868);
    for (int i = 0; i < num[3]; ++i) {
        auto p = keys[3][i];
        int loc = 0, ext = 0;
        for (int a = 0; a < 3; ++a) {
            loc |= 1 << node[p[a]];
            ext |= 1 << out[p[a]];
        }
        if (popcount((unsigned)loc) == 1 && popcount((unsigned)ext) == 2)
            start3.set(i);
        for (int m = 0; m < 8; ++m)
            for (int c = 0; c < 4; ++c) {
                int seen = 0;
                bool ok = true;
                for (int t = 0; t < 3; ++t) {
                    int y = p[t];
                    if (m >> t & 1) {
                        if (out[y] == c)
                            ok = false;
                        seen |= 1 << out[y];
                    } else {
                        if (out[y] != c)
                            ok = false;
                        seen |= 1 << node[y];
                    }
                }
                if (ok && popcount((unsigned)seen) == 2)
                    root[m].set(i);
            }
    }
}
// For BRIDGE the split is always {0,1} | {2,3}.
enum Kind { THREE = 0, FOUR = 1, BRIDGE = 2 };
int arity(int k) { return k == THREE ? 3 : 4; }
struct Row {
    Bits a = 0, b = 0, c = 0;
    void set(int i) {
        if (i < 64)
            a |= Bits(1) << i;
        else if (i < 128)
            b |= Bits(1) << (i - 64);
        else
            c |= Bits(1) << (i - 128);
    }
    void add(const Row &r) {
        a |= r.a;
        b |= r.b;
        c |= r.c;
    }
    bool meets(const Row &r) const { return (a & r.a) | (b & r.b) | (c & r.c); }
};
Row cross[3][4][144];
// For one or two links, map each joint tuple to every matching tuple
// on the opposite side. A bit in m indicates a single subdivision.
void cross_init() {
    for (int l = 1; l <= 2; ++l)
        for (int i = 0; i < power[l]; ++i)
            for (int j = 0; j < power[l]; ++j) {
                auto p = digits(i, l), q = digits(j, l);
                for (int m = 0; m < (1 << l); ++m) {
                    bool yes = true;
                    for (int t = 0; t < l; ++t) {
                        int x = p[t], y = q[t];
                        if ((m >> t) & 1) {
                            if (out[x] != out[y])
                                yes = false;
                        } else if (node[x] != out[y] || out[x] != node[y])
                            yes = false;
                    }
                    if (yes)
                        cross[l][m][i].set(j);
                }
            }
}
struct Part {
    bool seam;
    Mask f;
    vector<Row> rows[5];
};
struct Shape {
    int k, n;
    Mask f;
    bool alive = true;
    vector<Mask> orbit;
    vector<Part> variants[3];
    int count = 0;
};
deque<Shape> all;
vector<int> basis[3];
int capsize, marked;
long long trials = 0, checked = 0;
Mask relabel(int n, const Mask &f, int p) {
    Mask g;
    for (int j = 0; j < num[n]; ++j)
        if (f.has(j))
            g.set(maps[n][p][j]);
    return g;
}
// Retain the hardest profiles. The replacement must have at least the
// incoming capped size and at most its allowed colour tuples.
void add(int k, int n, const Mask &f) {
    ++trials;
    for (int j : basis[k]) {
        const auto &g = all[j];
        if (!g.alive || g.n < n)
            continue;
        for (auto &h : g.orbit)
            if (f.contains(h))
                return;
    }
    int w = arity(k);
    if (f.size() == 0) {
        cerr << "empty at n=" << n << endl;
        exit(2);
    }
    if (k == THREE && n == capsize) {
        for (int m = 0; m < (marked ? 8 : 1); ++m)
            if (!f.meets(root[m])) {
                cerr << "potential exception n=" << n << " marks=" << m << " rank=" << f.size()
                     << endl;
                exit(3);
            }
    }
    Shape g;
    g.k = k;
    g.n = n;
    g.f = f;
    g.count = f.size();
    for (int j = 0; j < (int)perms[w].size(); ++j) {
        auto p = perms[w][j];
        if (k == BRIDGE && p[0] / 2 != p[1] / 2)
            continue;
        auto h = relabel(w, f, j);
        if (find(g.orbit.begin(), g.orbit.end(), h) == g.orbit.end())
            g.orbit.push_back(h);
    }
    for (int j : basis[k]) {
        auto &a = all[j];
        if (!a.alive || a.n > n)
            continue;
        for (auto &h : g.orbit)
            if (a.f.contains(h)) {
                a.alive = false;
                break;
            }
    }
    basis[k].push_back((int)all.size());
    all.push_back(move(g));
}
// The last l ends will be joined. Keep the free pair in increasing order.
vector<Part> &get(Shape &a, int l) {
    auto &vs = a.variants[l];
    if (!vs.empty())
        return vs;
    int w = arity(a.k);
    for (int j = 0; j < (int)perms[w].size(); ++j) {
        auto p = perms[w][j];
        if (p[0] > p[1] && w - l == 2)
            continue;
        bool seam = a.k == BRIDGE && p[0] / 2 == p[1] / 2;
        Mask f = relabel(w, a.f, j);
        if (any_of(vs.begin(), vs.end(), [&](auto &t) { return t.seam == seam && t.f == f; }))
            continue;
        Part r;
        r.seam = seam;
        r.f = f;
        int nrows = power[w - l], ncols = power[l], length = marked ? 1 << l : 1;
        for (int t = 0; t <= length; ++t)
            r.rows[t].resize(nrows);
        for (int u = 0; u < nrows; ++u)
            for (int v = 0; v < ncols; ++v)
                if (f.has(id[w][u * ncols + v])) {
                    r.rows[0][u].set(v);
                    for (int m = 0; m < length; ++m)
                        r.rows[m + 1][u].add(cross[l][m][v]);
                }
        vs.push_back(move(r));
    }
    return vs;
}
// A seam means a child bridge with both joined ends on the same side.
// The two exclusions below would create a cut of size two in the core.
void combine(Shape &a, Shape &b) {
    int l = (a.k == THREE && b.k == THREE) ? 1 : 2;
    int x = arity(a.k) - l, y = arity(b.k) - l, z = x + y;
    int n = min(capsize, a.n + b.n);
    auto &av = get(a, l);
    auto &bv = get(b, l);
    for (auto &p : av)
        for (auto &q : bv) {
            if (p.seam && (q.seam || y == 1))
                continue;
            if (q.seam && x == 1)
                continue;
            int k = (l == 1 || p.seam || q.seam) ? BRIDGE : (z == 3 ? THREE : FOUR);
            for (int m = 0; m < (marked ? 1 << l : 1); ++m) {
                const auto &first = p.rows[0];
                const auto &second = q.rows[m + 1];
                Mask f;
                for (int j = 0; j < num[z]; ++j) {
                    auto t = keys[z][j];
                    int u = x == 1 ? t[0] : t[0] * 12 + t[1];
                    int v = y == 1 ? t[x] : t[x] * 12 + t[x + 1];
                    if (first[u].meets(second[v]))
                        f.set(j);
                }
                add(k, n, f);
            }
        }
}
void progress(int current) {
    cerr << current << " / " << all.size() << " used=" << checked << " products=" << trials
         << " live=";
    for (auto &v : basis)
        cerr << count_if(v.begin(), v.end(), [](int j) { return all[j].alive; }) << " ";
    cerr << endl;
}
int main(int argc, char **argv) {
    capsize = argc >= 2 ? atoi(argv[1]) : 11;
    marked = argc >= 3 ? atoi(argv[2]) : 1;
    setup();
    cross_init();
    add(THREE, 1, start3);
    for (int j = 0; j < (int)all.size(); ++j) {
        auto &a = all[j];
        if (!a.alive)
            continue;
        ++checked;
        if (checked % 20 == 0)
            progress(j);
        for (int i = 0; i <= j && a.alive; ++i)
            if (all[i].alive)
                combine(a, all[i]);
    }
    progress((int)all.size());
    for (auto &v : basis) {
        map<int, int> hist;
        for (int i : v)
            if (all[i].alive)
                ++hist[all[i].n];
        for (auto [key, count] : hist)
            cout << key << ":" << count << " ";
        cout << endl;
    }
    return 0;
}
