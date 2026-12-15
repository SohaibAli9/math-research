#pragma once
// Integer equation arithmetic, graph storage, and connected-set test.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;

using Bits = uint32_t;
using Count = uint64_t;
constexpr int MAXD = 24, MAXN = 30;
constexpr int LBOUND = 1 << 27;

struct Stat {
    Count states = 0, splits = 0, stars = 0, networks = 0, leaves = 0, bad = 0, rank = 0,
          resets = 0;
    Count peaks[MAXN]{};
    int maxdim = 0, maxdepth = 0, maxt = 0, maxn = 0;
    map<string, Count> degrees;
    void print() const {
        cerr << "states=" << states << " splits=" << splits << " stars=" << stars
             << " networks=" << networks << " leaves=" << leaves << " inconsistent=" << bad
             << " rank=" << rank << " resets=" << resets << " maxdim=" << maxdim
             << " depth=" << maxdepth << " terminals=" << maxt << " order=" << maxn << "\n";
        for (auto &[x, y] : degrees)
            cerr << " " << x << ":" << y;
        cerr << "\n";
    }
} stats;
void need(bool x, const char *s) {
    if (!x)
        throw runtime_error(s);
}
int last(Bits mask) {
    return 31 - countl_zero(mask);
}
int take(Bits &s) {
    int i = countr_zero(s);
    s &= s - 1;
    return i;
}
Bits unit(int i) {
    return Bits(1) << i;
}
int bound(int64_t x) {
    if (x > LBOUND || x < -LBOUND)
        throw overflow_error("coefficient growth");
    return int(x);
}

struct V {
    array<int, MAXD> c{};
    bool operator==(const V &) const = default;
    bool operator<(const V &w) const { return c < w.c; }
    V operator-() const {
        V a;
        for (int i = 0; i < MAXD; ++i)
            a.c[i] = -c[i];
        return a;
    }
    V operator+(const V &w) const {
        V a;
        for (int i = 0; i < MAXD; ++i)
            a.c[i] = bound(int64_t(c[i]) + w.c[i]);
        return a;
    }
    V operator-(const V &w) const {
        V a;
        for (int i = 0; i < MAXD; ++i)
            a.c[i] = bound(int64_t(c[i]) - w.c[i]);
        return a;
    }
    void minus_multiple(const V &w, int q, int dim) {
        if (!q)
            return;
        for (int i = 0; i < dim; ++i)
            c[i] = bound(int64_t(c[i]) - int64_t(q) * w.c[i]);
    }
    int top(int n) const {
        for (int i = n - 1; i >= 0; --i)
            if (c[i])
                return i;
        return -1;
    }
};
ostream &operator<<(ostream &o, const V &v) {
    bool empty = true;
    for (int i = 0; i < MAXD; ++i)
        if (v.c[i]) {
            if (!empty && v.c[i] > 0)
                o << '+';
            empty = false;
            o << v.c[i] << char('a' + i);
        }
    if (empty)
        o << '0';
    return o;
}

struct System {
    int dim = 0;
    Bits pivots = 0;
    array<V, MAXD> rel{};
    vector<V> neq;
    V variable() {
        need(dim < MAXD, "variable capacity");
        V x;
        x.c[dim++] = 1;
        stats.maxdim = max(stats.maxdim, dim);
        return x;
    }
    V reduce(V x) const {
        for (Bits p = pivots; p;) {
            int i = last(p);
            p ^= unit(i);
            if (!x.c[i])
                continue;
            int a = x.c[i], b = rel[i].c[i];
            int q = a / b - (a % b < 0);
            x.minus_multiple(rel[i], q, i + 1);
        }
        return x;
    }
    V normal(const V &x) const {
        V y = reduce(x);
        return min(y, reduce(-y));
    }
    bool known(const V &x) const { return find(neq.begin(), neq.end(), x) != neq.end(); }
    bool exclude(const V &x) {
        V t = normal(x);
        if (t == V{})
            return false;
        if (!known(t))
            neq.push_back(t);
        return true;
    }
    // Insert x=0 using the Euclidean algorithm in each pivot column.
    bool impose(V x) {
        while (true) {
            int i = x.top(dim);
            if (i < 0)
                break;
            if (x.c[i] < 0)
                x = -x;
            if (!(pivots & unit(i))) {
                rel[i] = x;
                pivots |= unit(i);
                break;
            }
            if (x.c[i] < rel[i].c[i])
                swap(x, rel[i]);
            x.minus_multiple(rel[i], x.c[i] / rel[i].c[i], i + 1);
        }
        size_t used = 0;
        for (size_t j = 0; j < neq.size(); ++j) {
            V t = normal(neq[j]);
            if (t == V{})
                return false;
            if (find(neq.begin(), neq.begin() + used, t) == neq.begin() + used)
                neq[used++] = t;
        }
        neq.resize(used);
        return true;
    }
    void print() const {
        cerr << "dim=" << dim << " eq";
        for (int i = 0; i < dim; ++i)
            if (pivots & unit(i))
                cerr << " " << rel[i];
        cerr << " neq";
        for (auto &t : neq)
            cerr << " " << t;
        cerr << "\n";
    }
};

struct Term {
    int x, d;
};
using Edge = pair<int, V>;
struct Graph {
    vector<V> a;
    vector<vector<Edge>> adj;
    vector<Term> t;
    int add(V v) {
        need(a.size() < MAXN, "graph capacity");
        a.push_back(v);
        adj.emplace_back();
        return int(a.size()) - 1;
    }
    void link(int x, int y, V w) {
        adj[x].emplace_back(y, w);
        adj[y].emplace_back(x, w);
    }
    void print() const {
        cerr << "terms";
        for (auto [x, d] : t)
            cerr << " " << x << "/" << d;
        cerr << "\n";
        for (int i = 0; i < int(a.size()); ++i) {
            cerr << i << " " << a[i];
            for (auto &[j, w] : adj[i])
                if (j > i)
                    cerr << " ->" << j << ":" << w;
            cerr << "\n";
        }
    }
};

// Eliminate only coordinates with a unit pivot. Coordinates with torsion
// relations remain formal and their relations are carried forward.
pair<System, Graph> compact(const System &S, Graph g) {
    array<int, MAXD> id;
    id.fill(-1);
    System T;
    for (int i = 0; i < S.dim; ++i)
        if (S.rel[i].c[i] != 1)
            id[i] = T.dim++;
    auto compress = [&](V x) {
        V y;
        for (int i = 0; i < S.dim; ++i) {
            if (id[i] >= 0)
                y.c[id[i]] = x.c[i];
            else
                need(x.c[i] == 0, "uneliminated coordinate");
        }
        return y;
    };
    for (int i = 0; i < S.dim; ++i)
        if (id[i] >= 0 && (S.pivots & unit(i))) {
            V x = S.rel[i];
            int p = x.c[i];
            x.c[i] = 0;
            x = S.reduce(x);
            x.c[i] = p;
            T.rel[id[i]] = compress(x);
            T.pivots |= unit(id[i]);
        }
    for (auto &x : S.neq)
        need(T.exclude(compress(S.reduce(x))), "lost inequality in projection");
    for (auto &x : g.a)
        x = compress(S.reduce(x));
    for (auto &a : g.adj)
        for (auto &[to, x] : a)
            x = compress(S.reduce(x));
    return {T, move(g)};
}

struct Route {
    V cost;
    vector<Bits> supports;
    void add(Bits m) {
        for (Bits y : supports)
            if (!(y & ~m))
                return;
        erase_if(supports, [&](Bits y) { return !(m & ~y); });
        supports.push_back(m);
    }
};
using Routes = vector<Route>;
void record(Routes &paths, V x, Bits m) {
    for (auto &r : paths)
        if (r.cost == x) {
            r.add(m);
            return;
        }
    paths.push_back({x, {m}});
}
bool connected_shield(const Graph &g, int i, int j, Bits paths, int bound = 4) {
    int x = g.t[i].x, y = g.t[j].x;
    for (int z = 0; z < int(g.t.size()); ++z)
        if (z != i && z != j && g.t[z].d <= bound) {
            int v = g.t[z].x;
            if (paths & unit(v))
                continue;
            bool l = false, r = false;
            Bits used = paths | unit(v), q = unit(v);
            while (q) {
                int a = take(q);
                for (auto &[b, w] : g.adj[a]) {
                    if (b == x)
                        l = true;
                    if (b == y)
                        r = true;
                    if (!(used & unit(b)))
                        used |= unit(b), q |= unit(b);
                }
            }
            if (l && r)
                return true;
        }
    return false;
}
