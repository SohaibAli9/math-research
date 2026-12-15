// Universal abelian rank certificate. This checks only the finite part of UNIFORM.md.
// Each label is a formal linear combination of group elements. Equality
// deductions use integer row operations only. No order or exponent is fixed.
#include "abelian.hpp"
constexpr int keep_cap = 4;

struct Test {
    int cap;
    vector<V> items;
    void put(const V &x) {
        if (find(items.begin(), items.end(), x) == items.end())
            items.push_back(x);
    }
};
using Rules = vector<Test>;
using Resume = function<void(const System &)>;
void refine(System S, const Rules &rules, const Resume &go) {
    ++stats.splits;
    vector<V> best;
    for (auto &test : rules) {
        if (int(test.items.size()) <= test.cap)
            continue;
        V distinct[4];
        int count = 0;
        for (auto &x : test.items) {
            V y = S.reduce(x);
            if (find(distinct, distinct + count, y) == distinct + count)
                distinct[count++] = y;
            if (count > test.cap)
                break;
        }
        if (count <= test.cap)
            continue;
        vector<V> choices;
        for (int i = 0; i < count; ++i)
            for (int j = 0; j < i; ++j) {
                V diff = S.normal(distinct[i] - distinct[j]);
                if (!S.known(diff) && find(choices.begin(), choices.end(), diff) == choices.end())
                    choices.push_back(diff);
            }
        if (choices.empty()) {
            ++stats.rank;
            return;
        }
        if (best.empty() || choices.size() < best.size())
            best = move(choices);
        if (best.size() == 1)
            break;
    }
    if (best.empty()) {
        ++stats.leaves;
        go(S);
        return;
    }
    for (auto &x : best) {
        System T = S;
        if (T.impose(x))
            refine(move(T), rules, go);
        else
            ++stats.bad;
        need(S.exclude(x), "equality and inequality");
    }
}
struct Paths {
    int m;
    vector<Routes> tab;
    array<int, MAXN> marker;
    Paths(const Graph &g, const System &S) : m(int(g.t.size())), tab(m * m) {
        marker.fill(-1);
        for (int i = 0; i < m; ++i)
            marker[g.t[i].x] = i;
        for (int i = 0; i + 1 < m; ++i) {
            int x = g.t[i].x;
            dfs(g, S, i, x, unit(x), g.a[x]);
        }
    }
    void dfs(const Graph &g, const System &S, int i, int x, Bits visited, const V &w) {
        int j = marker[x];
        if (j > i)
            record(tab[i * m + j], S.reduce(w), visited);
        for (auto &[y, z] : g.adj[x])
            if (!(visited & unit(y)))
                dfs(g, S, i, y, visited | unit(y), w + z + g.a[y]);
    }
    const Routes &get(int i, int j) const {
        if (i > j)
            swap(i, j);
        return tab[i * m + j];
    }
};

Rules guards(const Graph &g, const Paths &P, const System &S) {
    Rules tests;
    for (int i = 0; i < P.m; ++i)
        for (int j = 0; j < i; ++j) {
            if (max(g.t[i].d, g.t[j].d) <= 2) {
                for (auto &x : P.get(i, j))
                    for (auto &y : P.get(i, j)) {
                        V t = x.cost - y.cost;
                        if (S.reduce(t) != V{} && S.reduce(t + t) == V{})
                            tests.push_back({1, {x.cost, y.cost}});
                    }
            }
            if (min(g.t[i].d, g.t[j].d) > 4 || max(g.t[i].d, g.t[j].d) <= 3)
                continue;
            Routes r;
            for (auto &path : P.get(i, j)) {
                V cost = S.reduce(path.cost);
                for (auto bits : path.supports)
                    record(r, cost, bits);
            }
            need(r.size() <= 3, "unchecked cardinality");
            if (r.size() < 3)
                continue;
            for (Bits a : r[0].supports)
                for (Bits b : r[1].supports)
                    for (Bits c : r[2].supports)
                        if (connected_shield(g, i, j, a | b | c)) {
                            tests.push_back({2, {r[0].cost, r[1].cost, r[2].cost}});
                            goto next;
                        }
        next:;
        }
    return tests;
}

int depth = 0;
ofstream trace;
// Optional audit data. All coordinates refer to the current equation basis.
void write_trace(const System &S, const Graph &g) {
    size_t edges = 0;
    for (auto &row : g.adj)
        edges += row.size();
    trace << S.dim << " " << g.a.size() << " " << edges / 2 << " " << g.t.size() << " "
          << popcount(S.pivots) << " " << S.neq.size();
    auto emit = [&](const V &w) {
        for (int i = 0; i < S.dim; ++i)
            trace << " " << w.c[i];
    };
    for (auto [i, d] : g.t)
        trace << " " << i << " " << d;
    for (auto &x : g.a)
        emit(x);
    for (int i = 0; i < int(g.a.size()); ++i)
        for (auto &[j, w] : g.adj[i])
            if (i < j) {
                trace << " " << i << " " << j;
                emit(w);
            }
    for (int i = 0; i < S.dim; ++i)
        if (S.pivots & unit(i))
            emit(S.rel[i]);
    for (auto &x : S.neq)
        emit(x);
    trace << "\n";
}

void search(const System &S, const Graph &g);
void child(const System &S, const Graph &G, Bits hit, const V &center, const vector<V> &gain,
           const vector<V> &single, int h, Bits split) {
    ++stats.networks;
    Graph g = G;
    const int m = g.t.size(), v = g.add(center);
    for (int i = 0; i < m; ++i)
        if (hit & unit(i)) {
            int x = g.t[i].x;
            if (split & unit(i)) {
                int z = g.add(single[i]);
                g.link(x, z, -single[i]);
                x = z;
            }
            g.link(x, v, gain[i] - center);
            g.t[i] = {x, g.t[i].d + 1};
        }
    g.t.push_back({v, h});
    auto [T, H] = compact(S, move(g));
    Paths q(H, T);
    Rules all;
    for (int i = 0; i < q.m; ++i)
        for (int j = 0; j < i; ++j) {
            Test r{max(H.t[i].d, H.t[j].d) <= 3 ? 2 : 3, {}};
            for (auto &p : q.get(i, j))
                r.items.push_back(p.cost);
            if (int(r.items.size()) > r.cap)
                all.push_back(move(r));
        }
    refine(T, all, [&](const System &sol) {
        auto tests = guards(H, q, sol);
        refine(sol, tests, [&](const System &Vsys) {
            auto [U, R] = compact(Vsys, H);
            erase_if(R.t, [](Term t) { return t.d > keep_cap; });
            if (count_if(R.t.begin(), R.t.end(), [](Term t) { return t.d == 2; }) == 2) {
                vector<Term> chosen;
                for (auto t : R.t)
                    if (t.d == 2)
                        chosen.push_back(t);
                for (auto t : R.t)
                    if (t.d == 3 && chosen.size() < 4)
                        chosen.push_back(t);
                if (chosen.size() == 4)
                    R.t = move(chosen);
            }
            ++depth;
            search(U, R);
            --depth;
        });
    });
}

void beads(System S, const Graph &g, Bits hit, const V &center, const vector<V> &gain,
           const vector<V> &single, int h, Bits left, Bits split) {
    if (!left) {
        child(S, g, hit, center, gain, single, h, split);
        return;
    }
    int i = take(left);
    V t = S.normal(single[i] - g.a[g.t[i].x]);
    if (t == V{}) {
        beads(S, g, hit, center, gain, single, h, left, split);
        return;
    }
    if (!S.known(t)) {
        System T = S;
        if (T.impose(t))
            beads(move(T), g, hit, center, gain, single, h, left, split);
        need(S.exclude(t), "invalid bead");
    }
    beads(move(S), g, hit, center, gain, single, h, left, split | unit(i));
}
void star(const System &S, const Graph &g, const Paths &P, Bits hit, int h) {
    ++stats.stars;
    System A = S;
    V center = A.variable();
    vector<V> f(P.m), b(P.m);
    int first = countr_zero(hit);
    for (Bits s = hit; s;) {
        int i = take(s);
        if (i != first)
            f[i] = A.variable();
    }
    for (Bits s = hit; s;) {
        int i = take(s);
        b[i] = A.variable();
    }
    auto d = [&](int i) { return g.t[i].d + int((hit >> i) & 1); };
    Rules tests;
    for (int i = 0; i < P.m; ++i) {
        Test nv{max(h, d(i)) <= 3 ? 2 : 3, {}};
        if (hit & unit(i))
            nv.put(b[i] + f[i]);
        for (Bits s = hit & ~unit(i); s;) {
            int j = take(s);
            for (auto &t : P.get(i, j))
                nv.put(t.cost + f[j]);
        }
        if (int(nv.items.size()) > nv.cap)
            tests.push_back(move(nv));
        if (!(hit & unit(i)))
            continue;
        for (int j = 0; j < i; ++j)
            if (hit & unit(j)) {
                Test old{2, {}}, direct{max(d(i), d(j)) <= 3 ? 2 : 3, {}};
                V delta = f[i] + f[j] - center;
                for (auto &t : P.get(i, j)) {
                    need(A.exclude(t.cost + delta), "fresh center");
                    old.put(t.cost);
                    direct.put(t.cost);
                }
                if (h <= 4 && min(d(i), d(j)) <= 4 && old.items.size() > 2)
                    tests.push_back(move(old));
                direct.put(b[i] + b[j] + delta);
                if (int(direct.items.size()) > direct.cap)
                    tests.push_back(move(direct));
            }
    }
    refine(A, tests, [&](const System &answer) { beads(answer, g, hit, center, f, b, h, hit, 0); });
}
void search(const System &S, const Graph &g) {
    if (trace.is_open())
        write_trace(S, g);
    int dep = depth, m = int(g.t.size());
    need(dep < MAXN, "depth storage");
    ++stats.states;
    ++stats.peaks[dep];
    stats.maxn = max(stats.maxn, int(g.a.size()));
    stats.maxdepth = max(stats.maxdepth, dep);
    stats.maxt = max(stats.maxt, m);
    string key;
    for (auto t : g.t)
        key += char('0' + t.d);
    sort(key.begin(), key.end());
    ++stats.degrees[key];
    if (stats.states % 1000 == 0)
        stats.print();
    Paths P(g, S);
    need(m >= 2, "terminal extinction");
    need(count(key.begin(), key.end(), key[0]) >= 2, "unique minimum cap");
    need(dep < 12, "unexpected depth");
    need(m < 24, "many terminals");
    for (int size = min(m, keep_cap + 1); size >= 2; --size)
        for (Bits hit = 1; hit < unit(m); ++hit) {
            if (popcount(hit) != size)
                continue;
            int h = keep_cap + 1, two = 0;
            for (int i = 0; i < m; ++i) {
                int y = g.t[i].d + int((hit >> i) & 1);
                h = min(h, y);
                two += int(y == 2);
            }
            if (h < size)
                continue;
            if (two >= 2) {
                ++stats.resets;
                continue;
            }
            star(S, g, P, hit, h);
        }
}
int main(int argc, char **argv) {
    try {
        need(argc == 1 || argc == 2, "usage: uniform [diagnostic-output]");
        if (argc == 2) {
            trace.exceptions(ios::badbit | ios::failbit);
            trace.open(argv[1]);
        }
        System S;
        Graph g;
        V t[3];
        for (int i = 0; i < 3; ++i) {
            t[i] = S.variable();
            g.add(-t[i]);
            g.t.push_back({i, 2});
        }
        for (int i = 0; i < 3; ++i)
            for (int j = 0; j < i; ++j)
                g.link(i, j, t[i] + t[j]);
        need(S.exclude(t[0] + t[1] + t[2]), "triangle");
        search(S, g);
        if (trace.is_open())
            trace.close();
        cout << "PASS universal rank proof states=" << stats.states << " stars=" << stats.stars
             << " refinements=" << stats.splits << " networks=" << stats.networks
             << " max_depth=" << stats.maxdepth << " max_width=" << stats.maxt
             << " max_order=" << stats.maxn << " max_dimension=" << stats.maxdim << "\n";
        cout << "terminal caps";
        for (auto &[x, y] : stats.degrees)
            cout << " " << x << "=" << y;
        cout << "\n";
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << "\n";
        return 2;
    }
}
