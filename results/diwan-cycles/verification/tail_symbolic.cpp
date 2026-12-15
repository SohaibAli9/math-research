// Independent check of TAIL.md using generic group-element variables.
// No assertion that gains are multiples of the gap t is used here.
#include "abelian.hpp"

struct Lit {
    V form;
    bool equal;
};
using Clause = vector<Lit>;
using Formula = vector<Clause>;
Lit eq(V v) {
    return {v, true};
}
Lit ne(V v) {
    return {v, false};
}
using Next = function<void(const System &)>;
constexpr int target = 3;
int maximum = 0;
Count walks = 0;
V hole(int a) {
    V t;
    t.c[0] = a;
    return t;
}

void solve(System S, const Formula &F, const Next &next) {

    ++stats.splits;
    size_t best = 100;
    V decision{};
    bool both = true, must = false;
    for (const Clause &cl : F) {
        bool sat = false;
        V current{};
        int n = 0;
        bool first = false;
        for (auto &l : cl) {
            V t = S.normal(l.form);
            if (t == V{}) {
                if (l.equal) {
                    sat = true;
                    break;
                }
            } else if (S.known(t)) {
                if (!l.equal) {
                    sat = true;
                    break;
                }
            } else {
                if (!n) {
                    current = t;
                    first = l.equal;
                }
                ++n;
            }
        }
        if (sat)
            continue;
        if (!n) {
            ++stats.bad;
            return;
        }
        if (size_t(n) < best) {
            best = n;
            decision = current;
            both = n != 1;
            must = first;
            if (!both)
                break;
        }
    }
    if (best == 100) {
        ++stats.leaves;
        next(S);
        return;
    }
    if (both || must) {
        System T = S;
        if (T.impose(decision))
            solve(move(T), F, next);
    }
    if (both || !must) {
        if (S.exclude(decision))
            solve(move(S), F, next);
    }
}

struct Data {
    Routes ordinary, bundle;
};
struct Paths {
    int m;
    vector<Data> tab;
    array<int, MAXN> marker;
    Paths(const Graph &g, const System &S) : m(int(g.t.size())), tab(m * m) {
        marker.fill(-1);
        for (int i = 0; i < m; ++i)
            marker[g.t[i].x] = i;
        for (int i = 0; i + 1 < m; ++i) {
            int x = g.t[i].x;
            dfs(g, S, i, x, unit(x), g.a[x], false);
        }
    }
    void dfs(const Graph &g, const System &S, int i, int x, Bits visited, const V &w,
             bool special) {
        ++walks;
        int j = marker[x];
        if (j > i) {
            auto &a = tab[i * m + j];
            record(special ? a.bundle : a.ordinary, S.reduce(w), visited);
        }
        for (auto &[y, z] : g.adj[x])
            if (!(visited & unit(y)))
                dfs(g, S, i, y, visited | unit(y), w + z + g.a[y], special || (x < 2 && y < 2));
    }
    const Data &get(int i, int j) const {
        if (i > j)
            swap(i, j);
        return tab[i * m + j];
    }
};
// Upper bound on the omitted values after normalizing the parameters.
vector<V> gaps(const System &S, const Data &d, Bits avoid = 0) {
    vector<V> ans;
    auto active = [&](const Route &r) {
        return any_of(r.supports.begin(), r.supports.end(), [&](Bits q) { return !(avoid & q); });
    };
    auto it = find_if(d.bundle.begin(), d.bundle.end(), active);
    if (it == d.bundle.end())
        return {V{}, V{}};
    for (int u = 0; u < 2; ++u) {
        V v = S.reduce(it->cost + hole(u));
        bool ok = true;
        for (auto &r : d.ordinary)
            if (active(r) && S.reduce(r.cost - v) == V{}) {
                ok = false;
                break;
            }
        for (auto &r : d.bundle)
            if (active(r) && S.known(S.normal(v - r.cost)) &&
                S.known(S.normal(v - r.cost - hole(1)))) {
                ok = false;
                break;
            }
        if (ok)
            ans.push_back(v);
    }
    return ans;
}
Count triads = 0;
bool three(const Graph &g, const System &S, const Paths &P) {
    int m = P.m;
    vector<vector<V>> r(m * m);
    for (int i = 1; i < m; ++i)
        for (int j = 0; j < i; ++j) {
            r[i * m + j] = r[j * m + i] = gaps(S, P.get(i, j));
            if (r[i * m + j].empty())
                return true;
        }
    for (int z = 0; z < m; ++z)
        if (g.t[z].d <= 2)
            for (int i = 1; i < m; ++i)
                for (int j = 0; j < i; ++j) {
                    if (z == i || z == j || min(g.t[i].d, g.t[j].d) > 2)
                        continue;
                    if (r[i * m + j].size() != 1 || r[i * m + z].size() != 1 ||
                        r[j * m + z].size() != 1)
                        continue;
                    V adj = g.a[g.t[z].x] - r[i * m + z][0] - r[j * m + z][0] + r[i * m + j][0];
                    if (S.reduce(adj) == V{} || gaps(S, P.get(i, j), unit(g.t[z].x)).size() <= 1)
                        return true;
                }
    return false;
}

void missing(Formula &out, const Data &d, bool twice) {
    if (d.bundle.empty())
        return;
    V t = hole(1), a = d.bundle.front().cost;
    Formula opts[2];
    for (int u = 0; u <= 1; ++u) {
        V x = a + hole(u);
        for (size_t j = 1; j < d.bundle.size(); ++j) {
            V y = x - d.bundle[j].cost;
            opts[u].push_back({eq(y), eq(y - t)});
        }
        for (auto &r : d.ordinary)
            opts[u].push_back({ne(x - r.cost)});
    }
    if (twice) {
        for (auto &side : opts)
            out.insert(out.end(), side.begin(), side.end());
    } else {
        for (auto &x : opts[0])
            for (auto &y : opts[1]) {
                auto cl = x;
                cl.insert(cl.end(), y.begin(), y.end());
                out.push_back(move(cl));
            }
    }
    maximum = max(maximum, int(out.size()));
    need(out.size() < 50000, "clause growth");
}

void require_shields(Formula &out, const Graph &g, int i, int j, const Data &d) {
    int bound = target - 1;
    if (min(g.t[i].d, g.t[j].d) > bound)
        return;
    auto outside = [&](const Route &a, const Route &b) {
        for (Bits x : a.supports)
            for (Bits y : b.supports)
                if (connected_shield(g, i, j, x | y, bound))
                    return true;
        return false;
    };
    for (auto &a : d.bundle) {
        for (auto &b : d.ordinary)
            if (outside(a, b))
                missing(out, Data{{b}, {a}}, true);
        for (auto &b : d.bundle)
            if (a.cost < b.cost && outside(a, b))
                missing(out, Data{{}, {a, b}}, true);
    }
}

vector<pair<Bits, Bits>> history;
void check(const System &S, const Graph &g);
void extend(const System &S, const Graph &G, Bits hit, const V &center, const vector<V> &gain,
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
    erase_if(g.t, [](Term z) { return z.d > target; });
    need(S.rel[0].c[0] != 1, "lost t");
    auto [T, H] = compact(S, move(g));
    need(T.rel[0].c[0] != 1, "lost bundle parameter");
    Paths P(H, T);
    Formula guards, needs;
    for (int i = 0; i < P.m; ++i)
        for (int j = 0; j < i; ++j) {
            auto &d = P.get(i, j);
            need(!d.bundle.empty(), "no path through the bundle");
            bool twice = max(H.t[i].d, H.t[j].d) <= target - 2;
            missing(needs, d, twice);
            if (!twice)
                require_shields(guards, H, i, j, d);
        }
    guards.insert(guards.end(), needs.begin(), needs.end());
    solve(T, guards, [&](const System &answer) {
        need(answer.rel[0].c[0] != 1, "lost t");
        auto [U, R] = compact(answer, H);
        need(U.rel[0].c[0] != 1, "zero bundle parameter");
        history.emplace_back(hit, split);
        check(U, R);
        history.pop_back();
    });
}

void beads(System S, const Graph &g, Bits hit, const V &center, const vector<V> &gain,
           const vector<V> &single, int h, Bits left, Bits split) {

    if (!left) {
        extend(S, g, hit, center, gain, single, h, split);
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
    auto d = [&](int i) { return g.t[i].d + int((hit >> i) & 1); };
    Bits live = 0;
    for (Bits s = hit; s;) {
        int i = take(s);
        if (d(i) <= target) {
            b[i] = A.variable();
            live |= unit(i);
        }
    }
    Formula init;
    for (Bits a = hit; a;) {
        int i = take(a);
        for (Bits bset = a; bset;) {
            int j = take(bset);
            V comp = center - f[i] - f[j];
            for (auto &r : P.get(i, j).ordinary)
                init.push_back({ne(comp - r.cost)});
            for (auto &r : P.get(i, j).bundle)
                init.push_back({eq(comp - r.cost), eq(comp - r.cost - hole(1))});
        }
    }
    solve(A, init, [&](const System &T) {
        Formula early;
        for (int i = 0; i < P.m; ++i)
            if (d(i) <= target) {
                Data nv;
                if (hit & unit(i))
                    record(nv.ordinary, T.reduce(b[i] + f[i]), 0);
                for (Bits s = hit & ~unit(i); s;) {
                    int j = take(s);
                    for (auto &r : P.get(i, j).ordinary)
                        record(nv.ordinary, T.reduce(r.cost + f[j]), 0);
                    for (auto &r : P.get(i, j).bundle)
                        record(nv.bundle, T.reduce(r.cost + f[j]), 0);
                }
                missing(early, nv, max(h, d(i)) <= target - 2);
                for (int j = 0; j < i; ++j)
                    if (d(j) <= target) {
                        if (!(hit & (unit(i) | unit(j))))
                            continue;
                        auto old = P.get(i, j);
                        if ((hit & unit(i)) && (hit & unit(j))) {
                            if (h <= target - 1 && min(d(i), d(j)) <= target - 1)
                                missing(early, old, true);
                            record(old.ordinary, T.reduce(b[i] + b[j] + f[i] + f[j] - center), 0);
                        }
                        missing(early, old, max(d(i), d(j)) <= target - 2);
                    }
            }
        solve(T, early, [&](const System &sol) { beads(sol, g, hit, center, f, b, h, live, 0); });
    });
}

void check(const System &S, const Graph &g) {

    int dep = int(history.size()), m = int(g.t.size());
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
    need(m >= 2, "terminal extinction");
    need(count(key.begin(), key.end(), key[0]) >= 2, "unique minimum cap");
    need(dep < 12, "depth limit");
    need(m < 24, "many terminals");
    Paths P(g, S);
    if (three(g, S, P)) {
        ++triads;
        return;
    }
    for (int size = m; size >= 2; --size)
        for (Bits hit = 1; hit < unit(m); ++hit) {
            if (popcount(hit) != size)
                continue;
            int h = target + 1, ones = 0;
            for (int i = 0; i < m; ++i) {
                int d = g.t[i].d + int((hit >> i) & 1);
                h = min(h, d);
                ones += int(d == 1);
            }
            if (ones >= 2) {
                ++stats.resets;
                continue;
            }
            star(S, g, P, hit, h);
        }
}
int main() {
    try {
        System S;
        Graph g;
        auto t = S.variable(), u = S.variable(), v = S.variable();
        need(S.exclude(t) && S.exclude(u) && S.exclude(v) && S.exclude(u + v) && S.exclude(u - t) &&
                 S.exclude(v - t) && S.exclude(u + v - t),
             "normal form");
        need(S.exclude(t + t), "nonbinary");
        g.add(u);
        g.add(v);
        g.add(V{});
        g.link(0, 1, -u - v);
        g.link(1, 2, V{});
        g.link(0, 2, V{});
        for (int i = 0; i < 3; ++i)
            g.t.push_back({i, 1});
        check(S, g);
        cout << "PASS symbolic tail states=" << stats.states << " stars=" << stats.stars
             << " refinements=" << stats.splits << " networks=" << stats.networks
             << " triads=" << triads << " resets=" << stats.resets
             << " max_depth=" << stats.maxdepth << " width=" << stats.maxt
             << " order=" << stats.maxn << " max_dimension=" << stats.maxdim << "\n";
        return 0;
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << "\n";
        return 1;
    }
}
