// An edge with all but two labels. The two original endpoint labels are wild.
// Track coefficients of t in Z/oZ and ignore ordinary paths through those poles.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Bits = uint64_t;
using Count = uint64_t;
constexpr int MAXV = 55, MAXT = 14;
constexpr int WILD = -1000000000;
Bits at(int i) {
    return Bits(1) << i;
}
int pop(Bits &q) {
    int x = countr_zero(q);
    q &= q - 1;
    return x;
}
int period = 0, largest = 0, maxDepth = 0, maxWidth = 0, maxOrder = 0;
constexpr int depthLimit = 12;
Count nodes = 0, stars = 0, candidates = 0, paths = 0, resets = 0;
Count triples = 0;

int norm(int64_t a) {
    if (abs(a) > 100000000)
        throw overflow_error("coefficient overflow");
    if (!period) {
        largest = max(largest, int(abs(a)));
        return int(a);
    }
    return int((a % period + period) % period);
}
struct Values {
    int a[8]{}, n = 0;
    bool has(int x) const { return find(a, a + n, x) != a + n; }
    void put(int x) {
        if (has(x))
            return;
        if (n == 8)
            throw runtime_error("set capacity");
        a[n++] = x;
    }
    void remove(int x) {
        for (int i = 0; i < n; ++i)
            if (a[i] == x) {
                a[i] = a[--n];
                return;
            }
    }
    Values translated(int d) const {
        Values r;
        for (int i = 0; i < n; ++i)
            r.put(norm(a[i] + d));
        return r;
    }
    void meet(const Values &s) {
        for (int i = n - 1; i >= 0; --i)
            if (!s.has(a[i]))
                remove(a[i]);
    }
    Values minus(const Values &s) const {
        Values r;
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < s.n; ++j)
                r.put(norm(a[i] - s.a[j]));
        return r;
    }
    const int *begin() const { return a; }
    const int *end() const { return a + n; }
};
Values holes(int base) {
    Values v;
    v.put(base);
    v.put(norm(base + 1));
    return v;
}
Bits adj[MAXV]{};
int vertex[MAXV]{}, edgecost[MAXV][MAXV]{};
void link(int u, int v, int e) {
    if (adj[u] & at(v))
        throw runtime_error("duplicate edge");
    adj[u] |= at(v);
    adj[v] |= at(u);
    edgecost[u][v] = edgecost[v][u] = norm(e);
}
void remove_edge(int u, int v) {
    adj[u] &= ~at(v);
    adj[v] &= ~at(u);
}
struct Route {
    Bits support;
    int cost;
    bool special;
};
struct Trace {
    Bits hit;
    int g;
    vector<int> f, b;
};
vector<Trace> history;
void collect(int x, int y, Bits seen, int val, bool special, vector<Route> &routes) {
    if (x == y) {
        if (special || !(seen & 3)) {
            ++paths;
            routes.push_back({seen, val, special});
        }
        return;
    }
    for (Bits q = adj[x] & ~seen; q;) {
        int z = pop(q);
        collect(z, y, seen | at(z), norm(val + edgecost[x][z] + vertex[z]),
                special || (x < 2 && z < 2), routes);
    }
}

struct Frame {
    int dep = 0, n = 0, m = 0;
    int x[MAXT]{}, d[MAXT]{}; // actual model indices and relative degree caps
    Values r[MAXT][MAXT];
    Bits hit = 0, keep = 0;
    int g = 0, h = 0, f[MAXT]{}, b[MAXT]{};

    Values direct[MAXT], choices[MAXT];
    vector<Route> routes_at[MAXT][MAXT];

    const vector<Route> &options(int i, int j) const {
        return i > j ? routes_at[i][j] : routes_at[j][i];
    }
    void show() {
        cerr << "active";
        for (int i = 0; i < m; ++i)
            cerr << " " << x[i] << "/" << d[i];
        cerr << "\n";
        for (int i = 0; i < n; ++i) {
            cerr << i << ":" << vertex[i];
            for (Bits q = adj[i]; q;) {
                int j = pop(q);
                if (j > i)
                    cerr << " ->" << j << ":" << edgecost[i][j];
            }
            cerr << "\n";
        }
        for (int i = 1; i < m; ++i)
            for (int j = 0; j < i; ++j) {
                cerr << j << "," << i << ":";
                for (int y : r[i][j])
                    cerr << " " << y;
                cerr << "\n";
            }
    }
    [[noreturn]] void stop(string reason) {
        cerr << "OPEN " << reason << " depth " << dep << "\n";
        for (auto &z : history) {
            cerr << "hit " << z.hit << " g " << z.g << " f,b ";
            for (size_t i = 0; i < z.f.size(); ++i)
                if (z.hit & at(i))
                    cerr << " " << z.f[i] << "," << z.b[i];
            cerr << "\n";
        }
        show();
        throw runtime_error(reason);
    }
    bool shield(int i, int j, Bits excluded) {
        if (min(d[i], d[j]) > 2)
            return false;
        Bits low = 0;
        for (int a = 0; a < m; ++a)
            if (d[a] <= 2)
                low |= at(x[a]);
        low &= ~excluded;
        while (low) {
            int root = pop(low);
            Bits vis = at(root), q = vis, near = 0;
            while (q) {
                int v = pop(q);
                near |= adj[v];
                Bits add = adj[v] & ~(vis | excluded);
                vis |= add;
                q |= add;
            }
            if ((near & at(x[i])) && (near & at(x[j])))
                return true;
            low &= ~vis;
        }
        return false;
    }
    bool masks() {
        vector<Route> routes;
        for (int i = 1; i < m; ++i)
            for (int j = 0; j < i; ++j) {
                routes.clear();
                collect(x[i], x[j], at(x[i]), vertex[x[i]], false, routes);
                bool start = true;
                Values out;
                for (auto &q : routes)
                    if (q.special) {
                        if (start) {
                            out = holes(q.cost);
                            start = false;
                        } else
                            out.meet(holes(q.cost));
                        if (!out.n)
                            return false;
                    }
                if (start)
                    throw runtime_error("missing special path");
                for (auto &q : routes)
                    if (!q.special)
                        out.remove(q.cost);
                if (!out.n)
                    return false;
                if (out.n == 1) {
                    if (max(d[i], d[j]) <= 1)
                        return false;
                    if (min(d[i], d[j]) <= 2) {
                        for (auto &q : routes)
                            if (q.special)
                                for (auto &u : routes) {
                                    if (u.special) {
                                        auto z = holes(q.cost);
                                        z.meet(holes(u.cost));
                                        if (z.n == 2)
                                            continue;
                                    } else if (!holes(q.cost).has(u.cost))
                                        continue;
                                    if (shield(i, j, q.support | u.support))
                                        return false;
                                }
                    }
                }
                r[i][j] = r[j][i] = out;
                routes_at[i][j] = routes;
            }
        for (int z = 0; z < m; ++z)
            if (d[z] <= 2 && x[z] >= 2)
                for (int i = 1; i < m; ++i)
                    for (int j = 0; j < i; ++j) {
                        if (z == i || z == j || min(d[i], d[j]) > 2)
                            continue;
                        if (r[i][j].n != 1 || r[i][z].n != 1 || r[j][z].n != 1)
                            continue;
                        if (norm(vertex[x[z]] - r[i][z].a[0] - r[j][z].a[0] + r[i][j].a[0]) == 0) {
                            ++triples;
                            return false;
                        }
                        bool start = true;
                        Values v;
                        for (auto &a : options(i, j))
                            if (a.special && !(a.support & at(x[z]))) {
                                if (start) {
                                    v = holes(a.cost);
                                    start = false;
                                } else
                                    v.meet(holes(a.cost));
                            }
                        if (start)
                            continue;
                        for (auto &a : options(i, j))
                            if (!a.special && !(a.support & at(x[z])))
                                v.remove(a.cost);
                        if (v.n <= 1) {
                            ++triples;
                            return false;
                        }
                    }
        return true;
    }
    void apply() {
        ++candidates;
        Frame t;
        t.n = n + 1;
        t.dep = dep + 1;
        vertex[n] = g;
        int ext[MAXT];
        for (int i = 0; i < m; ++i) {
            int y = x[i];
            if (hit & at(i)) {
                if ((keep & at(i)) && b[i] != WILD && (y < 2 || vertex[y] != b[i])) {
                    y = t.n++;
                    vertex[y] = b[i];
                    link(x[i], y, -b[i]);
                }
                link(y, n, f[i] - g);
            }
            if (keep & at(i)) {
                t.x[t.m] = y;
                t.d[t.m++] = d[i] + int(bool(hit & at(i)));
            }
            ext[i] = y;
        }
        t.x[t.m] = n;
        t.d[t.m++] = h;
        if (t.masks()) {
            history.push_back({hit, g, vector<int>(f, f + m), vector<int>(b, b + m)});
            t.search();
            history.pop_back();
        }
        for (int i = 0; i < m; ++i)
            if (hit & at(i)) {
                remove_edge(ext[i], n);
                if (ext[i] != x[i])
                    remove_edge(x[i], ext[i]);
            }
    }
    void choose(Bits rem) {
        if (!rem) {
            apply();
            return;
        }
        int i = pop(rem);
        for (int w : choices[i]) {

            if (w != WILD) {
                Values possible = direct[i];
                possible.remove(norm(f[i] + w));
                if (!possible.n)
                    continue;
                bool ok = true;
                for (Bits q = keep & hit & (at(i) - 1); q;) {
                    int j = pop(q);
                    if (b[j] == WILD)
                        continue;
                    if (r[i][j].n == 1 && r[i][j].has(norm(f[i] + f[j] + w + b[j] - g))) {
                        ok = false;
                        break;
                    }
                }
                if (!ok)
                    continue;
            }
            b[i] = w;
            choose(rem);
        }
    }
    void star() {
        for (Bits q = hit; q;) {
            int i = pop(q);
            for (Bits s = q; s;) {
                int j = pop(s);
                if (!r[i][j].has(norm(g - f[i] - f[j])))
                    return;
                if (h <= 2 && max(d[i], d[j]) <= 2 && min(d[i], d[j]) <= 1 && r[i][j].n == 1)
                    return;
            }
        }
        ++stars;
        if (h > 3) {
            stop("extinction");
            return;
        }
        for (Bits q = keep; q;) {
            int i = pop(q);
            Bits a = hit & ~at(i);
            int k = pop(a);
            auto T = r[i][k].translated(f[k]);
            while (a) {
                int z = pop(a);
                T.meet(r[i][z].translated(f[z]));
            }
            if (!T.n || (T.n == 1 && d[i] + int(bool(hit & at(i))) <= 1 && h <= 1))
                return;
            direct[i] = T;
        }
        for (Bits q = keep & hit; q;) {
            int i = pop(q);
            // A moved endpoint i permits a route via the new center,
            // a distinct spoke z, and any old z-j path. Survival therefore
            // requires one member of R_ij - R_zj + g - f_i - f_z.
            Values options;
            bool first = true;
            for (Bits marks = keep & ~at(i); marks;) {
                int j = pop(marks);
                for (Bits ports = hit & ~(at(i) | at(j)); ports;) {
                    int z = pop(ports);
                    auto possible = r[i][j].minus(r[z][j]).translated(norm(g - f[i] - f[z]));
                    if (first) {
                        options = possible;
                        first = false;
                    } else
                        options.meet(possible);
                }
            }
            if (first) {
                stop("uncontrolled label");
                return;
            }
            options.put(x[i] < 2 ? WILD : vertex[x[i]]);
            choices[i] = options;
        }
        choose(keep & hit);
    }
    // Fix f_first=0. First select the missing values g-f_j on pairs
    // involving first. Then solve for g from a second pair, or the
    // comparison of two routes to a third terminal in a two-hit step.
    void gains(Bits rem, int firstseed, int p, int q) {

        if (rem) {
            int i = pop(rem);
            for (int y : r[firstseed][i]) {
                f[i] = y;
                gains(rem, firstseed, p, q);
            }
            return;
        }
        int saved[MAXT];
        copy(f, f + m, saved);
        Values centers;
        if (q < 0) {
            Bits other = (at(m) - 1) & ~hit;
            if (!other) {
                stop("no third mark");
                return;
            }
            int y = pop(other);
            centers = r[firstseed][y].minus(r[p][y]).translated(f[p]);
        } else {
            for (int y : r[p][q])
                centers.put(norm(f[p] + f[q] - y));
        }
        for (int y : centers) {

            g = y;
            for (Bits a = hit & ~at(firstseed); a;) {
                int i = pop(a);
                f[i] = norm(g - saved[i]);
            }
            star();
        }
        copy(saved, saved + m, f);
    }
    void search() {
        ++nodes;
        if (m < 3)
            stop("too few terminals");
        int minimum = *min_element(d, d + m);
        if (count(d, d + m, minimum) < 2)
            stop("unique minimum");
        maxDepth = max(maxDepth, dep);
        maxWidth = max(maxWidth, m);
        maxOrder = max(maxOrder, n);
        if (dep >= depthLimit || m + 2 > MAXT || n + m + 2 >= MAXV) {
            stop("limit");
            return;
        }
        for (Bits a = at(m) - 1; a; --a) {
            if (popcount(a) < 2)
                continue;
            hit = a;
            keep = 0;
            h = 4;
            int one = 0;
            for (int i = 0; i < m; ++i) {
                int bnd = d[i] + int(bool(hit & at(i)));
                h = min(h, bnd);
                if (bnd <= 3)
                    keep |= at(i);
                if (bnd == 1)
                    ++one;
            }
            if (one >= 2) {
                ++resets;
                continue;
            }
            Bits select = a;
            int first = pop(select), p = countr_zero(select);
            Bits more = select & ~at(p);
            int q = more ? countr_zero(more) : -1;
            f[first] = 0;
            gains(select, first, p, q);
        }
    }
};
void run(int order) {
    period = order;
    nodes = stars = candidates = paths = resets = triples = 0;
    maxDepth = maxWidth = maxOrder = 0;
    Frame f;
    f.n = f.m = 3;
    for (int i = 0; i < 3; ++i) {
        f.x[i] = i;
        f.d[i] = 1;
    }
    link(0, 1, 0);
    link(1, 2, 0);
    link(0, 2, 0);
    if (!f.masks())
        throw runtime_error("invalid initial masks");
    f.search();
    remove_edge(0, 1);
    remove_edge(1, 2);
    remove_edge(0, 2);
    cout << "PASS order=" << (period ? to_string(period) : "integer") << " states=" << nodes
         << " stars=" << stars << " candidates=" << candidates << " resets=" << resets
         << " triads=" << triples << " depth=" << maxDepth << " width=" << maxWidth
         << " graph_order=" << maxOrder << "\n";
}
int main() {
    try {
        run(0);
        const int cutoff = 2 * largest;
        for (int k = 3; k <= cutoff; ++k)
            run(k);
        cout << "PASS all orders >= 3, largest absolute integer coefficient=" << largest
             << ", individual checks through order " << cutoff << "\n";
        return 0;
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << "\n";
        return 1;
    }
}
