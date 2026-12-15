// Check positive certificates for the last three missing weights.
// The ambient group is unspecified. A run uses ordered pairs representing
// coefficients of t,u and exports the nonzero comparisons it relied upon.
// Paths are enumerated explicitly on new vertices over three or four ports.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Mask = unsigned;
using Wide = uint64_t;
struct P {
    int x = 0, y = 0;
    auto operator<=>(const P &) const = default;
};
constexpr P unknown{30000, 0};
int ax, bx, by;
constexpr int range_limit = 256;
bool used[range_limit + 1][2 * range_limit + 1]{};
void require(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}

P reduce(int x, int y) {
    if (by) {
        int q = y / by - int(y % by < 0);
        y -= q * by;
        x -= q * bx;
    }
    if (ax)
        x = (x % ax + ax) % ax;
    if (abs(x) > 20000 || abs(y) > 20000)
        throw overflow_error("coefficient range");
    return {x, y};
}
P operator+(P a, P b) {
    require(a != unknown && b != unknown, "unknown addition");
    return reduce(a.x + b.x, a.y + b.y);
}
P operator-(P a, P b) {
    require(a != unknown && b != unknown, "unknown subtraction");
    return reduce(a.x - b.x, a.y - b.y);
}
bool equal(P a, P b) {
    if (a == b)
        return true;
    if (a == unknown || b == unknown)
        return false;
    int x = a.x - b.x, y = a.y - b.y;
    if (x < 0 || (!x && y < 0)) {
        x = -x;
        y = -y;
    }
    if (x > range_limit || abs(y) > range_limit)
        throw overflow_error("comparison range");
    used[x][y + range_limit] = true;
    return false;
}
int first(Mask &m) {
    int p = countr_zero(m);
    m &= m - 1;
    return p;
}
int pop(Wide &m) {
    int p = countr_zero(m);
    m &= m - 1;
    return p;
}
Mask bit(int i) {
    return 1U << i;
}
Wide at(int i) {
    return Wide(1) << i;
}
struct Val {
    bool excluded = false;
    vector<P> list;
    // Distinct formal positive terms are allowed to coalesce. A positive
    // membership certificate uses only an equality. Exclusion from the list
    // of holes requires the indicated inequalities.
    bool has(P v) const {
        if (!excluded)
            return find(list.begin(), list.end(), v) != list.end();
        for (P x : list)
            if (equal(v, x))
                return false;
        return true;
    }
    bool full() const { return excluded && list.empty(); }
    int holes() const { return excluded ? int(list.size()) : 100; }
    bool includes(const Val &other) const {
        if (!other.excluded) {
            for (P v : other.list)
                if (!has(v))
                    return false;
        } else {
            if (!excluded)
                return false;
            for (P v : list)
                if (find(other.list.begin(), other.list.end(), v) == other.list.end())
                    return false;
        }
        return true;
    }
    void add(P x) {
        if (!excluded) {
            if (find(list.begin(), list.end(), x) == list.end())
                list.push_back(x);
        } else {
            auto it = find(list.begin(), list.end(), x);
            if (it != list.end())
                list.erase(it);
        }
    }
    void join(const Val &w, P delta = {}) {
        if (!w.excluded) {
            for (P x : w.list)
                add(x + delta);
        } else if (!excluded) {
            vector<P> missing;
            for (P x : w.list)
                if (!has(x + delta))
                    missing.push_back(x + delta);
            list = move(missing);
            excluded = true;
        } else {
            // The new holes are the intersection of two sets of holes.
            erase_if(list, [&](P x) { return w.has(x - delta); });
        }
    }
    bool gap(const Val &w) const {
        if (holes() != 2 || w.holes() != 2)
            return false;
        P d = list[1] - list[0];
        return d == w.list[1] - w.list[0] || d == w.list[0] - w.list[1];
    }
};

constexpr int N = 50, M = 12;
struct Row {
    int n = 0, d[4]{};
    P a[4]{};
    // Entries for each used pair of ports and subset of forbidden ports.
    // The fourth row block is not needed for a triple.
    array<array<Val, 4>, 6> support;
    Val joint[3];
    static int idx(int i, int j) {
        if (j > i)
            swap(i, j);
        return i * (i - 1) / 2 + j;
    }
    static int ban(int i, int j, Mask s) {
        int t = 0, b = 1;
        for (int p = 0; p < 4; ++p)
            if (p != i && p != j) {
                if (s & bit(p))
                    t += b;
                b *= 2;
            }
        return t;
    }
    const Val &get(int i, int j, Mask z = 0) const { return support[idx(i, j)][ban(i, j, z)]; }
    Val &get(int i, int j, Mask z = 0) { return support[idx(i, j)][ban(i, j, z)]; }
    int mincap() const { return *min_element(d, d + n); }
};
struct Count {
    Wide rows = 0, probes = 0, visits = 0, stars = 0, restarts = 0, checks = 0, larger = 0,
         triples = 0, quartets = 0;
    int width = 0, depth = 0;
} stats;

using Key = vector<int>;
void add(Key &k, P x) {
    k.push_back(x.x);
    k.push_back(x.y);
}
void link_key(Key &k, const Val &v) {
    require(v.excluded && 0 < v.holes() && v.holes() <= 3, "key must be an omitted set");
    array<P, 3> holes{};
    copy(v.list.begin(), v.list.end(), holes.begin());
    if (v.holes() == 3)
        sort(holes.begin(), holes.end());
    else if (v.holes() == 2 && holes[0] > holes[1])
        swap(holes[0], holes[1]);
    k.push_back(v.holes());
    for (int i = 0; i < v.holes(); i++)
        add(k, holes[i]);
}
vector<Row> records;
map<Key, vector<unsigned>> index_by_pairs;
Val original;
P point(istringstream &s, bool allow = false) {
    int x, y;
    require(bool(s >> x >> y), "missing coefficient");
    if (allow && x == unknown.x && y == 0)
        return unknown;
    require(abs(int64_t(x)) <= 20000 && abs(int64_t(y)) <= 20000, "record range");
    P t{x, y};
    require(reduce(x, y) == t, "unnormalized point");
    return t;
}
Val read_val(istringstream &s) {
    int n;
    require(bool(s >> n) && n >= -4 && n <= 50, "support length");
    Val q;
    q.excluded = n < 0;
    for (int i = 0; i < (n < 0 ? -n - 1 : n); ++i)
        q.list.push_back(point(s));
    return q;
}
void load_table(const string &path) {
    ifstream input(path);
    string magic, line;
    require(bool(input >> magic >> ax >> bx >> by) && magic == "THREE", "table header");
    require(ax >= 0 && by >= 0 && ax <= 150 && by <= 150 && abs(int64_t(bx)) <= 150, "lattice");
    require((by != 0 || bx == 0) && (ax == 0 || (0 <= bx && bx < ax)), "lattice normal form");
    original.excluded = true;
    original.list = {P{}, reduce(1, 0), reduce(0, 1)};
    for (int i = 0; i < 3; i++)
        for (int j = 0; j < i; j++)
            require(!equal(original.list[i], original.list[j]), "coincident initial holes");
    getline(input, line);
    while (getline(input, line)) {
        istringstream s(line);
        Row row;
        require(bool(s >> row.n) && (row.n == 3 || row.n == 4), "record type");
        Key key{row.n};
        for (int i = 0; i < row.n; i++) {
            int d;
            require(bool(s >> d) && d >= 3 && d <= 6, "cap");
            row.d[i] = d;
            row.a[i] = point(s, true);
            key.push_back(d);
            add(key, row.a[i]);
        }
        require(count(row.d, row.d + row.n, row.mincap()) >= 2, "uncertified minimum tie");
        if (row.n == 3)
            require(row.mincap() == 4 || row.mincap() == 5, "trial level");
        for (int i = 1; i < row.n; i++)
            for (int j = 0; j < i; j++) {
                for (Mask z = 0; z < bit(row.n); ++z)
                    if (!(z & (bit(i) | bit(j))))
                        row.get(i, j, z) = read_val(s);
                link_key(key, row.get(i, j));
            }
        if (row.n == 4)
            for (Val &q : row.joint)
                q = read_val(s);
        string extra;
        require(!(s >> extra), "trailing entry");
        index_by_pairs[key].push_back(records.size());
        records.push_back(move(row));
    }
    require(input.eof(), "input error");
}

// Treat each old segment as one jump. A wildcard port is available as the
// endpoint of a jump, but cannot make a contribution as a singleton.
struct Graph {
    const Row &root;
    P a[N]{}, edges[N][N]{};
    Wide adj[N]{};
    Mask wild = 0;
    explicit Graph(const Row &r) : root(r) {
        for (int i = 0; i < r.n; ++i) {
            a[i] = r.a[i];
            if (a[i] == unknown)
                wild |= bit(i);
        }
    }
    void put(int i, int j, P w) {
        edges[i][j] = edges[j][i] = w;
        adj[i] |= at(j);
        adj[j] |= at(i);
    }
    void remove(int i, int j) {
        adj[i] &= ~at(j);
        adj[j] &= ~at(i);
    }
    P value(int x) const { return a[x] == unknown ? P{} : a[x]; }
    void walk(int v, int end, int from, int to, Wide seen, Wide ban, int jumps, P sum,
              Val &out) const {
        if (v == end) {
            if (from >= 0) {
                walk(from, to, -1, -1, seen | at(from), ban, jumps, sum + value(from), out);
                return;
            }
            if ((wild & seen) & ~(jumps >= 16 ? 15U : Mask(jumps)))
                return;
            if (!jumps) {
                out.add(sum);
                return;
            }
            Mask first_pair = jumps & 15;
            if (jumps >= 16) {
                if (!(first_pair & 1U))
                    first_pair ^= 15U;
                out.join(root.joint[countr_zero(first_pair - 1) - 1], sum);
            } else {
                int i = first(first_pair), j = first(first_pair);
                int forbid = int((seen | ban) & (bit(root.n) - 1)) & ~jumps;
                out.join(root.get(i, j, forbid), sum);
            }
            return;
        }
        Wide unavailable = seen | ban;
        if (from >= 0)
            unavailable |= at(from) | at(to);
        for (Wide next = adj[v] & ~unavailable; next && !out.full();) {
            int z = pop(next);
            walk(z, end, from, to, seen | at(z), ban, jumps, sum + edges[v][z] + value(z), out);
        }
        if (v < root.n && jumps < 16 && !(jumps & bit(v))) {
            for (Wide next = (bit(root.n) - 1) & ~unavailable; next && !out.full();) {
                int z = pop(next);
                int mark = jumps ? jumps + 16 : int(bit(v) | bit(z));
                walk(z, end, from, to, seen | at(z), ban, mark, sum - value(v), out);
            }
        }
    }
    Val paths(int i, int j, Wide avoid = 0, int u = -1, int v = -1) const {
        Val q;
        walk(i, j, u, v, at(i), avoid, 0, value(i), q);
        return q;
    }
};

bool sufficient(const Val &q, int a, int b) {
    int u = max(a, b);
    return q.holes() < (u == 3 ? 3 : u == 4 ? 2 : 1);
}
bool translated(const Val &v) {
    if (v.holes() != 3)
        return false;
    for (P h : v.list) {
        bool match = true;
        for (P x : original.list) {
            P y = h + x;
            if (find(v.list.begin(), v.list.end(), y) == v.list.end())
                match = false;
        }
        if (match)
            return true;
    }
    return false;
}

struct Frame {
    Graph &g;
    int n = 0, v = 0, depth = 0;
    int pos[M]{}, d[M]{};
    Val p[M][M]{};
    unordered_map<unsigned, Val> cache;
    explicit Frame(Graph &graph) : g(graph) {}
    P a(int i) const { return g.a[pos[i]]; }
    void push(int x, int cap) {
        require(n < M, "mark storage");
        pos[n] = x;
        d[n++] = cap;
    }
    const Val &avoid(int i, int j, int z, int w = -1) {
        if (i > j)
            swap(i, j);
        if (w >= 0 && z > w)
            swap(z, w);
        unsigned id = (i << 12) + (j << 8) + (z << 4) + (w + 1);
        auto it = cache.find(id);
        if (it != cache.end())
            return it->second;
        Wide ban = at(pos[z]);
        if (w >= 0)
            ban |= at(pos[w]);
        return cache.emplace(id, g.paths(pos[i], pos[j], ban)).first->second;
    }
    const Val &joint(int i, int j, int k, int l) {
        if (i > j)
            swap(i, j);
        if (k > l)
            swap(k, l);
        if (i > k) {
            swap(i, k);
            swap(j, l);
        }
        unsigned id = (1U << 18) + (i << 12) + (j << 8) + (k << 4) + l;
        auto it = cache.find(id);
        if (it != cache.end())
            return it->second;
        return cache.emplace(id, g.paths(pos[i], pos[j], 0, pos[k], pos[l])).first->second;
    }
    bool read() {
        for (int i = 1; i < n; ++i)
            for (int j = 0; j < i; ++j) {
                auto a = g.paths(pos[i], pos[j]);
                if (sufficient(a, d[i], d[j]))
                    return false;
                require(a.holes() <= 3, "no translate on a pair");
                p[i][j] = p[j][i] = move(a);
            }
        return true;
    }
    bool direct() {
        for (int z = 0; z < n; ++z)
            if (d[z] <= 5)
                for (int i = 1; i < n; ++i)
                    if (i != z)
                        for (int j = 0; j < i; ++j)
                            if (j != z) {
                                auto &w = p[i][j];
                                if (w.holes() == 1 && min(d[i], d[j]) <= 5 &&
                                    p[i][z].holes() == 1 && p[j][z].holes() == 1) {
                                    const Val &free = avoid(i, j, z);
                                    if (free.holes() <= 1)
                                        return true;
                                    if (a(z) != unknown) {
                                        P target = p[i][z].list[0] + p[j][z].list[0] - a(z);
                                        if (w.list[0] == target || free.has(target))
                                            return true;
                                    }
                                }
                                if (max({d[i], d[j], d[z]}) <= 4 && w.gap(p[i][z]) &&
                                    w.gap(p[j][z]) && avoid(i, j, z).holes() <= 2)
                                    return true;
                            }
        return false;
    }
    bool quartet() {
        // A common sum is allowed. Only crossed sums at a proper split
        // impose an extra restriction from the two old disjoint paths.
        for (int i = 3; i < n; ++i)
            for (int j = 2; j < i; ++j)
                for (int k = 1; k < j; ++k)
                    for (int l = 0; l < k; ++l) {
                        int x[] = {j, k, l};
                        vector<P> sums[3];
                        for (int t = 0; t < 3; ++t) {
                            for (P a : p[i][x[t]].list)
                                for (P b : p[x[(t + 1) % 3]][x[(t + 2) % 3]].list)
                                    sums[t].push_back(a + b);
                        }
                        bool common = false;
                        for (P a : sums[0])
                            if (find(sums[1].begin(), sums[1].end(), a) != sums[1].end() &&
                                find(sums[2].begin(), sums[2].end(), a) != sums[2].end()) {
                                common = true;
                                break;
                            }
                        if (common)
                            continue;
                        // Keep the new inequalities only when this test really closes.
                        vector<pair<P, P>> unequal;
                        bool works = false;
                        for (int t = 0; t < 3 && !works; ++t) {
                            int y = (t + 1) % 3, z = (t + 2) % 3;
                            bool meet = false;
                            for (P a : sums[y])
                                for (P b : sums[z])
                                    if (a == b)
                                        meet = true;
                            if (!meet) {
                                for (P a : sums[y])
                                    for (P b : sums[z])
                                        unequal.emplace_back(a, b);
                                continue;
                            }
                            auto &a = joint(i, x[y], x[t], x[z]);
                            auto &b = joint(i, x[z], x[t], x[y]);
                            for (P w : sums[t])
                                if (!a.has(w) && !b.has(w)) {
                                    works = true;
                                    break;
                                }
                        }
                        if (!works) {
                            // Certify lack of a common sum under every allowed substitution.
                            for (P a : sums[0]) {
                                int missing =
                                    find(sums[1].begin(), sums[1].end(), a) == sums[1].end() ? 1
                                                                                             : 2;
                                for (P b : sums[missing])
                                    unequal.emplace_back(a, b);
                            }
                            for (auto [a, b] : unequal)
                                require(!equal(a, b), "quartet distinction");
                            ++stats.quartets;
                            return true;
                        }
                    }
        return false;
    }
    bool fits(Mask selected, int level) {
        int sub[4], m = 0;
        Key code{popcount(selected)};
        for (Mask r = selected; r;) {
            int i = first(r);
            sub[m++] = i;
            code.push_back(max(level, d[i]));
            add(code, a(i));
        }
        for (int i = 1; i < m; ++i)
            for (int j = 0; j < i; ++j)
                link_key(code, p[sub[i]][sub[j]]);
        auto it = index_by_pairs.find(code);
        if (it == index_by_pairs.end())
            return false;
        for (unsigned id : it->second) {
            const Row &row = records[id];
            bool ok = true;
            for (int i = 1; i < m && ok; ++i)
                for (int j = 0; j < i && ok; ++j) {
                    int u = sub[i], v = sub[j];
                    for (int k = 0; k < m; ++k)
                        if (k != i && k != j) {
                            if (!avoid(u, v, sub[k]).includes(row.get(i, j, bit(k)))) {
                                ok = false;
                                break;
                            }
                        }
                    if (m == 4 && ok) {
                        Mask rest = 15 ^ bit(i) ^ bit(j);
                        int k = first(rest), l = first(rest);
                        if (!avoid(u, v, sub[k], sub[l]).includes(row.get(i, j, bit(k) | bit(l))))
                            ok = false;
                    }
                }
            if (ok && m == 4) {
                for (int i = 1; i < 4; i++) {
                    Mask rest = 14 ^ bit(i);
                    int j = first(rest), k = first(rest);
                    if (!joint(sub[0], sub[i], sub[j], sub[k]).includes(row.joint[i - 1])) {
                        ok = false;
                        break;
                    }
                }
            }
            if (ok) {
                if (m == 4)
                    ++stats.larger;
                else
                    ++stats.triples;
                return true;
            }
        }
        return false;
    }
    bool project(int level, bool initial) {
        int low = *min_element(d, d + n);
        for (int b = 5; b >= 4 && b > level; --b) {
            for (int i = 2; i < n; i++)
                if (d[i] <= b + 1)
                    for (int j = 1; j < i; j++)
                        if (d[j] <= b + 1)
                            for (int k = 0; k < j; k++)
                                if (d[k] <= b + 1) {
                                    if ((d[i] > b) + (d[j] > b) + (d[k] > b) > 1)
                                        continue;
                                    if (fits(bit(i) | bit(j) | bit(k), b))
                                        return true;
                                }
        }
        if (!initial && level == 0 && low <= 5) {
            for (int i = 3; i < n; ++i)
                for (int j = 2; j < i; ++j)
                    for (int k = 1; k < j; k++)
                        for (int l = 0; l < k; l++) {
                            if ((d[i] == low) + (d[j] == low) + (d[k] == low) + (d[l] == low) >=
                                    2 &&
                                fits(bit(i) | bit(j) | bit(k) | bit(l), 0))
                                return true;
                        }
        }
        return false;
    }
    void visit(int level, bool initial = false);
};

// Enumerate gains from holes. Three hits determine a short list of center
// labels. With two hits the two routes to a surviving third mark must leave
// a common hole. All remaining candidate gains use the forbidden-cycle test.
struct Star {
    Frame &s;
    int level;
    int h = 0, pivot = 0;
    Mask hit = 0, keep = 0;
    P g{}, f[M]{}, b[M]{};
    array<Val, M> direct;
    int raised(int i) const { return s.d[i] + int(bool(hit & bit(i))); }
    void add_star() {
        Graph &graph = s.g;
        Frame t(graph);
        t.depth = s.depth + 1;
        int v = s.v;
        t.v = v + 1;
        require(v < N, "center capacity");
        graph.a[v] = g;
        int old[M];
        for (int i = 0; i < s.n; i++) {
            int y = s.pos[i];
            if (hit & bit(i)) {
                if ((keep & bit(i)) && !equal(b[i], s.a(i))) {
                    require(b[i] != unknown, "new unknown position");
                    require(t.v < N, "bead capacity");
                    y = t.v++;
                    graph.a[y] = b[i];
                    graph.put(s.pos[i], y, P{} - b[i]);
                }
                graph.put(y, v, f[i] - g);
            }
            if (keep & bit(i))
                t.push(y, raised(i));
            old[i] = y;
        }
        t.push(v, h);
        if (t.read())
            t.visit(level);
        for (Mask u = hit; u;) {
            int i = first(u);
            graph.remove(old[i], v);
            if (old[i] != s.pos[i])
                graph.remove(old[i], s.pos[i]);
        }
    }

    void mark(Mask left) {
        if (!left) {
            add_star();
            return;
        }
        int i = first(left);
        vector<P> options{s.a(i)};
        bool bounded = false;
        for (Mask rest = keep & ~bit(i); rest;) {
            int j = first(rest);
            Mask branch = hit & ~(bit(i) | bit(j));
            if (!branch)
                continue;
            int k = first(branch);
            for (P a : s.p[i][j].list)
                for (P c : s.p[k][j].list)
                    options.push_back(a - c + g - f[i] - f[k]);
            bounded = true;
            break;
        }
        require(bounded, "unbounded endpoint");
        sort(options.begin(), options.end());
        options.erase(unique(options.begin(), options.end()), options.end());
        for (P value : options) {
            b[i] = value;
            if (value != unknown) {
                Val t = direct[i];
                t.add(value + f[i]);
                if (sufficient(t, raised(i), h))
                    continue;
                bool ok = true;
                for (Mask r = keep & ~bit(i); r && ok;) {
                    int j = first(r);
                    Val q = s.p[i][j];
                    if ((hit & bit(j)) && j < i && b[j] != unknown)
                        q.add(value + b[j] + f[i] + f[j] - g);
                    for (Mask z = hit & ~(bit(i) | bit(j)); z;) {
                        int k = first(z);
                        const Val &p = equal(value, s.a(i)) ? s.avoid(k, j, i) : s.p[k][j];
                        q.join(p, value + f[i] + f[k] - g);
                    }
                    if (sufficient(q, raised(i), raised(j)))
                        ok = false;
                }
                if (!ok)
                    continue;
            }
            mark(left);
        }
    }
    void assign(Mask left) {
        if (left) {
            int i = first(left);
            for (P a : s.p[pivot][i].list) {
                f[i] = g - a;
                bool ok = true;
                for (Mask r = hit & ~(left | bit(i) | bit(pivot)); r;) {
                    int j = first(r);
                    if (s.p[i][j].has(g - f[i] - f[j])) {
                        ok = false;
                        break;
                    }
                }
                if (ok)
                    assign(left);
            }
            return;
        }
        ++stats.stars;
        if (h >= 7)
            throw runtime_error("uncovered final star");
        for (Mask u = keep; u;) {
            int i = first(u);
            Val q;
            for (Mask r = hit & ~bit(i); r;) {
                int j = first(r);
                q.join(s.p[i][j], f[j]);
            }
            if (sufficient(q, raised(i), h))
                return;
            direct[i] = move(q);
        }
        mark(hit & keep);
    }
    void run() {
        for (hit = 3; hit < bit(s.n); ++hit) {
            if (popcount(hit) < 2)
                continue;
            h = 7;
            keep = 0;
            Mask low = 0;
            for (int i = 0; i < s.n; ++i) {
                int x = raised(i);
                if (x <= 6)
                    keep |= bit(i);
                if (x == 3)
                    low |= bit(i);
                h = min(h, x);
            }
            if (popcount(low) >= 2) {
                int a = first(low), b = first(low);
                require(translated(s.p[a][b]), "unverified pair on restart");
                // All pairs carry some translated copy of the initial set.
                for (int i : {a, b}) {
                    bool found = false;
                    for (Mask r = hit; r;) {
                        int j = first(r);
                        for (P old : original.list) {
                            P offset = s.p[i][j].list[0] - old;
                            bool match = true;
                            for (P w : s.p[i][j].list) {
                                P q = w - offset;
                                if (find(original.list.begin(), original.list.end(), q) ==
                                    original.list.end())
                                    match = false;
                            }
                            if (match)
                                found = true;
                        }
                    }
                    require(found, "no translate from a hit");
                }
                ++stats.restarts;
                continue;
            }
            pivot = countr_zero(hit);
            if (pivot >= M)
                throw runtime_error("invalid pivot");
            f[pivot] = {};
            Mask next = hit ^ bit(pivot);
            int i = first(next);
            vector<P> centers;
            if (next) {
                int j = first(next);
                for (P x : s.p[pivot][i].list)
                    for (P y : s.p[pivot][j].list)
                        for (P z : s.p[i][j].list)
                            centers.push_back(x + y - z);
            } else {
                Mask available = keep & ~hit;
                require(available != 0, "no third position");
                int j = first(available);
                for (P x : s.p[pivot][i].list)
                    for (P y : s.p[pivot][j].list)
                        for (P z : s.p[i][j].list)
                            centers.push_back(x + y - z);
            }
            sort(centers.begin(), centers.end());
            centers.erase(unique(centers.begin(), centers.end()), centers.end());
            for (P label : centers) {
                g = label;
                assign(hit ^ bit(pivot));
            }
        }
    }
};
void Frame::visit(int level, bool initial) {
    if (depth > 32 || n < 3)
        throw runtime_error("uncovered depth or width");
    ++stats.visits;
    int low = *min_element(d, d + n);
    require(count(d, d + n, low) >= 2, "minimum tie");
    if (direct())
        return;
    if (n >= 4 && low >= 4 && quartet())
        return;
    if (project(level, initial))
        return;
    stats.depth = max(stats.depth, depth);
    stats.width = max(stats.width, n);
    Star engine{*this, level, 0, 0, 0, 0, {}, {}, {}, {}};
    engine.run();
}

void verify(const Row &r, int level) {
    Graph g(r);
    Frame f(g);
    f.v = r.n;
    for (int i = 0; i < r.n; ++i)
        f.push(i, r.d[i]);
    if (f.read())
        f.visit(level, true);
}
int main(int argc, char **argv) {
    try {
        if (argc != 2)
            throw invalid_argument("usage: check_missing TABLE");
        load_table(argv[1]);
        for (int level : {5, 4, 0}) {
            for (unsigned id = 0; id < records.size(); ++id) {
                auto &row = records[id];
                int n = row.n == 3 ? row.mincap() : 0;
                if (level != n)
                    continue;
                try {
                    verify(row, level);
                } catch (...) {
                    cerr << "failure in row " << id << " level " << level << "\n";
                    throw;
                }
                if (level)
                    ++stats.probes;
                else
                    ++stats.rows;
            }
        }
        require(stats.rows + stats.probes == records.size(), "unchecked record");
        Row start;
        start.n = 3;
        for (int i = 0; i < 3; i++) {
            start.d[i] = 3;
            start.a[i] = i == 2 ? P{} : unknown;
            for (int j = 0; j < i; ++j)
                start.get(i, j) = original;
        }
        start.get(0, 1, 4) = original;
        verify(start, 0);
        cout << "NEQ";
        for (int x = 0; x <= range_limit; ++x)
            for (int y = -range_limit; y <= range_limit; ++y)
                if (used[x][y + range_limit])
                    cout << " " << x << "," << y;
        cout << "\n";
        cout << "PASS " << ax << " " << bx << " " << by << " rows=" << stats.rows
             << " triples=" << stats.probes << " visits=" << stats.visits
             << " stars=" << stats.stars << " resets=" << stats.restarts
             << " record_uses=" << stats.larger << " triple_uses=" << stats.triples
             << " quartets=" << stats.quartets << " depth=" << stats.depth
             << " width=" << stats.width << "\n";
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << "\n";
        return 1;
    }
}
