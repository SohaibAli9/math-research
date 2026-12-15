// Finite tests for the three-cut decomposition in ASSEMBLY.md.
#include "menus.hpp"
#include <numeric>
#include <unordered_map>
using namespace std;

using Index = array<int, 32>;
struct Sym {
    Index image;
};
constexpr int N = 13 * 13 * 13;
constexpr int LOOSE = 5, MARK = 6;
int loc[12], out[12], letter[4][4], flip[12], pow13[3] = {1, 13, 169};
unsigned ok[7][N][3], other[7][N][3], response[4096];
int norm[12][12][12];
unordered_map<uint64_t, Set> cover;

bool legal(int x, int a, int b, int c) {
    unsigned u = (1u << a) | (1u << b) | (1u << c);
    return !(u >> x & 1) && popcount(u) == 2;
}
// Position 2..4 specifies the port not on the top edge of the prism.
bool actual(int type, int a, int b, int c) {
    int u[3] = {loc[a], loc[b], loc[c]}, v[3] = {out[a], out[b], out[c]};
    if (type == 0)
        return u[0] == u[1] && u[0] == u[2] && legal(u[0], v[0], v[1], v[2]);
    if (type == 1) {
        for (int i = 0; i < 3; i++)
            if (!legal(u[i], v[i], u[(i + 1) % 3], u[(i + 2) % 3]))
                return false;
        return true;
    }
    int z = type - 2, x = (z + 1) % 3, y = (z + 2) % 3;
    for (int p = 0; p < 4; p++)
        for (int q = 0; q < 4; q++) {
            if (legal(u[x], u[y], p, v[x]) && legal(u[y], u[x], q, v[y]) &&
                legal(u[z], p, q, v[z]) && legal(p, u[x], q, u[z]) && legal(q, u[y], p, u[z]))
                return true;
        }
    return false;
}
void support(int type, int a, int b, int c) {
    int p[3] = {a, b, c};
    for (int z = 0; z < 8; ++z) {
        int w = 0;
        for (int i = 0; i < 3; i++)
            if (z >> i & 1)
                w += pow13[i] * (p[i] + 1);
        for (int i = 0; i < 3; i++) {
            ok[type][w][i] |= 1u << p[i];
            other[type][w][i] |= 1u << flip[p[i]];
        }
    }
}
Set serve(int a, int b, int c) {
    // All boxes accepting these three fixed outgoing half-edge pairs.
    Set m;
    for (int i = 0; i < 4; i++)
        if (i != loc[a] && i != out[a])
            for (int j = 0; j < 4; j++)
                if (j != loc[b] && j != out[b])
                    for (int k = 0; k < 4; k++)
                        if (k != loc[c] && k != out[c]) {
                            m.set(id[code({out[a], out[b], out[c], i, j, k})]);
                        }
    return m;
}
void init() {
    setup();
    int n = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if (i != j) {
                loc[n] = i;
                out[n] = j;
                letter[i][j] = n++;
            }
    for (int i = 0; i < 12; i++)
        flip[i] = letter[out[i]][loc[i]];
    Set admitted[6];
    for (int a = 0; a < 12; a++)
        for (int b = 0; b < 12; b++)
            for (int c = 0; c < 12; c++) {
                norm[a][b][c] = id[code({loc[a], loc[b], loc[c], out[a], out[b], out[c]})];
                auto m = serve(a, b, c);
                for (int t = 0; t < 5; t++)
                    if (actual(t, a, b, c)) {
                        support(t, a, b, c);
                        admitted[t] |= m;
                    }
                // The middle vertex of a marked edge has a common colour at its two ends.
                if (loc[a] == loc[b])
                    support(MARK, a, b, c);
            }
    if (admitted[0] != trivial || admitted[1] != triangle)
        throw runtime_error("primitive lists");
    Set common = admitted[1] & admitted[2] & admitted[3] & admitted[4];
    Set states;
    for (int a = 0; a < 12; a++)
        for (int b = 0; b < 12; b++)
            for (int c = 0; c < 12; c++) {
                if ((serve(a, b, c) & ~common).none()) {
                    support(LOOSE, a, b, c);
                    states.set(norm[a][b][c]);
                }
            }
    if (common.count() != 27 || states.count() != 5)
        throw runtime_error("loose states");
    for (int m = 0; m < 4096; m++)
        for (int a = 0; a < 12; a++)
            if (m >> a & 1)
                for (int f = 0; f < 4; f++) {
                    if (f != loc[a] && f != out[a])
                        response[m] |= 1u << letter[out[a]][f];
                }
}
Set coverage(unsigned a, unsigned b, unsigned c) {
    uint64_t key = uint64_t(a) << 24 | b << 12 | c;
    auto old = cover.find(key);
    if (old != cover.end())
        return old->second;
    Set v;
    for (unsigned x = a; x; x &= x - 1)
        for (unsigned y = b; y; y &= y - 1)
            for (unsigned z = c; z; z &= z - 1)
                v.set(norm[countr_zero(x)][countr_zero(y)][countr_zero(z)]);
    return cover[key] = v;
}
struct Edge {
    int a, i, b, j;
};
struct Instance {
    int n, len = 0;
    Index d{}, q{};
    Edge e[32];
    int at[3], pos[3];
    unsigned domain[3]{};
    uint64_t nodes = 0;

    Instance(const Graph &g, int z, unsigned marks) : n(g.n) {
        for (int j = 0; j < 3; j++) {
            int t = g.a[z][j];
            at[j] = t;
            pos[j] = find(g.a[t], g.a[t] + 3, z) - g.a[t];
            e[len++] = {t, pos[j], -1, j};
        }
        int j = 0;
        for (auto [v, t] : g.edges()) {
            bool on = marks >> j++ & 1;
            if (v == z || t == z) {
                if (on)
                    throw runtime_error("marked root");
                continue;
            }
            int a = find(g.a[v], g.a[v] + 3, t) - g.a[v], b = find(g.a[t], g.a[t] + 3, v) - g.a[t];
            if (on) {
                e[len++] = {v, a, n, 0};
                e[len++] = {t, b, n, 1};
                d[n++] = MARK;
            } else
                e[len++] = {v, a, t, b};
        }

        if (len >= 32)
            throw runtime_error("edge count");
    }
    unsigned choices(const Edge &w) const {
        unsigned a = ok[d[w.a]][q[w.a]][w.i];
        return a & (w.b < 0 ? domain[w.j] : other[d[w.b]][q[w.b]][w.j]);
    }
    bool rec(unsigned remaining) {
        ++nodes;
        if (!remaining)
            return true;
        int best = 20;
        unsigned options = 0;
        int t = -1;
        for (unsigned left = remaining; left; left &= left - 1) {
            int k = countr_zero(left);
            auto m = choices(e[k]);
            int cnt = popcount(m);
            if (!m)
                return false;
            if (cnt < best) {
                best = cnt;
                options = m;
                t = k;
                if (best == 1)
                    break;
            }
        }
        auto [a, i, b, j] = e[t];
        for (unsigned x = options; x; x &= x - 1) {
            int y = countr_zero(x);
            q[a] += pow13[i] * (1 + y);
            if (b >= 0)
                q[b] += pow13[j] * (1 + flip[y]);
            if (rec(remaining ^ (1u << t)))
                return true;
            q[a] -= pow13[i] * (1 + y);
            if (b >= 0)
                q[b] -= pow13[j] * (1 + flip[y]);
        }
        return false;
    }
    bool find_solution(int menu_index) {
        q.fill(0);
        for (int j = 0; j < 3; j++) {
            const auto &w = menus[menu_index];
            int y = w[j], f = w[j + 3];
            domain[j] = 0;
            for (int x = 0; x < 4; x++)
                if (x != y && x != f)
                    domain[j] |= 1u << letter[x][y];
        }
        if (!rec((1u << len) - 1))
            return false;
        // Certify the selected letters: every active incidence uses an
        // admitted tuple and each wire has reversed proper labels.
        for (int k = 0; k < len; k++) {
            auto [a, i, b, j] = e[k];
            int x = q[a] / pow13[i] % 13 - 1;
            if (x < 0 || !(ok[d[a]][q[a]][i] >> x & 1))
                throw runtime_error("local witness");
            if (b < 0) {
                if (!(domain[j] >> x & 1))
                    throw runtime_error("exterior request");
            } else if (q[b] / pow13[j] % 13 - 1 != flip[x] || !ok[d[b]][q[b]][j])
                throw runtime_error("wire");
        }
        return true;
    }
    bool all_menus(uint64_t &tries) {

        Set pending;
        pending.set();
        while (pending.any()) {
            ++tries;
            int j = pending._Find_first();
            if (!find_solution(j))
                return false;
            unsigned a[3];
            for (int i = 0; i < 3; i++) {
                int v = at[i], p = pos[i], rest = q[v] - pow13[p] * (q[v] / pow13[p] % 13);
                a[i] = response[ok[d[v]][rest][p]];
            }
            auto r = coverage(a[0], a[1], a[2]);
            if (!r[j])
                throw runtime_error("root certificate");
            pending &= ~r;
        }
        return true;
    }
};

// Join two abstract restrictions on one edge and verify that every choice
// of one triangle or an oriented prism at each end also passes the test.
unsigned pair_options(int t, int i, int j) {
    unsigned v = 0;

    for (int x = 0; x < 12; x++)
        if (out[x] == loc[i] && loc[x] != out[i])
            for (int y = 0; y < 12; y++)
                if (out[y] == loc[j] && loc[y] != out[j])
                    v |= ok[t][13 * (1 + x) + 169 * (1 + y)][0];
    return v;
}
void verify_pairs() {
    unsigned tab[6][12][12]{}, back[6][12][12]{};
    for (int t = 1; t <= 5; t++)
        for (int i = 0; i < 12; i++)
            for (int j = 0; j < 12; j++) {
                unsigned h = tab[t][i][j] = pair_options(t, i, j);
                for (; h; h &= h - 1)
                    back[t][i][j] |= 1u << flip[countr_zero(h)];
            }
    int tested = 0;
    for (int i = 0; i < 12; i++)
        for (int j = 0; j < 12; j++)
            for (int k = 0; k < 12; k++)
                for (int l = 0; l < 12; l++) {
                    if (!(tab[5][i][j] & back[5][k][l]))
                        continue;
                    ++tested;
                    for (int p = 1; p <= 4; p++)
                        for (int q = 1; q <= 4; q++)
                            if (!(tab[p][i][j] & back[q][k][l]))
                                throw runtime_error("coupled replacements");
                }
    cerr << "PASS compatible labelled four-port requests " << tested << endl;
}
// A request is (exterior, second forbidden colour). On a marked
// link it restricts the subdivision colour instead of the inner end.
bool allowed(int x, int request, bool marked) {
    if (marked)
        return out[x] != loc[request] && out[x] != out[request];
    return out[x] == loc[request] && loc[x] != out[request];
}
unsigned end_options(int type, int i, int j, int marks) {
    unsigned v = 0;
    for (int x = 0; x < 12; x++)
        if (allowed(x, i, marks & 2))
            for (int y = 0; y < 12; y++)
                if (allowed(y, j, marks & 4))
                    v |= ok[type][13 * (1 + x) + 169 * (1 + y)][0];
    return v;
}
unsigned backwards(unsigned u) {
    unsigned v = 0;
    for (; u; u &= u - 1)
        v |= 1u << flip[countr_zero(u)];
    return v;
}
void local_marks() {
    int stars = 0, pairs = 0;
    for (int t = 0; t < 5; t++)
        for (int m = 1; m < 8; m++) {
            if (popcount(unsigned(m)) < (t < 2 ? 2 : 1))
                continue;
            for (int i = 0; i < 12; i++)
                for (int j = 0; j < 12; j++)
                    for (int k = 0; k < 12; k++) {
                        unsigned choices = end_options(t, j, k, m);
                        bool yes = false;
                        for (unsigned z = choices; z; z &= z - 1)
                            if (allowed(countr_zero(z), i, m & 1))
                                yes = true;
                        if (!yes)
                            throw runtime_error("marked star");
                        ++stars;
                    }
        }
    for (int a = 0; a < 2; a++)
        for (int b = 0; b < 5; b++) {
            if (a == 0 && b == 0)
                continue;
            for (int i = 0; i < 12; i++)
                for (int j = 0; j < 12; j++)
                    for (int k = 0; k < 12; k++)
                        for (int l = 0; l < 12; l++) {
                            unsigned u = end_options(a, i, j, 2);
                            unsigned v = end_options(b, k, l, b < 2 ? 2 : 0);
                            if (!(u & backwards(v)))
                                throw runtime_error("marked pair");
                            ++pairs;
                        }
        }
    cerr << "PASS marked local requests stars=" << stars << " pairs=" << pairs << endl;
}
struct Family {
    const Graph &g;
    vector<Sym> syms;
    unsigned adj[16]{};
    uint64_t sizes[17][80]{}, expected[17]{}, certified[17]{};
    uint64_t tries = 0, nodes = 0, split = 0, checks = 0;
    unsigned best[1 << 14]{};
    unsigned endpoint[32]{}, index[16][16]{};
    vector<pair<int, int>> edges;
    explicit Family(const Graph &h) : g(h), edges(g.edges()) {
        for (int i = 0; i < g.n; i++)
            for (int j : g.a[i])
                adj[i] |= 1u << j;
        for (unsigned j = 0; j < edges.size(); j++) {
            auto [x, y] = edges[j];
            endpoint[j] = (1u << x) | (1u << y);
            index[x][y] = index[y][x] = j;
        }
        // A removable group can consist of isolated vertices and adjacent
        // pairs. Keep isolated vertices only for the four-vertex graph.
        for (unsigned x = 1; x < (1u << g.n); x++) {
            best[x] = x;
            for (unsigned t = x; t; t &= t - 1) {
                auto a = t & -t;
                unsigned u = adj[countr_zero(a)] & x;
                if (popcount(u) > (g.n == 4 ? 0 : 1)) {
                    auto b = u & -u;
                    u ^= b;
                    best[x] = best[x ^ a];
                    for (auto y : {b, (g.n == 4 ? b : u & -u)})
                        if (popcount(best[x ^ y]) > popcount(best[x]))
                            best[x] = best[x ^ y];
                    break;
                }
            }
        }
        // Number of concrete choices of order above 20 when the
        // unknown replacements are each a triangle or one of three prisms.
        for (int k = 0; k < 80; k++)
            sizes[0][k] = k > 20;
        for (int i = 1; i <= g.n; i++)
            for (int k = 0; k < 78; k++)
                sizes[i][k] = sizes[i - 1][k] + 3 * sizes[i - 1][k + 2];
        Index w{};
        auto rec = [&](auto &&self, int i, unsigned free) -> void {
            if (i == g.n) {
                Sym p{};
                p.image = w;
                syms.push_back(p);
                return;
            }
            for (unsigned m = free; m; m &= m - 1) {
                int j = countr_zero(m);
                bool yes = true;
                for (int k = 0; k < i; k++)
                    if (g.adjacent(i, k) != g.adjacent(j, w[k])) {
                        yes = false;
                        break;
                    }
                if (yes) {
                    w[i] = j;
                    self(self, i + 1, free ^ (1u << j));
                }
            }
        };
        rec(rec, 0, (1u << g.n) - 1);
        if (syms.empty())
            throw runtime_error("no identity");
    }

    void test(Instance &m, unsigned loose, int order, int k, uint64_t factor) {
        uint64_t ways =
            k ? (order < 8 ? 0 : (1ull << (2 * popcount(loose)))) : sizes[popcount(loose)][order];
        if (k && order < 8) {
            // Some minimum choices can be below the threshold with prisms still pending.
            if (order + 2 * popcount(loose) < 8)
                return;
        } else if (!ways)
            return;
        if (ways && m.all_menus(tries)) {
            ++checks;
            certified[k] += factor * ways;
            return;
        }
        if (!loose) {
            cerr << "failed " << g.g6() << " marks=" << k << " order=" << order << endl;
            throw runtime_error("uncertified concrete assignment");
        }
        ++split;
        int i = countr_zero(loose);
        loose &= loose - 1;
        for (int t = 1; t <= 4; t++) {
            m.d[i] = t;
            test(m, loose, order + 2 * (t > 1), k, factor);
        }
        m.d[i] = LOOSE;
    }
    uint64_t count(int k, int forced, int binary) const {
        array<uint64_t, 80> h{};
        h[g.n] = 1;
        for (int i = 0; i < g.n - 1 - forced; i++) {
            auto old = h;
            for (int j = 0; j <= 74; j++) {
                h[j + 2] += old[j];
                if (i >= binary)
                    h[j + 4] += 3 * old[j];
            }
        }
        return accumulate(h.begin() + (k ? 8 : 21), h.end(), uint64_t(0));
    }
    void run_matching(int z, unsigned mark, unsigned touched) {
        int k = popcount(mark);
        // Marked ends cannot be prisms. In a triangle-free base this is
        // also true at their neighbours. A marked end adjacent to another
        // marked end besides its mate cannot carry a triangle either.
        unsigned forced = 0, restricted = touched;
        if (g.n >= 6)
            for (unsigned w = touched; w; w &= w - 1) {
                unsigned j = countr_zero(w);
                restricted |= adj[j];
                if (popcount(adj[j] & touched) >= 2)
                    forced |= 1u << j;
            }
        restricted &= ~(1u << z);
        expected[k] += count(k, popcount(forced), popcount(restricted & ~forced));
        vector<const Sym *> stab;
        for (auto &p : syms) {
            if (p.image[z] < z)
                return;
            if (p.image[z] > z)
                continue;
            unsigned r = 0;
            for (unsigned m = mark; m; m &= m - 1) {
                auto [x, y] = edges[countr_zero(m)];
                r |= 1u << index[p.image[x]][p.image[y]];
            }
            if (r < mark)
                return;
            if (r == mark)
                stab.push_back(&p);
        }
        unsigned avail = ((1u << g.n) - 1 - (1u << z)) & ~forced;
        Instance model(g, z, mark);
        for (unsigned x = avail;; x = (x - 1) & avail) {
            if (x == 0 && (!k || g.n < 8))
                break;
            int same = 0;
            for (auto p : stab) {
                unsigned y = 0;
                for (unsigned bits = x; bits; bits &= bits - 1)
                    y |= 1u << p->image[countr_zero(bits)];
                if (y < x) {
                    same = 0;
                    break;
                }
                if (y == x)
                    ++same;
            }
            if (same) {
                if (syms.size() % same)
                    throw runtime_error("orbit size");
                unsigned loose = best[x & ~restricted];
                for (unsigned m = loose; m; m &= m - 1)
                    if (popcount(adj[countr_zero(m)] & loose) > (g.n == 4 ? 0 : 1))
                        throw runtime_error("group size");
                for (int i = 0; i < g.n; i++)
                    model.d[i] = (loose >> i & 1) ? LOOSE : int(x >> i & 1);
                auto rec = [&](auto &&self, unsigned mask, int order) -> void {
                    if (!mask) {
                        test(model, loose, order, k, syms.size() / same);
                        return;
                    }
                    int i = countr_zero(mask);
                    for (int t = 1; t <= 4; t++) {
                        model.d[i] = t;
                        self(self, mask & (mask - 1), order + 2 * (t > 1));
                    }
                };
                rec(rec, x & ~restricted & ~loose, g.n + 2 * popcount(x));
            }
            if (!x)
                break;
        }
        nodes += model.nodes;
    }
    void run() {
        for (int z = 0; z < g.n; z++) {
            auto rec = [&](auto &&self, unsigned j, unsigned mask, unsigned touched) -> void {
                run_matching(z, mask, touched);
                for (unsigned i = j; i < edges.size(); i++)
                    if (!(endpoint[i] & ((1u << z) | touched)))
                        self(self, i + 1, mask | (1u << i), touched | endpoint[i]);
            };
            rec(rec, 0, 0, 0);
        }
        for (int k = 0; k <= g.n; k++)
            if (expected[k] != certified[k])
                throw runtime_error("coverage count");
        cout << g.g6() << " aut=" << syms.size() << " cases=" << checks << " tries=" << tries
             << " split=" << split << " nodes=" << nodes << " totals";
        for (int k = 0; k <= (g.n - 1) / 2; k++)
            cout << " " << certified[k];
        cout << endl;
    }
};
bool prime(const Graph &g) {
    for (int m = 1; m < (1 << (g.n - 1)); m++) {
        auto k = popcount((unsigned)m);
        if (k <= 1 || k >= g.n - 1)
            continue;
        int e = 0;
        for (int i = 0; i < g.n; i++)
            if (m >> i & 1)
                for (int j : g.a[i])
                    e += !(m >> j & 1);
        if (e < 4)
            return false;
    }
    return true;
}
int main() {
    init();
    verify_pairs();
    local_marks();
    Graph g;
    string line;
    while (getline(cin, line)) {
        g.read6(line);
        if (g.n < 4 || g.n > 14)
            throw runtime_error("small graph expected");
        for (int i = 0; i < g.n; i++)
            if (g.d[i] != 3)
                throw runtime_error("degree");
        if (prime(g))
            Family(g).run();
    }
}
