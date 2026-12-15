// Verify the finite step for cubic three-edge sums of small pieces.
#include "menus.hpp"
#include <numeric>
using namespace std;

using Index = array<int, 12>;
struct Sym {
    Index image;
    int which[12][5];
};
struct Family {
    const Graph &g;
    vector<Sym> syms;
    uint64_t checked[2]{}, covered[2]{}, tries = 0;
    Index d;
    explicit Family(const Graph &base) : g(base) {
        Index w{};
        auto rec = [&](auto &&self, int i, unsigned free) -> void {
            if (i == g.n) {
                Sym p{};
                p.image = w;
                for (int v = 0; v < g.n; v++) {
                    p.which[v][1] = 1;
                    for (int j = 0; j < 3; j++) {
                        int z = w[g.a[v][j]];
                        auto t = g.a[w[v]];
                        auto k = int(find(t, t + 3, z) - t);
                        if (k == 3)
                            throw runtime_error("automorphism");
                        p.which[v][2 + j] = 2 + k;
                    }
                }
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
    Graph assemble(Index &offset) const {
        Graph h(0);
        int slot[12][3];
        for (int v = 0; v < g.n; v++) {
            int b = offset[v] = h.n, u = d[v];
            if (!u) {
                h.n++;
                fill_n(slot[v], 3, b);
            } else if (u == 1) {
                h.n += 3;
                for (int j = 0; j < 3; j++) {
                    slot[v][j] = b + j;
                    h.edge(b + j, b + (j + 1) % 3);
                }
            } else {
                h.n += 5;
                int t = 0;
                for (int j = 0; j < 3; j++)
                    slot[v][j] = b + (u == 2 + j ? 4 : t++);
                h.edge(b, b + 1);
                h.edge(b, b + 2);
                h.edge(b + 1, b + 3);
                for (int j = 0; j < 3; j++)
                    h.edge(b + 2 + j, b + 2 + (j + 1) % 3);
            }
        }
        for (int i = 0; i < g.n; i++)
            for (int j = 0; j < 3; j++) {
                int u = g.a[i][j];
                if (u < i)
                    continue;
                int k = int(find(g.a[u], g.a[u] + 3, i) - g.a[u]);
                h.edge(slot[i][j], slot[u][k]);
            }
        for (int i = 0; i < h.n; i++)
            if (h.d[i] != 3)
                throw runtime_error("assembly");
        return h;
    }
    void test(int z, int u) {
        Index offset{};
        auto h = assemble(offset);
        if (u < 0) {
            Pole p(h, offset[z]);
            Set pending;
            pending.set();
            while (pending.any()) {
                ++tries;
                int j = int(pending._Find_first());
                int v = p.solve(menus[j]);
                if (v < 0 || !compatible[v][j]) {
                    cout << "pole failure " << g.g6() << " " << h.g6() << " " << offset[z] << " "
                         << j << endl;
                    throw runtime_error("failed pole");
                }
                pending &= ~compatible[v];
            }
        } else {
            int i = offset[z], j = offset[u], y = h.n++;
            h.cut(i, j);
            h.edge(i, y);
            h.edge(j, y);
            Solver s(h);
            if (!s.run(4))
                throw runtime_error("marked closure");
            for (int i = 0; i < h.n; i++) {
                Bits seen = 0;
                for (int j = 0; j < h.d[i]; j++)
                    seen |= s.answer[h.a[i][j]];
                if (!single(s.answer[i]) || s.answer[i] > 8 || !s.answer[i] ||
                    (s.answer[i] & seen) || (i != y && popcount(seen) != 2))
                    throw runtime_error("closure witness");
            }
        }
    }
    void orbit(int z, int u) {
        bool mark = u >= 0;
        vector<const Sym *> stab;
        for (auto &p : syms) {
            int a = p.image[z], b = mark ? p.image[u] : -1;
            if (mark && a > b)
                swap(a, b);
            if (pair(a, b) < pair(z, u))
                return;
            if (a == z && b == u)
                stab.push_back(&p);
        }
        // An internal mark is tested only between two unexpanded vertices.
        // In the other test z is the undeformed vertex to be removed.
        auto rec = [&](auto &&self, int t, int order) -> void {
            if (t < g.n) {
                int last = (t == z || t == u) ? 0 : 4;
                for (int a = 0; a <= last; a++) {
                    d[t] = a;
                    self(self, t + 1, order + (a ? (a == 1 ? 2 : 4) : 0));
                }
                return;
            }
            if (order <= 20)
                return;
            int same = 0;
            for (auto p : stab) {
                int i = 0;
                for (; i < g.n; i++) {
                    int a = p->which[i][d[i]], b = d[p->image[i]];
                    // Compare the entire permuted tuple in a fixed order.
                    // Use the preimage tuple in natural slot order, via
                    // the inverse colour correspondence for each position.
                    if (a != b) {
                        int val = int(find(p->which[i], p->which[i] + 5, b) - p->which[i]);
                        if (val == 5)
                            throw runtime_error("invalid transport");
                        if (val < d[i])
                            return;
                        break;
                    }
                }
                same += i == g.n;
            }
            if (!same || syms.size() % same)
                throw runtime_error("orbit size");
            ++checked[mark];
            covered[mark] += syms.size() / same;
            test(z, u);
        };
        rec(rec, 0, g.n);
    }
    uint64_t expected(int fixed) const {
        // Compute the unquotiented count a second way. Exponents are
        // numbers of vertices added, with coefficient three for prisms.
        array<uint64_t, 61> counts{};
        counts[g.n] = 1;
        for (int i = fixed; i < g.n; i++) {
            auto old = counts;
            for (int j = 0; j <= 56; j++) {
                counts[j + 2] += old[j];
                counts[j + 4] += 3 * old[j];
            }
        }
        auto sum = accumulate(counts.begin() + 21, counts.end(), uint64_t(0));
        return sum * (fixed == 1 ? g.n : 3 * g.n / 2);
    }
    void run() {
        for (int i = 0; i < g.n; i++)
            orbit(i, -1);
        for (auto [i, j] : g.edges())
            orbit(i, j);
        if (covered[0] != expected(1) || covered[1] != expected(2))
            throw runtime_error("incomplete or duplicated orbits");
        cout << g.g6() << " aut=" << syms.size() << " pole=" << checked[0]
             << " total=" << covered[0] << " tries=" << tries << " closed=" << checked[1]
             << " total=" << covered[1] << endl;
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
    setup();
    Graph g;
    string line;
    while (getline(cin, line)) {
        g.read6(line);
        if (g.n < 4 || g.n > 12)
            throw runtime_error("small graph expected");
        for (int i = 0; i < g.n; i++)
            if (g.d[i] != 3)
                throw runtime_error("degree");
        if (prime(g))
            Family(g).run();
    }
}
