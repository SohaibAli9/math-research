// Check the system in Section 2 of FORESTS.md, and separately the original
// prescribed-neighbourhood colouring problem. Input is a connected cubic list.
#include "../exploration/solve.hpp"
#include <iostream>
using namespace std;

using Mask = uint32_t;
Mask flag(int i) { return 1u << i; }
struct Trial {
    const Graph &g;
    Mask all, adj[32], s;
    int c[32], parent[32], seq[32], tree[32], k, components;
    uint64_t forests = 0, weaksets = 0, exceptions = 0, negative = 0;
    vector<Mask> pending;
    explicit Trial(const Graph &h) : g(h), all(flag(g.n) - 1) {
        for (int i = 0; i < g.n; i++) {
            adj[i] = 0;
            for (auto u : g.a[i])
                adj[i] |= flag(u);
        }
    }
    bool forest() {
        Mask seen = 0;
        k = components = 0;
        for (Mask o = s; o; o &= o - 1) {
            int root = countr_zero(o);
            if (seen & flag(root))
                continue;
            int j = k;
            seq[k++] = root;
            parent[root] = -1;
            seen |= flag(root);
            for (; j < k; j++) {
                int v = seq[j];
                tree[v] = components;
                for (int w : g.a[v]) {
                    if (w == parent[v] || !(s & flag(w)))
                        continue;
                    if (seen & flag(w))
                        return false;
                    seq[k++] = w;
                    parent[w] = v;
                    seen |= flag(w);
                }
            }
            ++components;
        }
        return true;
    }
    bool pseudoforest() {
        Mask seen = 0;
        for (Mask o = s; o; o &= o - 1) {
            int root = countr_zero(o);
            if (seen & flag(root))
                continue;
            int n = 1, degree = 0;
            seq[0] = root;
            seen |= flag(root);
            for (int j = 0; j < n; j++) {
                int v = seq[j];
                for (int w : g.a[v]) {
                    if (!(s & flag(w)))
                        continue;
                    ++degree;
                    if (seen & flag(w))
                        continue;
                    seq[n++] = w;
                    seen |= flag(w);
                }
            }
            if (degree > 2 * n)
                return false;
        }
        return true;
    }
    bool rec(Mask free) {
        if (!free) {
            for (int i = 0; i < g.n; i++) {
                int seen = 0;
                for (int u : g.a[i])
                    seen |= flag(c[u]);
                if ((seen & flag(c[i])) || (!(s & flag(i)) && c[i] == 3) ||
                    ((s & flag(i)) && popcount((unsigned)seen) != 2))
                    throw runtime_error("invalid direct witness");
            }
            return true;
        }
        int best = -1;
        unsigned choices = 31;
        for (Mask o = free; o; o &= o - 1) {
            int i = countr_zero(o);
            unsigned q = (s & flag(i)) ? 15 : 7;
            for (auto v : g.a[i]) {
                if (c[v] >= 0)
                    q &= ~(1u << c[v]);
                if (!(s & flag(v)))
                    continue;
                auto p = g.a[v];
                int x = p[0] == i ? p[2] : p[0], y = p[1] == i ? p[2] : p[1];
                if (c[x] >= 0 && c[y] >= 0) {
                    if (c[x] == c[y])
                        q &= ~(1u << c[x]);
                    else
                        q &= (1u << c[x]) | (1u << c[y]);
                }
            }
            if (!q)
                return false;
            if (popcount(q) < popcount(choices)) {
                choices = q;
                best = i;
            }
        }
        while (choices) {
            c[best] = countr_zero(choices);
            choices &= choices - 1;
            if (rec(free ^ flag(best)))
                return true;
            c[best] = -1;
        }
        return false;
    }
    void check_signal() {
        Mask mono[32] = {};
        int imbalance = 0;
        // c holds field values outside s and computed child-to-parent values inside
        // s.
        for (int j = k - 1; j >= 0; j--) {
            int v = seq[j], i = tree[v], sum = 0;
            unsigned touched = 0;
            for (auto w : g.a[v])
                if (w != parent[v]) {
                    sum += c[w];
                    touched |= flag(c[w]);
                }
            if (parent[v] < 0 && sum % 3)
                imbalance |= flag(i);
            c[v] = (6 - sum) % 3;
            if (popcount(touched) == 1)
                mono[i] |= flag(v);
        }
        erase_if(pending, [&](Mask weak) {
            for (int i = 0; i < components; i++) {
                if (!(imbalance & flag(i)) && !(mono[i] & ~weak))
                    return false;
            }
            return true;
        });
    }
    void values(Mask free, int used) {
        if (!free) {
            check_signal();
            return;
        }
        int best = -1;
        unsigned choices = 15;
        for (Mask o = free; o; o &= o - 1) {
            int i = countr_zero(o);
            unsigned q = 7;
            for (int v : g.a[i])
                if (!((s | free) & flag(v)))
                    q &= ~flag(c[v]);
            if (!q)
                return;
            if (popcount(q) < popcount(choices)) {
                choices = q;
                best = i;
            }
        }
        choices &= flag(min(3, used + 1)) - 1;
        while (choices && !pending.empty()) {
            c[best] = countr_zero(choices);
            choices &= choices - 1;
            values(free ^ flag(best), max(used, c[best] + 1));
        }
    }
    void marks(Mask left, Mask weak) {
        if (!left) {
            pending.push_back(weak);
            return;
        }
        int v = countr_zero(left);
        left ^= flag(v);
        marks(left, weak);
        marks(left & ~adj[v], weak | flag(v));
    }
    void run(bool signals, bool direct, bool pseudo) {
        for (s = 0; s < all; s++) {
            if (pseudo ? !pseudoforest() : !forest())
                continue;
            ++forests;
            if (direct) {
                int v = countr_zero(all ^ s);
                fill_n(c, g.n, -1);
                c[v] = 0;
                if (!rec(all ^ flag(v))) {
                    ++negative;
                    cout << "direct " << g.g6() << " s=" << s << endl;
                    if (g.n != 4 && !(g.g6() == "GCY^B_" && (s == 208 || s == 210 || s == 212)))
                        throw runtime_error("direct exception");
                }
            }
            if (signals) {
                pending.clear();
                marks(s, 0);
                weaksets += pending.size();
                values(all ^ s, 0);
                for (auto weak : pending) {
                    ++exceptions;
                    cout << "signals " << g.g6() << " s=" << s << " weak=" << weak << endl;
                    if (g.n != 4 && !(g.g6() == "GCY^B_" && (weak & 208) == 208))
                        throw runtime_error("signal exception");
                }
            }
        }
    }
};
int main(int argc, char **argv) {
    bool signals = argc == 1 || string(argv[1]) == "--signals";
    bool pseudo = argc == 2 && string(argv[1]) == "--pseudo";
    bool direct = pseudo || argc == 1 || string(argv[1]) == "--direct";
    if (!signals && !direct)
        throw runtime_error("expected --signals, --direct, --pseudo or no option");
    Graph g;
    string line;
    uint64_t total = 0, f = 0, w = 0, e = 0, b = 0;
    while (getline(cin, line)) {
        g.read6(line);
        if (g.n > 20)
            throw runtime_error("small graph expected");
        for (int i = 0; i < g.n; i++)
            if (g.d[i] != 3)
                throw runtime_error("cubic graph expected");
        if (!g.bridgeless())
            continue;
        bool c3 = true;
        for (auto [v, t] : g.edges()) {
            Graph h = g;
            h.cut(v, t);
            if (!h.bridgeless()) {
                c3 = false;
                break;
            }
        }
        if (!c3)
            continue;
        ++total;
        Trial x(g);
        x.run(signals, direct, pseudo);
        b += x.negative;
        f += x.forests;
        w += x.weaksets;
        e += x.exceptions;
    }
    cerr << "n=" << g.n << " total=" << total << (pseudo ? " pseudoforests=" : " forests=") << f
         << " signal_cases=" << w << " signal_fail=" << e << " direct_fail=" << b << endl;
}
