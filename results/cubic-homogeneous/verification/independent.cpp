// Check every independent set on bridgeless connected cubic catalogues.
// A three-colouring satisfactory at one set works for all its subsets.
#include "../exploration/solve.hpp"
#include <iostream>
using namespace std;
struct Trial {
    const Graph &g;
    int n;
    uint32_t all;
    int c[32];
    uint32_t adj[32];
    vector<uint32_t> pending;
    Trial(const Graph &graph) : g(graph), n(graph.n), all((1u << n) - 1) {
        for (int v = 0; v < n; v++) {
            c[v] = -1;
            adj[v] = 0;
            for (int w : g.a[v])
                adj[v] |= 1u << w;
        }
    }
    void independent(uint32_t s, uint32_t free) {
        if (!free) {
            pending.push_back(s);
            return;
        }
        uint32_t b = free & -free;
        free ^= b;
        independent(s, free);
        independent(s | b, free & ~adj[countr_zero(b)]);
    }
    uint32_t defects() const {
        uint32_t bad = 0;
        for (int v = 0; v < n; v++) {
            unsigned seen = 0;
            if (c[v] < 0 || c[v] > 2)
                throw runtime_error("unassigned");
            for (int w : g.a[v]) {
                if (c[v] == c[w])
                    throw runtime_error("improper");
                seen |= 1u << c[w];
            }
            if (popcount(seen) == 1)
                bad |= 1u << v;
        }
        return bad;
    }
    void visit(uint32_t left) {
        if (!left) {
            auto bad = defects();
            erase_if(pending, [&](auto s) { return !(s & bad); });
            return;
        }
        int v = -1;
        unsigned opts = 15;
        for (uint32_t m = left; m; m &= m - 1) {
            int u = countr_zero(m);
            unsigned d = 7;
            for (int w : g.a[u])
                if (c[w] >= 0)
                    d &= ~(1u << c[w]);
            if (!d)
                return;
            if (popcount(d) < popcount(opts)) {
                v = u;
                opts = d;
            }
        }
        for (; opts && !pending.empty(); opts &= opts - 1) {
            c[v] = countr_zero(opts);
            visit(left ^ (1u << v));
            c[v] = -1;
        }
    }
    bool universal() {
        Solver s(g);
        if (!s.run(3))
            return false;
        for (int v = 0; v < n; v++)
            c[v] = countr_zero(s.answer[v]);
        if (defects())
            throw runtime_error("invalid full solution");
        return true;
    }
    void run() {
        independent(0, all);
        c[0] = 0;
        c[g.a[0][0]] = 1;
        visit(all & ~1u & ~(1u << g.a[0][0]));
    }
};
int main() {
    uint64_t count = 0, all = 0, tested = 0, excluded = 0;
    Graph g;
    string line;
    while (getline(cin, line)) {
        g.read6(line);
        if (g.n > 20)
            throw runtime_error("small catalogue expected");
        if (!g.bridgeless())
            continue;
        ++count;
        Trial test(g);
        if (test.universal()) {
            ++all;
            continue;
        }
        ++tested;
        test.run();
        for (auto s : test.pending) {
            ++excluded;
            cout << line << " " << s << '\n';
            if (g.n != 4 && (g.n != 8 || s != 208))
                throw runtime_error("unexpected impossibility");
        }
    }
    cerr << "n=" << g.n << " bridgeless=" << count << " full=" << all
         << " tested_by_subsets=" << tested << " negative_pairs=" << excluded << endl;
}
