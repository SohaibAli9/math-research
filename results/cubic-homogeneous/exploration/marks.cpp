#include "solve.hpp"
#include <iostream>

// Bare 3-edge-connected cubic cores with a new degree-two vertex on each
// marked edge. Only degree-three centres require two neighbour colours.
// Every accepted assignment is checked against the graph after subdivision,
// including all new edges and exactly the required old neighbourhoods.
void verify(const Graph &h, int base_n, const Bits *c) {
    for (int u = 0; u < h.n; ++u) {
        if (!has_single_bit(c[u]) || c[u] > 8 || h.d[u] != (u < base_n ? 3 : 2))
            throw runtime_error("invalid witness or degree");
        Bits neighbours = 0;
        for (int j = 0; j < h.d[u]; ++j)
            neighbours |= c[h.a[u][j]];
        if ((neighbours & c[u]) || (u < base_n && popcount(neighbours) != 2))
            throw runtime_error("invalid marked colouring");
    }
}
bool core(const Graph &g) {
    for (auto [u, v] : g.edges()) {
        auto h = g;
        h.cut(u, v);
        if (!h.bridgeless())
            return false;
    }
    return true;
}
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string line;
    Graph g;
    uint64_t total = 0, bad = 0, cores = 0;
    while (getline(cin, line)) {
        g.read6(line);
        if (!core(g))
            continue;
        ++cores;
        if (cores % 20 == 0)
            cerr << "progress " << cores << endl;
        auto es = g.edges();
        Graph h = g;
        if (g.n + (int)es.size() >= 64)
            throw runtime_error("order limit");
        auto rec = [&](auto &&f, unsigned i, Bits mask) -> void {
            if (i == es.size()) {
                ++total;
                Solver sol(h);
                if (sol.run(4)) {
                    verify(h, g.n, sol.answer);
                } else {
                    cout << line << " " << mask << " " << h.g6() << " "
                         << (sol.run(h.n) ? "gap" : "impossible") << endl;
                    ++bad;
                }
                return;
            }
            f(f, i + 1, mask);
            auto [u, v] = es[i];
            int x = h.n++;
            h.cut(u, v);
            h.edge(u, x);
            h.edge(v, x);
            f(f, i + 1, mask | bit(i));
            h.cut(u, x);
            h.cut(v, x);
            h.edge(u, v);
            --h.n;
        };
        rec(rec, 0, 0);
    }
    cerr << "n=" << g.n << " cores=" << cores << " marked_graphs=" << total << " bad=" << bad
         << endl;
}
