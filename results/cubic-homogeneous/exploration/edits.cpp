#include "solve.hpp"
#include <iostream>

// Direct cross-check of the operations on connected cubic bipartite input.
// Input is graph6 with the two parts occurring as consecutive vertex ranges.
int main(int argc, char **argv) {
    if (argc > 2 || (argc == 2 && string(argv[1]) != "--adjacent"))
        throw runtime_error("expected --adjacent or no argument");
    bool adjacent = argc == 2;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string line;
    Graph g;
    uint64_t vertices = 0, edges = 0, graphs = 0, bad = 0;
    while (getline(cin, line)) {
        g.read6(line);
        if (g.n > 58 || g.n % 2 || !g.bridgeless())
            throw runtime_error("order or connectivity");
        for (int i = 0; i < g.n; i++)
            if (g.d[i] != 3)
                throw runtime_error("not cubic");
        ++graphs;
        const int n = g.n;
        auto test = [&](const Graph &h, const char kind, int i, int j) {
            Solver sol(h);
            if (!sol.run(4)) {
                ++bad;
                cout << line << ' ' << kind << ' ' << i << ' ' << j << ' ' << h.g6() << endl;
                return;
            }
            const Bits *c = sol.answer;
            for (int u = 0; u < h.n; ++u) {
                if (!has_single_bit(c[u]) || c[u] > 8 || h.d[u] != (kind == 'e' && u == n ? 2 : 3))
                    throw runtime_error("invalid domain or degree");
                Bits used = 0;
                for (int k = 0; k < h.d[u]; k++)
                    used |= c[h.a[u][k]];
                if ((c[u] & used) || (h.d[u] == 3 && popcount(used) != 2))
                    throw runtime_error("invalid assignment");
            }
        };
        auto expand = [](Graph &h, int v) {
            const int start = h.n;
            h.n += 2;
            int a = h.a[v][0], b = h.a[v][1];
            h.cut(v, a);
            h.cut(v, b);
            h.edge(v, start);
            h.edge(v, start + 1);
            h.edge(start, start + 1);
            h.edge(a, start);
            h.edge(b, start + 1);
        };
        for (auto [i, j] : g.edges()) {
            if (i >= n / 2 || j < n / 2)
                throw runtime_error("bipartition");
            Graph h = g;
            if (adjacent) {
                expand(h, i);
                expand(h, j);
                test(h, 'a', i, j);
                ++edges;
                continue;
            }
            ++h.n;
            h.cut(i, j);
            h.edge(i, n);
            h.edge(n, j);
            test(h, 'e', i, j);
            ++edges;
        }
        for (int v = 0; !adjacent && v < n; v++) {
            Graph h = g;
            expand(h, v);
            test(h, 'v', v, -1);
            ++vertices;
        }
        if (graphs % 50000 == 0)
            cerr << "progress " << graphs << endl;
    }
    cerr << "n=" << g.n << " graphs=" << graphs << " edges=" << edges << " vertices=" << vertices
         << " negative=" << bad << endl;
}
