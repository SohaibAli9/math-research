#include "solve.hpp"
#include <iostream>
#include <zlib.h>
int main(int argc, char **argv) {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    string line;
    long long total = 0, three = 0, four = 0, bad = 0, br = 0, five = 0, nodes = 0;
    Graph g;
    int minK = argc > 1 ? atoi(argv[1]) : 3;
    gzFile input = gzdopen(0, "rb");
    if (!input)
        return 2;
    gzbuffer(input, 1 << 20);
    char buf[1024];
    while (gzgets(input, buf, sizeof buf)) {
        line = buf;
        if (!line.empty() && line.back() == '\n')
            line.pop_back();
        if (total && total % 10000000 == 0)
            cerr << "progress " << total << endl;
        g.read6(line);
        Solver sol(g);
        ++total;
        if (minK <= 3 && sol.run(3)) {
            ++three;
            nodes += sol.nodes;
            continue;
        }
        if (sol.run(4)) {
            ++four;
            nodes += sol.nodes;
            continue;
        }
        if (sol.run(g.n)) {
            ++five;
            for (int k = 5; k <= g.n; ++k)
                if (sol.run(k)) {
                    cout << "needs " << k << " " << line << " " << sol.witness() << endl;
                    break;
                }
        } else {
            ++bad;
            if (g.bridgeless()) {
                ++br;
                cout << "obstruction " << line << endl;
            } else if (argc > 2)
                cout << "bridge " << line << endl;
        }
    }
    if (!gzeof(input) || gzclose(input) != Z_OK)
        return 3;
    cerr << "n=" << g.n << " total=" << total << " three=" << three << " four=" << four
         << " colourable_above_four=" << five << " impossible=" << bad
         << " bridgeless_impossible=" << br << " successful_nodes=" << nodes << endl;
}
