#include "menus.hpp"

int main(int argc, char **argv) {
    bool marks = false, bip = false;
    for (int i = 1; i < argc; i++) {
        string t = argv[i];
        if (t == "--mark")
            marks = true;
        else if (t == "--bipartite")
            bip = true;
        else
            throw runtime_error("unexpected option");
    }
    setup();
    Graph g;
    string line;
    uint64_t total = 0, poles = 0, tries = 0, full = 0, ordinary = 0, tri = 0, neg = 0;
    while (getline(cin, line)) {
        g.read6(line);
        if (g.n < 4 || g.n > 58)
            throw runtime_error("size");
        for (int i = 0; i < g.n; i++)
            if (g.d[i] != 3)
                throw runtime_error("degree");
        if (bip)
            for (auto [v, t] : g.edges())
                if (v >= g.n / 2 || t < g.n / 2)
                    throw runtime_error("expected ordered bipartition");
        if (!g.bridgeless())
            continue;
        if (!bip) {
            bool c3 = true;
            for (auto [v, t] : g.edges()) {
                Graph p = g;
                p.cut(v, t);
                if (!p.bridgeless()) {
                    c3 = false;
                    break;
                }
            }
            if (!c3)
                continue;
        }
        ++total;
        for (int i = 0; i < g.n; i++) {
            Pole a(g, i);
            auto attempt = [&](Pole &holder, int x, int y) {
                ++poles;
                Set pending, pass;
                if (bip)
                    pending = trivial;
                else
                    pending.set();
                while (pending.any()) {
                    int j = pending._Find_first();
                    ++tries;
                    int response = holder.solve(menus[j]);
                    if (response < 0) {
                        pending.reset(j);
                        continue;
                    }
                    if (!compatible[response][j])
                        throw runtime_error("missed request");
                    pass |= compatible[response];
                    pending &= ~compatible[response];
                }
                bool v = (trivial & ~pass).none(), t = (triangle & ~pass).none();
                full += pass.all();
                ordinary += v;
                tri += t;
                bool success =
                    bip ? v : (g.n >= 14 ? pass.all() : (marks ? v : (g.n == 6 || v || t)));
                if (!success) {
                    ++neg;
                    if (neg <= 10)
                        cout << line << " " << i << " " << x << " " << y << " " << (pass.count())
                             << " " << v << " " << t << endl;
                }
            };
            if (marks)
                for (auto [x, y] : a.h.edges()) {
                    if (y >= a.n)
                        continue;
                    Pole b = a;
                    b.mark(x, y);
                    attempt(b, x, y);
                }
            else
                attempt(a, -1, -1);
        }
    }
    cout << "n=" << g.n << " graphs=" << total << " poles=" << poles << " tries=" << tries;
    if (!bip)
        cout << " full=" << full << " ordinary=" << ordinary << " triangle=" << tri;
    cout << " failed=" << neg << endl;
    if (neg)
        return 1;
}
