#pragma once
// Three-port menus and independently checked witnesses for small caps.
#include "../exploration/solve.hpp"
#include <array>
#include <bitset>
#include <iostream>
using namespace std;

using Word = array<int, 6>;
vector<Word> alphabet(bool all) {
    Word w;
    vector<Word> a;
    auto rec = [&](auto &&self, int i, int k) -> void {
        if (i == 6) {
            unsigned y = 0;
            for (int j = 0; j < 3; j++)
                y |= 1u << w[j];
            if (all || (k <= 3 && popcount(y) == 2))
                a.push_back(w);
            return;
        }
        for (int z = 0; z < min(k + 1, 4); z++) {
            if (i >= 3 && w[i - 3] == z)
                continue;
            w[i] = z;
            self(self, i + 1, max(k, z + 1));
        }
    };
    rec(rec, 0, 0);
    if (a.size() != (all ? 74u : 24u))
        throw runtime_error("menus");
    return a;
}
using Set = bitset<74>;
vector<Word> menus;
int id[4096];
Set compatible[74], trivial, triangle;
int code(const Word &w) {
    int r = 0;
    for (int t : w)
        r = 4 * r + t;
    return r;
}
void setup() {
    menus = alphabet(true);
    fill_n(id, 4096, -1);
    for (int i = 0; i < 74; ++i) {
        auto w = menus[i];
        array<int, 4> p{0, 1, 2, 3};
        do {
            Word z;
            for (int j = 0; j < 6; j++)
                z[j] = p[w[j]];
            id[code(z)] = i;
        } while (next_permutation(p.begin(), p.end()));
    }
    for (int i = 0; i < 74; i++) {
        auto a = menus[i];
        array<int, 4> p{0, 1, 2, 3};
        do {
            bool perm = true;
            for (int j = 0; j < 3; j++)
                if (p[j] == a[j] || p[j] == a[j + 3] || p[3] == a[j])
                    perm = false;
            if (perm)
                triangle.set(i);
            for (int j = 0; j < 74; j++) {
                auto b = menus[j];
                bool ok = true;
                for (int u = 0; u < 3; u++) {
                    int x = p[b[u]], f = p[b[u + 3]];
                    if (x == a[u] || x == a[u + 3] || a[u] == f)
                        ok = false;
                }
                if (ok)
                    compatible[i].set(j);
            }
        } while (next_permutation(p.begin(), p.end()));
        for (int j = 0; j < 74; ++j)
            if (compatible[i][j] != compatible[j][i] && j < i)
                throw runtime_error("asymmetry");
    }
    for (auto w : alphabet(false))
        trivial.set(id[code(w)]);
    if (triangle.count() != 39 || trivial.count() != 24)
        throw runtime_error("base menus");
}
struct Pole {
    Graph h;
    int ends[3], n;
    explicit Pole(const Graph &g, int z) {
        n = g.n - 1;
        h.n = n + 3;
        fill_n(h.d, h.n, 0);
        for (auto [i, j] : g.edges())
            if (i != z && j != z)
                h.edge(i - (i > z), j - (j > z));
        for (int k = 0; k < 3; k++) {
            int v = g.a[z][k];
            ends[k] = v - (v > z);
            h.edge(ends[k], n + k);
        }
    }
    void mark(int a, int b) {
        h.cut(a, b);
        int t = h.n++;
        h.d[t] = 0;
        h.edge(a, t);
        h.edge(t, b);
    }
    int solve(const Word &w) {
        int answer = -1;
        Solver s(h);
        fill_n(s.start, h.n, 15);
        Bits init = 0;
        for (int j = 0; j < 3; j++) {
            s.start[n + j] = bit(w[j]);
            s.start[ends[j]] = 15 ^ bit(w[j]) ^ bit(w[j + 3]);
            init |= bit(n + j) | bit(ends[j]);
        }
        // Unused colours appearing in a menu are distinguished, so for
        // this check use only literal branching, with no colour symmetry.
        auto dfs = [&](auto &&self, Bits *v, Bits q) -> bool {
            if (!s.propagate(v, q))
                return false;
            int k = -1, score = 100;
            for (int i = 0; i < h.n; i++)
                if (!single(v[i])) {
                    int c = popcount(v[i]) * 5;
                    for (int j = 0; j < h.d[i]; j++)
                        c -= single(v[h.a[i][j]]);
                    if (c < score) {
                        score = c;
                        k = i;
                    }
                }
            if (k < 0) {
                for (int i = 0; i < h.n; i++) {
                    if (!single(v[i]) || v[i] > 8)
                        throw runtime_error("unassigned");
                    Bits z = 0;
                    for (int j = 0; j < h.d[i]; j++)
                        z |= v[h.a[i][j]];
                    if ((v[i] & z) || (h.d[i] == 3 && popcount(z) != 2))
                        throw runtime_error("bad star");
                }
                for (int j = 0; j < 3; j++)
                    if (v[n + j] != bit(w[j]) || ((bit(w[j]) | bit(w[3 + j])) & v[ends[j]]))
                        throw runtime_error("menu");
                Word box;
                for (int j = 0; j < 3; j++) {
                    int u = ends[j];
                    Bits seen = 0;
                    box[j] = first(v[u]);
                    for (int t = 0; t < 3; t++) {
                        int i = h.a[u][t];
                        if (i != n + j)
                            seen |= v[i];
                    }
                    Bits rest = single(seen) ? seen : (15 & ~(v[u] | seen));
                    if (!single(rest) || (rest & v[u]))
                        throw runtime_error("inner colour");
                    box[j + 3] = first(rest);
                }
                answer = id[code(box)];
                if (answer < 0)
                    throw runtime_error("box code");
                return true;
            }
            for (Bits o = v[k]; o; o &= o - 1) {
                Bits t[64];
                copy_n(v, h.n, t);
                t[k] = o & -o;
                if (self(self, t, bit(k)))
                    return true;
            }
            return false;
        };
        dfs(dfs, s.start, init);
        return answer;
    }
};

