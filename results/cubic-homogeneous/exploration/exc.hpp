#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cassert>
#include <string>
#include <vector>
#include <cstdio>
#include <utility>
#include <stdexcept>
using namespace std;

using Bits = uint64_t;
inline constexpr Bits bit(int x) { return Bits(1) << x; }
inline bool single(Bits x) { return !(x & (x - 1)); }
inline int first(Bits x) { return countr_zero(x); }

struct Graph {
    int n;
    int a[64][3], d[64];
    explicit Graph(int size = 0) : n(size), d{} {}
    void edge(int x, int y) {
        if (x < 0 || y < 0 || x >= n || y >= n || x == y || d[x] == 3 || d[y] == 3)
            throw runtime_error("bad edge");
        a[x][d[x]++] = y;
        a[y][d[y]++] = x;
    }
    void cut(int x, int y) {
        int i = 0, j = 0;
        while (i < d[x] && a[x][i] != y)
            ++i;
        while (j < d[y] && a[y][j] != x)
            ++j;
        if (i == d[x] || j == d[y])
            throw runtime_error("bad cut");
        a[x][i] = a[x][--d[x]];
        a[y][j] = a[y][--d[y]];
    }
    bool adjacent(int x, int y) const { return find(a[x], a[x] + d[x], y) != a[x] + d[x]; }
    void read6(const string &s) {
        n = (int)s[0] - 63;
        if (n < 1 || n > 62 || (int)s.size() != 1 + (n * (n - 1) + 11) / 12)
            throw runtime_error("bad g6");
        fill_n(d, n, 0);
        int p = 1, j = 0, t = 0;
        for (int y = 1; y < n; ++y)
            for (int x = 0; x < y; ++x) {
                if (!j) {
                    t = s[p++] - 63;
                    j = 6;
                }
                if ((t >> --j) & 1)
                    edge(x, y);
            }
    }
    string g6() const {
        string r(1 + (n * (n - 1) + 11) / 12, 63);
        r[0] += n;
        for (int y = 1; y < n; ++y)
            for (int j = 0; j < d[y]; ++j) {
                int x = a[y][j];
                if (x < y) {
                    int p = y * (y - 1) / 2 + x;
                    r[1 + p / 6] += 1 << (5 - p % 6);
                }
            }
        return r;
    }
    vector<pair<int, int>> edges() const {
        vector<pair<int, int>> r;
        for (int v = 0; v < n; ++v)
            for (int j = 0; j < d[v]; ++j)
                if (a[v][j] > v)
                    r.emplace_back(v, a[v][j]);
        return r;
    }
    bool bridgeless() const {
        int time = 0, idx[64] = {}, low[64] = {};
        auto search = [&](auto &&rec, int v, int parent) -> bool {
            low[v] = idx[v] = ++time;
            for (int j = 0; j < d[v]; ++j) {
                int w = a[v][j];
                if (w == parent)
                    continue;
                if (idx[w])
                    low[v] = min(low[v], idx[w]);
                else {
                    if (!rec(rec, w, v) || low[w] > idx[v])
                        return false;
                    low[v] = min(low[v], low[w]);
                }
            }
            return true;
        };
        return search(search, 0, -1) && time == n;
    }
};

// Variables have colour masks. Every edge is an inequality. At every centre
// of degree three the three neighbours must have exactly two distinct values.
// Lower degree vertices may serve as fixed external terminals of a fragment.
struct Solver {
    const Graph &g;
    Bits start[64], answer[64];
    unsigned long long nodes = 0;
    explicit Solver(const Graph &gr) : g(gr) {}
    static Bits support(Bits a, Bits b) {
        if (!(a & b))
            return a | b;
        if (single(a | b))
            return ~a;
        return ~Bits(0);
    }
    bool propagate(Bits *s, Bits queue) const {
        auto restrict = [&](int v, Bits mask) {
            Bits t = s[v] & mask;
            if (t != s[v]) {
                if (!t)
                    return false;
                s[v] = t;
                queue |= bit(v);
            }
            return true;
        };
        while (queue) {
            int v = first(queue);
            queue &= queue - 1;
            for (int j = 0; j < g.d[v]; ++j) {
                int w = g.a[v][j];
                if (single(s[v]) && !restrict(w, ~s[v]))
                    return false;
                if (g.d[w] != 3)
                    continue;
                auto row = g.a[w];
                int x = row[0] == v ? row[2] : row[0];
                int y = row[1] == v ? row[2] : row[1];
                if (!restrict(x, support(s[v], s[y])) || !restrict(y, support(s[v], s[x])))
                    return false;
            }
        }
        return true;
    }
    bool dfs(Bits *s, Bits queue) {
        ++nodes;
        if (!propagate(s, queue))
            return false;
        int v = -1, score = 100000;
        Bits used = 8;
        for (int i = 0; i < g.n; ++i) {
            if (single(s[i])) {
                used |= s[i];
                continue;
            }
            int val = popcount(s[i]) * 10;
            for (int j = 0; j < g.d[i]; ++j)
                val -= single(s[g.a[i][j]]);
            if (val < score) {
                score = val;
                v = i;
            }
        }
        if (v < 0) {
            copy_n(s, g.n, answer);
            return true;
        }
        Bits free = s[v] & ~used;
        Bits choices = (s[v] & used) | (free & -free);
        while (choices) {
            Bits t[64];
            copy_n(s, g.n, t);
            t[v] = choices & -choices;
            choices &= choices - 1;
            if (dfs(t, bit(v)))
                return true;
        }
        return false;
    }
    bool run(int k, const vector<pair<int, int>> &fixed = {}) {
        nodes = 0;
        if (k < 1 || k > 63 || g.n > 63)
            throw runtime_error("limit");
        fill_n(start, g.n, bit(k) - 1);
        Bits q = 0;
        for (auto [v, c] : fixed) {
            if (c < 0 || c >= k || !(start[v] & bit(c)))
                return false;
            start[v] = bit(c);
            q |= bit(v);
        }
        if (fixed.empty() && g.n > 0) {
            start[0] = 1;
            q = 1;
            if (g.d[0]) {
                if (k < 2)
                    return false;
                start[g.a[0][0]] = 2;
                q |= bit(g.a[0][0]);
            }
        }
        if (k == 1)
            q = bit(g.n) - 1;
        return dfs(start, q);
    }
    string witness() const {
        string s;
        for (int i = 0; i < g.n; ++i)
            s += char('0' + first(answer[i]));
        return s;
    }
};
