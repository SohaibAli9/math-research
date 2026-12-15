// Cubic graphs with two five-cycle ends and successive pairs of new vertices.
// The input-free check is explained in WIDTH.md. Build with GCC in C++20 mode.
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <map>
#include <deque>
#include <iostream>
#include <vector>
#include <cassert>
using namespace std;
constexpr int N = 10376, L = 248832;
using Word = array<int, 5>;
using Mask = bitset<N>;
using Id = uint16_t;
int own[12], out[12], lab[4][4];
int id[L];
Word names[N];
Id rel[120][N], invrel[120][N];
int prevs[25][N][13];
constexpr int cap = 3; // 5 + 2*3 + 5 = 16, just above the small cases
int budget;
vector<pair<Mask, int>> closing;
bool good(int a, int x, int y, int z) {
    if (a == x || a == y || a == z)
        return false;
    return popcount((1u << x) | (1u << y) | (1u << z)) == 2;
}
int code(Word w) {
    int j = 0;
    for (int a : w)
        j = 12 * j + a;
    return j;
}
// Reduce the 12^5 proper pairs to colour-permutation orbits. Relabelling
// the five ends commutes with global colour permutations.
void initialize() {
    int z = 0;
    for (int x = 0; x < 4; ++x)
        for (int y = 0; y < 4; ++y)
            if (x != y) {
                own[z] = x;
                out[z] = y;
                lab[x][y] = z++;
            }
    int num = 0;
    for (int j = 0; j < L; ++j) {
        Word w;
        int k = j;
        for (int i = 4; i >= 0; --i) {
            w[i] = k % 12;
            k /= 12;
        }
        int s = 0, p[4] = {-1, -1, -1, -1};
        for (int &a : w) {
            int u = own[a], v = out[a];
            if (p[u] < 0)
                p[u] = s++;
            if (p[v] < 0)
                p[v] = s++;
            a = lab[p[u]][p[v]];
        }
        int x = code(w);
        assert(x <= j);
        if (x == j) {
            id[j] = num;
            names[num++] = w;
        } else
            id[j] = id[x];
    }
    assert(num == N);
    Word order{0, 1, 2, 3, 4};
    int it = 0;
    do {
        for (int j = 0; j < N; ++j) {
            Word w;
            for (int i = 0; i < 5; ++i)
                w[i] = names[j][order[i]];
            int x = id[code(w)];
            rel[it][j] = x;
            invrel[it][x] = j;
        }
        ++it;
    } while (next_permutation(order.begin(), order.end()));
    // For each output tuple list all possible input tuples. Operations
    // 0..9 join a new plain pair, 10..19 a pair with a subdivided rung.
    // 20..24 subdivide a single free edge at the indicated end.
    for (int j = 0; j < N; ++j) {
        auto t = names[j];
        int p = 0;
        for (int x = 0; x < 5; ++x)
            for (int y = x + 1; y < 5; ++y, ++p) {
                int a = own[t[x]], b = own[t[y]], a1 = out[t[x]], b1 = out[t[y]];
                for (int k = 0; k <= min(1, budget); ++k) {
                    int *u = prevs[p + 10 * k][j];
                    int cnt = 0;
                    for (int r = 0; r < (k ? 4 : 1); ++r)
                        for (int i = 0; i < 4; ++i)
                            if (good(a, a1, k ? r : b, i))
                                for (int h = 0; h < 4; ++h)
                                    if (good(b, b1, k ? r : a, h)) {
                                        Word old = t;
                                        old[x] = lab[i][a];
                                        old[y] = lab[h][b];
                                        u[cnt++] = id[code(old)];
                                    }
                    assert(cnt <= 12);
                    u[cnt] = -1;
                }
            }
        if (budget)
            for (int x = 0; x < 5; ++x) {
                int *u = prevs[20 + x][j];
                int cnt = 0;
                for (int a = 0; a < 4; ++a)
                    if (a != own[t[x]]) {
                        Word old = t;
                        old[x] = lab[a][own[t[x]]];
                        u[cnt++] = id[code(old)];
                    }
                u[cnt] = -1;
            }
    }
}
// A five-cycle with its five outward colour pairs prescribed.
bool feasible(Word w, int marks) {
    int c[5], e[5];
    for (int j = 0; j < 5; ++j) {
        c[j] = own[w[j]];
        e[j] = out[w[j]];
    }
    int forward[5], back[5];
    auto rec = [&](auto &&f, int i) -> bool {
        if (i == 5)
            return good(c[0], back[0], forward[0], e[0]);
        int j = (i + 1) % 5;
        auto next = [&]() { return (!i || good(c[i], back[i], forward[i], e[i])) && f(f, i + 1); };
        if (!(marks >> i & 1)) {
            if (c[i] == c[j])
                return false;
            forward[i] = c[j];
            back[j] = c[i];
            return next();
        }
        for (int z = 0; z < 4; ++z)
            if (c[i] != z && c[j] != z) {
                forward[i] = back[j] = z;
                if (next())
                    return true;
            }
        return false;
    };
    return rec(rec, 0);
}
using Key = array<int, 4>; // adjacency masks, recent partners, capped length, marker
int oldnew[120][5];
int pairindex[5][5], pedge[120][10], padj[120][1024], sup[10];
int pairx[10], pairy[10];
constexpr int memory = 2;
int limit = 450000;
long long work = 0;
struct Box {
    Key key;
    Mask f;
    bool inqueue = false;
};
map<Key, int> ids;
deque<int> pending;
deque<Box> boxes;
void setupPerm() {
    int k = 0;
    for (int i = 0; i < 5; ++i)
        for (int j = i + 1; j < 5; ++j) {
            pairindex[i][j] = pairindex[j][i] = k;
            pairx[k] = i;
            pairy[k++] = j;
        }
    for (int i = 0; i < 10; ++i)
        for (int j = 0; j < 10; ++j)
            if (pairx[i] != pairx[j] && pairx[i] != pairy[j] && pairy[i] != pairx[j] &&
                pairy[i] != pairy[j])
                sup[i] |= 1 << j;
    Word w{0, 1, 2, 3, 4};
    k = 0;
    do {
        for (int i = 0; i < 5; ++i)
            oldnew[k][w[i]] = i;
        for (int i = 0; i < 10; ++i)
            pedge[k][pairindex[w[pairx[i]]][w[pairy[i]]]] = i;
        for (int z = 0; z < 1024; ++z)
            for (int j = 0; j < 10; ++j)
                if (z >> j & 1)
                    padj[k][z] |= 1 << pedge[k][j];
        ++k;
    } while (next_permutation(w.begin(), w.end()));
}
int psuffix(int h, int k) {
    int u = 0;
    for (int i = 0; i < 5; ++i)
        for (int j = 0; j < memory; ++j) {
            int w = (h >> (3 * (memory * i + j))) & 7;
            if (w)
                u |= (1 + oldnew[k][w - 1]) << (3 * (memory * oldnew[k][i] + j));
        }
    return u;
}
int advance_lane(int h, int i, int j) {
    int b = 3 * memory * i, s = (1 << (3 * memory)) - 1;
    return (h & ~(s << b)) | ((((((h >> b) & s) << 3) & s) | (1 + j)) << b);
}
// The precise marker descriptor only affects the sharpness of the
// intersections. Zero means no mark. A forgotten mark stays nonzero.
// 1 = forgotten, 2..11 = initial cycle, 12..16 = on an open wire,
// 17..26 = on one of the two previous wire segments at an end,
// higher codes record the two surviving positions of a marked rung.
int locperm(int m, int k) {
    if (m < 2)
        return m;
    if (m < 12)
        return 2 + pedge[k][m - 2];
    if (m < 17)
        return 12 + oldnew[k][m - 12];
    if (m < 27)
        return m - (m - 17) % 5 + oldnew[k][(m - 17) % 5];
    int bits = m - 27;
    return 27 + ([&]() {
               int u = 0;
               for (int i = 0; i < 10; ++i)
                   if (bits >> i & 1)
                       u |= 1 << (i - i % 5 + oldnew[k][i % 5]);
               return u;
           })();
}
int advance_location(int m, int p, int x, int y, bool initial) {
    if (p >= 20)
        return 12 + p - 20;
    int xy = (1 << x) | (1 << y);
    if (p >= 10)
        return 27 + xy;
    if (m < 2)
        return m;
    if (m < 12)
        return initial ? m : 1;
    if (m < 17)
        return (xy >> (m - 12) & 1) ? m + 5 : m;
    if (m < 27)
        return (xy >> ((m - 17) % 5) & 1) ? (m >= 22 ? 1 : m + 5) : m;
    int z = m - 27;
    int updated = (z & ~(xy | (xy << 5))) | ((z & xy) << 5);
    return updated ? 27 + updated : 1;
}
// Store a sufficient subset of every actual profile with this key.
// Intersect over all incoming candidates and all minimizing permutations.
// Recheck the closing condition and revisit all transitions on a decrease.
void push(Key a, Mask f) {
    Key best = {1 << 25, 0, 0, 0};
    vector<int> modes;
    for (int k = 0; k < 120; ++k) {
        Key t = {padj[k][a[0] & 1023] | (padj[k][a[0] >> 10] << 10), psuffix(a[1], k), a[2],
                 locperm(a[3], k)};
        if (t < best) {
            best = t;
            modes.clear();
        }
        if (t == best)
            modes.push_back(k);
    }
    auto [it, ins] = ids.emplace(best, (int)ids.size());
    if (ins) {
        if ((int)ids.size() > limit) {
            cerr << "memory limit" << endl;
            exit(4);
        }
        boxes.push_back({best, Mask().set()});
    }
    auto &q = boxes[it->second];
    bool changed = false;
    for (int k : modes) {
        for (auto j = q.f._Find_first(); j < N; j = q.f._Find_next(j)) {
            if (!f[invrel[k][j]]) {
                q.f.reset(j);
                changed = true;
            }
        }
    }
    if (!changed && !ins)
        return;
    if (best[2] >= cap)
        for (auto &[g, b] : closing) {
            if (b + (best[3] > 0) <= budget && (q.f & g).none()) {
                cerr << "failed count=" << ids.size() << " work=" << work << " rank=" << q.f.count()
                     << " key ";
                for (int x : best)
                    cerr << x << " ";
                cerr << endl;
                exit(3);
            }
        }
    if (!q.inqueue) {
        q.inqueue = true;
        pending.push_back(it->second);
    }
}
int main(int argc, char **argv) {
    budget = argc == 1 ? 0 : 1;
    if (argc > 2 || (argc == 2 && string(argv[1]) != "--marked"))
        return 1;
    initialize();
    setupPerm();
    int cycle = 0;
    for (int i = 0; i < 5; ++i)
        cycle |= 1 << pairindex[i][(i + 1) % 5];
    vector<pair<Mask, int>> starts;
    for (int marks = 0; marks < 32; ++marks) {
        int cost = popcount((unsigned)marks);
        if (cost > budget)
            continue;
        assert(budget <= 1);
        Mask f, g;
        for (int j = 0; j < N; ++j)
            if (feasible(names[j], marks)) {
                f.set(j);
                Word w = names[j];
                for (auto &z : w)
                    z = lab[out[z]][own[z]];
                g.set(id[code(w)]);
            }
        for (int p = 0; p < 120; ++p) {
            Mask h;
            for (int j = 0; j < N; ++j)
                if (g[j])
                    h.set(rel[p][j]);
            if (none_of(closing.begin(), closing.end(),
                        [&](const auto &a) { return a.first == h; }))
                closing.emplace_back(h, cost);
        }
        if (cost) {
            int i = countr_zero((unsigned)marks);
            cost = 2 + pairindex[i][(i + 1) % 5];
        }
        starts.emplace_back(f, cost);
    }
    assert(starts[0].first.count() == 320);
    for (auto &[f, c] : starts)
        push({cycle | (cycle << 10), 0, 0, c}, f);
    while (!pending.empty()) {
        int i = pending.front();
        pending.pop_front();
        boxes[i].inqueue = false;
        auto [key, f, q] = boxes[i];
        auto [edges, h, size, marks] = key;
        if (++work % 5000 == 0)
            cerr << "work=" << work << " boxes=" << boxes.size() << " queue=" << pending.size()
                 << endl;
        for (int p = 0; p < (marks < budget ? 25 : 10); ++p) {
            int z = p % 10;
            if (p < 20 && (edges >> z & 1))
                continue;
            Mask g;
            for (int j = 0; j < N; ++j)
                for (int *a = prevs[p][j]; *a != -1; ++a)
                    if (f[*a]) {
                        g.set(j);
                        break;
                    }
            int x = pairx[z], y = pairy[z];
            int next = advance_lane(advance_lane(h, x, y), y, x);
            int old = 0;
            for (int u = 0; u < 5; ++u)
                if (!((next >> (3 * (memory * u + memory - 1))) & 7))
                    old = edges & ~1023;
            push({p < 20 ? ((edges & sup[z]) | (1 << z) | old) : edges, p < 20 ? next : h,
                  min(cap, size + (p < 20)), advance_location(marks, p, x, y, old)},
                 g);
        }
    }
    int mini = N;
    for (auto &t : boxes)
        if (t.key[2] >= cap)
            mini = min(mini, (int)t.f.count());
    cout << "PASS depth=" << memory << " cap=" << cap << " budget=" << budget
         << " keys=" << boxes.size() << " work=" << work << " min=" << mini << endl;
    return 0;
}
