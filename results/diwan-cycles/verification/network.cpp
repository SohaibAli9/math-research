// Weighted network proof checker for Diwan's k=3 and k=4 cases.
// Uses explicit model graphs, simple path DFS, and disjoint path pairs.
// No solver library. See PROOF.md for the implication from finite closure.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using namespace std;
using U = uint32_t;
using L = uint64_t;
constexpr int N = 62;
constexpr int B = 15;
int k, full;
L nodes = 0, stars = 0, hitsets = 0, resets = 0;
unordered_set<string> memo;
L reused = 0;
int max_width = 0, max_depth = 0;

int mod(int x) {
    return (x + 8 * k) % k;
}
int rot(int m, int t) {
    int s = mod(t);
    return (m >> (k - s) | m << s) & full;
}
int bit(U &b) {
    int x = countr_zero(b);
    b &= b - 1;
    return x;
}
int bit(L &b) {
    int x = countr_zero(b);
    b &= b - 1;
    return x;
}

// A graph models simple paths, not walks. Only actual edges of the model appear.
int a[N]{}, edgecost[N][N]{};
L adj[N]{};
void add(int x, int y, int w) {
    edgecost[x][y] = edgecost[y][x] = mod(w);
    adj[x] |= 1ULL << y;
    adj[y] |= 1ULL << x;
}
void del(int x, int y) {
    adj[x] &= ~(1ULL << y);
    adj[y] &= ~(1ULL << x);
}
int paths(int x, int y, L avoid, int cost, int ans = 0) {
    if (adj[x] >> y & 1)
        ans |= 1 << mod(cost + a[y] + edgecost[x][y]);
    avoid |= 1ULL << x;
    L avail = adj[x] & ~avoid;
    while (avail && ans != full) {
        int z = bit(avail);
        ans = paths(z, y, avoid, mod(cost + a[z] + edgecost[x][z]), ans);
    }
    return ans;
}
int two(int x, int y, int z, int t, L seen, int cost, int ans = 0) {
    if (x == y)
        return ans | rot(paths(z, t, seen | (1ULL << t), a[z]), cost);
    L avail = adj[x] & ~(seen | (1ULL << z) | (1ULL << t));
    while (avail && ans != full) {
        int j = bit(avail);
        ans = two(j, y, z, t, seen | (1ULL << j), mod(cost + a[j] + edgecost[x][j]), ans);
    }
    return ans;
}
int times_mask(int m, int sign) {
    if (sign == 1)
        return m;
    return (m & 5) | ((m & 2) << 2) | ((m & 8) >> 2);
}

struct Frame {
    int dep = 0, n = 0, m = 0;
    int x[B]{}, d[B]{}, p[B][B]{};
    int u[B]{}, f[B]{}, b[B]{}, g, h;
    int8_t avoid[B * B * B];
    int extra[B][B]{};
    U hit, keep;
    bool record() {
        for (int i = 1; i < m; ++i)
            for (int j = 0; j < i; ++j) {
                p[i][j] = p[j][i] = paths(x[i], x[j], 1ULL << x[j], a[x[i]]);
                if (p[i][j] == full)
                    return false;
                if (!p[i][j])
                    throw logic_error("disconnected");
            }
        return true;
    }
    string key4() {
        // Full matching information on four terminals: paths avoiding selected
        // other terminals and the three possible two-path linkages.
        int masks[4][4][16]{};
        int joint[4][4]{};
        for (int i = 1; i < 4; ++i)
            for (int j = 0; j < i; ++j) {
                for (int z = 0; z < 16; ++z)
                    if (!(z & ((1 << i) | (1 << j)))) {
                        L seen = 1ULL << x[j];
                        for (int l = 0; l < 4; ++l)
                            if (z >> l & 1)
                                seen |= 1ULL << x[l];
                        masks[i][j][z] = masks[j][i][z] =
                            z == 0 ? p[i][j] : paths(x[i], x[j], seen, a[x[i]]);
                    }
            }
        for (int i = 1; i < 4; ++i) {
            U rest = 14U ^ (1U << i);
            int j = bit(rest), l = bit(rest);
            joint[0][i] = joint[i][0] = joint[j][l] = joint[l][j] =
                two(x[0], x[i], x[j], x[l], 1ULL << x[0], a[x[0]]);
        }
        string best(31, 127);
        array<int, 4> order = {0, 1, 2, 3};
        do {
            if (d[order[0]] != 2 || d[order[1]] != 2)
                continue;
            for (int sign : {1, -1})
                for (int h = 0; h < 2; ++h)
                    for (int flip = 0; flip < 8; ++flip) {
                        string key;
                        int t[4];
                        for (int i = 0; i < 4; ++i) {
                            int c = mod(sign * a[x[order[i]]] + h);
                            t[i] = mod(-(c / 2) + 2 * ((flip >> i) & 1));
                            key += char(c % 2);
                        }
                        for (int i = 1; i < 4; ++i)
                            for (int j = 0; j < i; ++j) {
                                int id[2], pos = 0;
                                for (int l = 0; l < 4; ++l)
                                    if (l != i && l != j)
                                        id[pos++] = order[l];
                                for (int y = 0; y < 4; ++y) {
                                    int z = ((y & 1) << id[0]) | (((y >> 1) & 1) << id[1]);
                                    key += char(rot(times_mask(masks[order[i]][order[j]][z], sign),
                                                    h + t[i] + t[j]));
                                }
                            }
                        for (int i = 1; i < 4; ++i)
                            key += char(rot(times_mask(joint[order[0]][order[i]], sign),
                                            2 * h + t[0] + t[1] + t[2] + t[3]));
                        if (key.size() != 31)
                            throw logic_error("incomplete signature");
                        if (key < best)
                            best = key;
                    }
        } while (next_permutation(order.begin(), order.end()));
        if (best[0] > 1)
            throw logic_error("missing signature");
        return best;
    }
    bool compress() {
        if (m < 4 || k != 4 || count(d, d + m, 2) != 2)
            return false;
        if (count(d, d + m, 3) < 2)
            return false;
        int to = 0, threes = 0;
        for (int i = 0; i < m; ++i) {
            if (d[i] != 2 && !(d[i] == 3 && threes++ < 2))
                continue;
            x[to] = x[i];
            d[to] = d[i];
            ++to;
        }
        if (to != 4)
            throw logic_error("projection");
        m = to;
        if (!record())
            throw logic_error("projected pair");
        if (!memo.insert(key4()).second) {
            ++reused;
            return true;
        }
        return false;
    }

    void apply() {
        if (h > k)
            throw logic_error("realizable star extinguished every terminal");
        Frame q;
        q.dep = dep + 1;
        q.n = n + 1;
        a[n] = g;
        int ext[B]{};
        for (int i = 0; i < m; ++i) {
            ext[i] = x[i];
            if (hit >> i & 1) {
                if ((keep >> i & 1) && b[i] != a[x[i]]) {
                    ext[i] = q.n++;
                    a[ext[i]] = b[i];
                    add(x[i], ext[i], -b[i]);
                }
                add(n, ext[i], f[i] - g);
            }
            if (keep >> i & 1) {
                q.x[q.m] = ext[i];
                q.d[q.m++] = d[i] + (int)(hit >> i & 1);
            }
        }
        q.x[q.m] = n;
        q.d[q.m++] = h;
        if (q.record())
            q.search();
        for (int i = 0; i < m; ++i) {
            if (hit >> i & 1) {
                del(n, ext[i]);
                if (ext[i] != x[i])
                    del(x[i], ext[i]);
            }
        }
    }
    void choose(U rem) {
        if (!rem) {
            apply();
            return;
        }
        int i = bit(rem);
        for (int w = 0; w < k; ++w) {
            if ((u[i] | (1 << mod(f[i] + w))) == full)
                continue;
            bool grow = false;
#ifndef BASIC
            // Directly through the new vertex from i, then through an old
            // terminal z to j. When i has a nontrivial bead, a path can use
            // i's old location. Without a bead it must avoid that location.
            for (U s = keep & ~(1U << i); s;) {
                int j = bit(s);
                int mask = 0;
                for (U t = hit & ~((1U << i) | (1U << j)); t;) {
                    int z = bit(t);
                    int v = p[z][j];
                    if (w == a[x[i]]) {
                        auto &cache = avoid[(i * m + j) * m + z];
                        if (cache < 0)
                            cache = paths(x[z], x[j], (1ULL << x[j]) | (1ULL << x[i]), a[x[z]]);
                        v = cache;
                    }
                    mask |= rot(v, f[z]);
                }
                extra[i][j] = rot(mask, f[i] + w - g);
                int all = extra[i][j] | p[i][j];
                if (j < i && (hit >> j & 1)) {
                    all |= extra[j][i] | (1 << mod(f[i] + f[j] - g + w + b[j]));
                }
                if (all == full) {
                    grow = true;
                    break;
                }
            }
#else
            for (U s = hit & keep & ((1U << i) - 1); s;) {
                int j = bit(s);
                int y = mod(f[i] + f[j] - g + w + b[j]);
                if ((p[i][j] | (1 << y)) == full) {
                    grow = true;
                    break;
                }
            }
#endif
            if (!grow) {
                b[i] = w;
                choose(rem);
            }
        }
    }
    void fix(U rem) {
        if (!rem) {
            ++stars;
            for (U s = keep; s;) {
                int i = bit(s);
                u[i] = 0;
                for (U t = hit & ~(1U << i); t;) {
                    int j = bit(t);
                    u[i] |= rot(p[i][j], f[j]);
                }
                if (u[i] == full)
                    return;
            }
            choose(keep & hit);
            return;
        }
        int i = bit(rem);
        for (int z = 0; z < k; ++z) {
            bool ok = true;
            for (U t = hit & ((1U << i) - 1); t;) {
                int j = bit(t);
                if (p[i][j] >> mod(g - z - f[j]) & 1) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                f[i] = z;
                fix(rem);
            }
        }
    }
    void search() {
        ++nodes;
        if (nodes % 1000000 == 0)
            cerr << "nodes " << nodes << " signatures " << memo.size() << "\n";
        if (compress())
            return;
        max_width = max(max_width, m);
        max_depth = max(max_depth, dep);
        if (m >= B - 1 || n + m + 2 >= N)
            throw logic_error("insufficient network capacity");
        fill_n(avoid, m * m * m, int8_t(-1));
        if (m < 2)
            throw logic_error("lost terminals");
        int minimum = *min_element(d, d + m);
        if (count(d, d + m, minimum) < 2)
            throw logic_error("unique minimum");
        for (U hh = (1U << m) - 1; hh; --hh) {
            if (popcount(hh) < 2)
                continue;
            hit = hh;
            h = k + 1;
            keep = 0;
            int twos = 0;
            for (int i = 0; i < m; ++i) {
                int e = d[i] + (int)(hh >> i & 1);
                h = min(h, e);
                if (e <= k)
                    keep |= 1U << i;
                if (e == 2)
                    ++twos;
            }
            if (h < popcount(hh))
                continue;
            if (twos >= 2) {
                ++resets;
                continue;
            } // new vertex is a third cap-2 terminal
            ++hitsets;
            int z = countr_zero(hit);
            f[z] = 0;
            for (g = 0; g < k; ++g) {
                fix(hit ^ (1U << z));
            }
        }
    }
};

int main(int argc, char **argv) {
    try {
        if (argc != 2 || (string(argv[1]) != "3" && string(argv[1]) != "4"))
            throw invalid_argument("usage: network 3 | network 4");
        k = stoi(argv[1]);
        full = (1 << k) - 1;
        for (int i = 0; i < k; ++i)
            for (int j = i; j < k; ++j)
                for (int l = j; l < k; ++l) {
                    if ((i + j + l) % k == 0)
                        continue;
                    a[0] = mod(-i);
                    a[1] = mod(-j);
                    a[2] = mod(-l);
                    add(0, 1, i + j);
                    add(1, 2, j + l);
                    add(2, 0, l + i);
                    Frame q;
                    q.n = q.m = 3;
                    for (int y = 0; y < 3; ++y) {
                        q.d[y] = 2;
                        q.x[y] = y;
                    }
                    if (!q.record())
                        throw logic_error("invalid initial triangle");
                    q.search();
                    cerr << "triangle " << i << j << l << " total states " << nodes
                         << " signatures " << memo.size() << "\n";
                    del(0, 1);
                    del(1, 2);
                    del(0, 2);
                }
        cout << "PASS k=" << k << " states=" << nodes << " stars=" << stars
             << " hitsets=" << hitsets << " resets=" << resets << " signatures=" << memo.size()
             << " cache_hits=" << reused << " max_depth=" << max_depth << " max_width=" << max_width
             << "\n";
        return 0;
    } catch (const exception &e) {
        cerr << "INCOMPLETE: " << e.what() << ", states=" << nodes << "\n";
        return 1;
    }
}
