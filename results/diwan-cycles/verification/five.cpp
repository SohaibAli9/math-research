// Modulo five at degree seven. No caching. Uses the last-two-residue lemma.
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
int k = 5, full = 31;
constexpr int D = 7, depth_limit = 13, max_ret = 4;
L triads = 0;
L nodes = 0, stars = 0, hitsets = 0, resets = 0;

int max_width = 0, max_depth = 0;

int mod(int x) {
    return (x + 100 * k) % k;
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
int needed(int d, int e) {
    int y = max(d, e);
    return y <= D - 4 ? 3 : y <= D - 3 ? 4 : 5;
}
bool enough(int mask, int d, int e) {
    return popcount(U(mask)) >= needed(d, e);
}

struct Frame {
    int dep = 0, n = 0, m = 0;
    int x[B]{}, d[B]{}, p[B][B]{};
    int u[B]{}, f[B]{}, b[B]{}, g, h;
    int8_t avoid[B * B * B];
    int extra[B][B]{};
    U hit, keep;
    int raised(int i) const { return d[i] + int(hit >> i & 1); }
    bool wins() {
        for (int i = 1; i < m; ++i)
            for (int j = 0; j < i; ++j) {
                if (popcount(U(p[i][j])) != 4)
                    continue;
                for (int z = 0; z < m; ++z) {
                    if (z == i || z == j || popcount(U(p[i][z])) != 4 || popcount(U(p[j][z])) != 4)
                        continue;
                    int w = mod(countr_zero(U(full ^ p[i][z])) + countr_zero(U(full ^ p[j][z])) -
                                a[x[z]]);
                    // Normalized helper weight zero or the opposite residue
                    // available between i,j on a path missing z.
                    if (w == countr_zero(U(full ^ p[i][j])) ||
                        (paths(x[i], x[j], (1ULL << x[z]) | (1ULL << x[j]), a[x[i]]) >> w & 1)) {
                        ++triads;
                        return true;
                    }
                }
            }
        return false;
    }
    bool record() {
        for (int i = 1; i < m; ++i)
            for (int j = 0; j < i; ++j) {
                p[i][j] = p[j][i] = paths(x[i], x[j], 1ULL << x[j], a[x[i]]);
                if (enough(p[i][j], d[i], d[j]))
                    return false;
                if (!p[i][j])
                    throw logic_error("disconnected");
            }
        return true;
    }
    void apply() {
        if (h >= D)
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
            if (enough(u[i] | (1 << mod(f[i] + w)), raised(i), h))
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
                if (enough(all, raised(i), raised(j))) {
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
                if (enough(u[i], raised(i), h))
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
        if (wins())
            return;
        if (*max_element(d, d + m) > max_ret) {
            int pos = 0;
            for (int i = 0; i < m; ++i)
                if (d[i] <= max_ret) {
                    d[pos] = d[i];
                    x[pos++] = x[i];
                }
            m = pos;
            if (!record())
                throw logic_error("rescan");
        }
        if (dep >= depth_limit)
            throw runtime_error("depth limit");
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
            h = D;
            keep = 0;
            int twos = 0;
            for (int i = 0; i < m; ++i) {
                int e = d[i] + (int)(hh >> i & 1);
                h = min(h, e);
                if (e < D)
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

int main() {
    try {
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
                    del(0, 1);
                    del(1, 2);
                    del(0, 2);
                }
        cout << "PASS k=5 degree=7 states=" << nodes << " hitsets=" << hitsets << " stars=" << stars
             << " triads=" << triads << " resets=" << resets << " max_depth=" << max_depth
             << " max_width=" << max_width << "\n";
        return 0;
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << " states=" << nodes << "\n";
        return 1;
    }
}
