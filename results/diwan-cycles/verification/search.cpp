// Exact finite-domain search for zero-free Diwan labelings. C++20.
// The vertex order is part of the input. Each non-root needs an earlier neighbor.
// A cap of zero means unlimited. Stopped searches always return UNKNOWN.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;

using Bits = uint32_t;
constexpr int N = 26;
constexpr int K = 16;

struct Search {
    int k, n, m;
    uint64_t cap;
    int a[N]{}, e[N][N]{}, least[N]{};
    bool edge[N][N]{}, clique = true, biclique = true;
    vector<int> left[N];
    Bits neighbors[N]{}, all;
    int unitMin[K]{};
    uint64_t nodes = 0, prefixes[N + 1]{}, paths = 0;
    bool stopped = false;
    int floor_b = 0;
    int allowed[K][K]{};
    bool canonical_mode = false;
    int perm[N]{};
    Bits twins[N]{};
    vector<uint64_t> suffixes;
    uint64_t generation = 0;
    unsigned stride = 0;

    // Code order: interleave the spoke b with the other normalized edges
    // of each successive vertex, in natural order of the older endpoints.
    // Prefix relabellings here extend to automorphisms of the full host.
    bool smaller(int i, int u, Bits rest) {
        if (!rest)
            return false;
        const int r = perm[0], s = perm[1];
        Bits tried = 0;
        for (Bits scan = rest; scan;) {
            int x = pop(scan);
            if ((twins[x] & tried) || (biclique && (((x ^ r ^ i) & 1) != 0)))
                continue;
            tried |= 1U << x;
            const int p = clique || (i & 1) ? r : s;
            const int b = (u * (a[x] + a[p] + 2 * e[x][p])) % k;
            if (b < least[i])
                return true;
            if (b > least[i])
                continue;
            bool eq = true;
            for (int j : left[i]) {
                if (j == left[i][0])
                    continue;
                const int y = perm[j];
                int t;
                if (clique)
                    t = e[x][y] - e[r][x] - e[r][y] - a[r];
                else {
                    int z = (i & 1) ? s : r;
                    t = e[x][y] - e[p][x] - e[z][y] + e[r][s];
                }
                int d = (u * mod(t)) % k;
                if (d < e[i][j])
                    return true;
                if (d > e[i][j]) {
                    eq = false;
                    break;
                }
            }
            if (!eq)
                continue;
            perm[i] = x;
            if (smaller(i + 1, u, rest ^ (1U << x)))
                return true;
        }
        return false;
    }

    bool canonical(int v) {
        Bits live = (1U << v) - 1;
        for (int x = 0; x < v; ++x) {
            twins[x] = 0;
            for (int y = 0; y < x; ++y) {
                if (a[x] != a[y] || (biclique && ((x ^ y) & 1)))
                    continue;
                bool same = true;
                for (int z = 0; z < v; ++z) {
                    if (z != x && z != y && edge[x][z] && e[x][z] != e[y][z]) {
                        same = false;
                        break;
                    }
                }
                if (same)
                    twins[x] |= 1U << y;
            }
        }
        for (int r = 0; r < v; ++r) {
            if (biclique && (r & 1) && ((n & 1) || (v & 1)))
                continue;
            if (twins[r])
                continue;
            perm[0] = r;
            for (Bits scan = live & neighbors[r]; scan;) {
                int s = pop(scan);
                if (twins[s] & ~(1U << r))
                    continue;
                int b = (a[r] + a[s] + 2 * e[r][s]) % k;
                if (unitMin[b] != least[1])
                    continue;
                perm[1] = s;
                for (int u = 1; u < k; ++u) {
                    if ((b * u) % k != least[1] || gcd(u, k) != 1)
                        continue;
                    if (smaller(2, u, live ^ (1U << r) ^ (1U << s)))
                        return false;
                }
            }
        }
        return true;
    }

    int mod(int t) const { return (t + 4 * k) % k; }
    static int pop(Bits &bits) {
        const int i = countr_zero(bits);
        bits &= bits - 1;
        return i;
    }

    void read() {
        if (!(cin >> k >> n >> m >> cap) || k < 2 || k > K || n < 2 || n > N || m < 0 ||
            m > n * (n - 1) / 2)
            throw invalid_argument("invalid header");
        for (int i = 0; i < m; ++i) {
            int u, v;
            if (!(cin >> u >> v) || u < 0 || v < 0 || u >= n || v >= n || u == v || edge[u][v])
                throw invalid_argument("bad edge");
            edge[u][v] = edge[v][u] = true;
            neighbors[u] |= 1U << v;
            neighbors[v] |= 1U << u;
        }
        for (int v = 1; v < n; ++v) {
            for (int j = 0; j < v; ++j) {
                if (edge[v][j])
                    left[v].push_back(j);
                clique &= edge[v][j];
                biclique &= (edge[v][j] == bool((v ^ j) & 1));
            }
            if (left[v].empty())
                throw invalid_argument("order needs connected prefixes");
        }
        all = (1U << k) - 1;
        for (int x = 0; x < k; ++x) {
            unitMin[x] = x;
            for (int u = 1; u < k; ++u)
                if (gcd(u, k) == 1)
                    unitMin[x] = min(unitMin[x], (x * u) % k);
        }
    }

    // Find residues NEGATIVE of full old x-y path weights, including endpoints.
    // Once every residue occurs, no new vertex adjacent to both can work.
    Bits forb(int x, int y, Bits available, int sum, Bits seen = 0) {
        if (++paths == 0)
            throw overflow_error("path counter overflow");
        if (edge[x][y]) {
            seen |= 1U << mod(-sum - e[x][y] - a[y]);
            if (seen == all)
                return seen;
        }
        Bits go = available & neighbors[x];
        while (go) {
            int z = pop(go);
            seen = forb(z, y, available ^ (1U << z), mod(sum + e[x][z] + a[z]), seen);
            if (seen == all)
                break;
        }
        return seen;
    }

    Bits shift_right(Bits b, int d) const { return ((b >> d) | (b << (k - d))) & all; }

    // At a large prefix compute the set of negative suffix sums, excluding
    // the initial vertex. The target and the weighting stay fixed during a
    // generation. Equal rows can be interchanged in the remaining subgraph.
    Bits suffix(int x, int y, Bits available) {
        auto &slot = suffixes[size_t(x) * stride + available];
        if ((slot >> K) == generation)
            return Bits(slot & ((1U << K) - 1));
        if (++paths == 0)
            throw overflow_error("path counter overflow");
        Bits seen = edge[x][y] ? (1U << mod(-e[x][y] - a[y])) : 0;
        const Bits choices = available & neighbors[x];
        for (Bits scan = choices; scan && seen != all;) {
            int z = pop(scan);
            if (canonical_mode && (clique || biclique) && (twins[z] & choices))
                continue;
            seen |= shift_right(suffix(z, y, available ^ (1U << z)), mod(e[x][z] + a[z]));
        }
        slot = (generation << K) | seen;
        return seen;
    }

    Bits old_paths(int v, int x, int y, Bits available) {
        if (v < 8 || v > 20)
            return forb(x, y, available, a[x]);
        if (++generation >= 1ULL << (64 - K))
            throw overflow_error("path cache counter overflow");
        stride = 1U << v;
        if (suffixes.size() < size_t(v) * stride)
            suffixes.resize(size_t(v) * stride);
        return shift_right(suffix(x, y, available), a[x]);
    }

    // Given a[v] and its zero parent edge, place the other incident edges.
    // Domains are copied only for this vertex, so backtracking restores them.
    bool extend(int v, Bits unassigned, const Bits *dom, const Bits bad[][N]) {
        if (!unassigned)
            return solve(v + 1);
        if (cap && nodes >= cap) {
            stopped = true;
            return false;
        }
        ++nodes;
        int x = -1, size = k + 1;
        for (Bits scan = unassigned; scan;) {
            int i = pop(scan);
            int s = popcount(dom[i]);
            if (!s)
                return false;
            if (s < size) {
                x = i;
                size = s;
            }
        }
        unassigned ^= 1U << x;
        for (Bits choices = dom[x]; choices;) {
            int b = pop(choices);
            Bits next[N];
            bool ok = true;
            for (Bits scan = unassigned; scan;) {
                int i = pop(scan);
                next[i] = dom[i] & ~shift_right(bad[i][x], mod(a[v] + b));
                if (!next[i]) {
                    ok = false;
                    break;
                }
            }
            if (!ok)
                continue;
            e[x][v] = e[v][x] = b;
            if (extend(v, unassigned, next, bad))
                return true;
            if (stopped)
                return false;
        }
        return false;
    }

    bool solve(int v) {
        if (canonical_mode && (clique || biclique) && v >= 3 && !canonical(v))
            return false;
        ++prefixes[v];
        if (v == n)
            return true;
        if (cap && nodes >= cap) {
            stopped = true;
            return false;
        }
        ++nodes;
        // Gauge transformations e(ij) += f(i)+f(j), a(i) -= 2 f(i)
        // make the root label 0 (odd k), or 0/1 (even k), and tree edges 0.
        const int p = left[v][0];
        e[p][v] = e[v][p] = 0;
        Bits bad[N][N];
        Bits unassigned = 0;
        for (int x : left[v]) {
            if (x == p)
                continue;
            unassigned |= 1U << x;
            for (int y : left[v]) {
                if (x == y)
                    break;
                Bits avail = ((1U << v) - 1) ^ (1U << x) ^ (1U << y);
                bad[x][y] = bad[y][x] = old_paths(v, x, y, avail);
                if (bad[x][y] == all)
                    return false;
            }
        }
        // b(ij)=a(i)+a(j)+2e(ij) is gauge invariant. In a clique or the
        // alternating balanced biclique, put a minimum b over unit scalings
        // and edges on 01. Sort root neighbors by b, independently on each side.
        const bool sym = clique || biclique;
        const int step = clique ? 1 : 2;
        const int lo = (sym && v > 1) ? (v - step > p ? least[v - step] : floor_b) : 0;
        for (int b = lo; b < k; ++b) {
            if (v == 1) {
                if (b != unitMin[b])
                    continue;
                floor_b = sym ? b : 0;
                for (int u = 0; u < k; ++u)
                    for (int z = 0; z < k; ++z) {
                        int d = 0;
                        for (int t = 0; t < k; ++t)
                            if (unitMin[mod(u + z + 2 * t)] >= floor_b)
                                d |= 1U << t;
                        allowed[u][z] = d;
                    }
            }
            if (unitMin[b] < floor_b)
                continue;
            least[v] = b;
            a[v] = mod(b - a[p]);
            Bits dom[N];
            bool ok = true;
            for (Bits scan = unassigned; scan;) {
                int x = pop(scan);
                dom[x] = allowed[a[v]][a[x]] & ~shift_right(bad[x][p], a[v]);
                if (!dom[x]) {
                    ok = false;
                    break;
                }
            }
            if (ok && extend(v, unassigned, dom, bad))
                return true;
            if (stopped)
                return false;
        }
        return false;
    }

    void run() {
        bool sat = false;
        // A uniform change a -= c, e += c preserves every cycle. In
        // canonical mode choose c = a[0], then normalize tree edges as usual.
        for (int i = 0; i < (canonical_mode ? 1 : gcd(2, k)) && !stopped && !sat; ++i) {
            a[0] = i;
            sat = solve(1);
        }
        cout << "{\"status\":\""
             << (sat       ? "SAT"
                 : stopped ? "UNKNOWN"
                           : "UNSAT")
             << "\",\"nodes\":" << nodes << ",\"paths\":" << paths << ",\"prefixes\":[";
        for (int i = 1; i <= n; ++i)
            cout << (i > 1 ? "," : "") << prefixes[i];
        cout << "]";
        if (sat) {
            cout << ",\"graph\":{\"k\":" << k << ",\"vertices\":[";
            for (int i = 0; i < n; ++i)
                cout << (i ? "," : "") << a[i];
            cout << "],\"edges\":[";
            bool sep = false;
            for (int v = 1; v < n; ++v)
                for (int x : left[v]) {
                    cout << (sep ? "," : "") << "[" << x << "," << v << "," << e[x][v] << "]";
                    sep = true;
                }
            cout << "]}";
        }
        cout << "}\n";
    }
};

int main(int argc, char **argv) {
    try {
        Search s;
        if (argc == 2 && string(argv[1]) == "--canonical")
            s.canonical_mode = true;
        else if (argc != 1)
            throw invalid_argument("usage: search [--canonical]");
        s.read();
        s.run();
    } catch (const exception &e) {
        cerr << e.what() << "\n";
        return 2;
    }
}
