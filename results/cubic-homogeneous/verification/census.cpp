// Independent four-colour audit of a connected cubic graph6 stream.
// Standard input may be plain or gzip compressed. Negative cases are
// certified locally (subdivided prism) or emitted for the Python verifier.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <zlib.h>

using namespace std;
using Byte = uint8_t;
constexpr int bound = 28;
struct State {
    array<Byte, bound> domain{}, colour{};
};
struct Graph {
    int n = 0;
    int adj[bound][3]{};
    unsigned neighbours[bound]{};

    void parse(const char *s) {
        n = s[0] - 63;
        if (n < 4 || n > bound || n % 2 || int(strlen(s)) != 1 + (n * (n - 1) + 11) / 12)
            throw runtime_error("invalid small graph6 length or order");
        int degree[bound]{};
        int pos = 1, remaining = 0, value = 0;
        fill_n(neighbours, n, 0u);
        for (int j = 1; j < n; ++j)
            for (int i = 0; i < j; ++i) {
                if (remaining == 0) {
                    value = s[pos++] - 63;
                    if (value < 0 || value > 63)
                        throw runtime_error("invalid graph6");
                    remaining = 6;
                }
                if ((value >> --remaining) & 1) {
                    if (degree[i] >= 3 || degree[j] >= 3)
                        throw runtime_error("excess degree");
                    adj[i][degree[i]++] = j;
                    adj[j][degree[j]++] = i;
                    neighbours[i] |= 1u << j;
                    neighbours[j] |= 1u << i;
                }
            }
        if (value & ((1 << remaining) - 1))
            throw runtime_error("nonzero padding");
        unsigned todo = 1, seen = 0;
        while (todo) {
            int v = countr_zero(todo);
            if (degree[v] != 3)
                throw runtime_error("not cubic");
            seen |= 1u << v;
            todo = (todo | neighbours[v]) & ~seen;
        }
        if (popcount(seen) != n)
            throw runtime_error("disconnected");
    }

    bool is_solution(const State &s) const {
        for (int v = 0; v < n; ++v) {
            if (s.colour[v] > 8 || !has_single_bit(s.colour[v]))
                return false;
            unsigned used = 0;
            for (int u : adj[v])
                used |= s.colour[u];
            if ((used & s.colour[v]) || popcount(used) != 2)
                return false;
        }
        return true;
    }

    // Only prune by already assigned neighbours or a triple with two
    // assigned entries. All surviving colours remain eligible.
    bool assign(State &s, int v, unsigned col) const {
        s.colour[v] = col;
        for (int w : adj[v]) {
            if (s.colour[w] == 0 && !(s.domain[w] &= ~col))
                return false;
            const auto &row = adj[w];
            int a = row[0] == v ? row[2] : row[0];
            int b = row[1] == v ? row[2] : row[1];
            if (!s.colour[a])
                swap(a, b);
            if (s.colour[a] && !s.colour[b]) {
                unsigned other = s.colour[a];
                unsigned allowed = other == col ? ~col : (other | col);
                if (!(s.domain[b] &= allowed))
                    return false;
            }
        }
        return true;
    }

    bool search(const State &s, unsigned uncoloured, unsigned used) const {
        if (!uncoloured) {
            if (!is_solution(s))
                throw runtime_error("invalid positive certificate");
            return true;
        }
        int best = 5, v = -1;
        for (unsigned left = uncoloured; left; left &= left - 1) {
            int u = countr_zero(left);
            int size = popcount(s.domain[u]);
            if (size < best) {
                best = size;
                v = u;
                if (best == 1)
                    break;
            }
        }
        // Colours not yet used are equivalent by permutation.
        unsigned choices = s.domain[v] & (used | (used + 1));
        for (; choices; choices &= choices - 1) {
            unsigned c = choices & -choices;
            State t = s;
            if (assign(t, v, c) && search(t, uncoloured ^ (1u << v), used | c))
                return true;
        }
        return false;
    }

    bool four() const {
        State s;
        s.domain.fill(15);
        return search(s, (1u << n) - 1, 0);
    }

    // Look for a triangle with three distinct neighbours inducing a
    // two-edge path whose endpoints have a further common neighbour.
    bool has_prism() const {
        for (int a = 0; a < n; ++a)
            for (int i = 0; i < 3; ++i)
                for (int j = i + 1; j < 3; ++j) {
                    int b = adj[a][i], c = adj[a][j];
                    if (b < a || c < a || !(neighbours[b] & (1u << c)))
                        continue;
                    unsigned tri = (1u << a) | (1u << b) | (1u << c);
                    unsigned ext = (neighbours[a] | neighbours[b] | neighbours[c]) & ~tri;
                    if (popcount(ext) != 3)
                        continue;
                    for (unsigned set = ext; set; set &= set - 1) {
                        int z = countr_zero(set);
                        unsigned ends = neighbours[z] & ext;
                        if (popcount(ends) != 2)
                            continue;
                        int x = countr_zero(ends), y = countr_zero(ends & (ends - 1));
                        if (neighbours[x] & neighbours[y] & ~(ext | tri))
                            return true;
                    }
                }
        return false;
    }
};

#ifndef SNARK_FILTER
int main() {
    gzFile input = gzdopen(0, "rb");
    if (!input)
        return 2;
    gzbuffer(input, 1 << 20);
    char line[256];
    Graph g;
    uint64_t count = 0, sat = 0, prisms = 0;
    while (gzgets(input, line, sizeof line)) {
        line[strcspn(line, "\r\n")] = 0;
        g.parse(line);
        ++count;
        if (g.four())
            ++sat;
        else if (g.has_prism())
            ++prisms;
        else
            cout << line << '\n';
        if (count % 10000000 == 0)
            cerr << "progress " << count << endl;
    }
    if (!gzeof(input) || gzclose(input) != Z_OK)
        return 3;
    cerr << "n=" << g.n << " total=" << count << " checked_witness=" << sat << " prism=" << prisms
         << " remaining=" << count - sat - prisms << endl;
}

#else
// The generator owns the rows, each with a fourth padding byte.
static uint64_t total_seen = 0, sat = 0, prisms = 0;
static int n_seen = 0;
extern "C" int audit_graph(const unsigned char (*rows)[4], int n) {
    if (n < 4 || n > bound || (n_seen && n_seen != n))
        throw runtime_error("order");
    n_seen = n;
    Graph g;
    g.n = n;
    for (int v = 0; v < n; ++v) {
        for (int j = 0; j < 3; ++j) {
            int w = rows[v][j];
            if (w >= n || w == v || (g.neighbours[v] & (1u << w)))
                throw runtime_error("invalid incidence");
            g.adj[v][j] = w;
            g.neighbours[v] |= 1u << w;
        }
    }
    for (int v = 0; v < n; ++v)
        for (int u : g.adj[v])
            if (!(g.neighbours[u] & (1u << v)))
                throw runtime_error("asymmetric edge");
    if (++total_seen % 50000000 == 0)
        cerr << "progress " << total_seen << endl;
    if (g.four()) {
        ++sat;
        return 0;
    }
    if (g.has_prism()) {
        ++prisms;
        return 0;
    }
    return 1; // Ask snarkhunter to emit this graph in graph6.
}
extern "C" void audit_summary() {
    cerr << "n=" << n_seen << " total=" << total_seen << " checked_witness=" << sat
         << " prism=" << prisms << " remaining=" << total_seen - sat - prisms << endl;
}
#endif
