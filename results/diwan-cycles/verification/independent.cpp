// Independent check for a fixed simple undirected graph. No host automorphisms.
// All vertex parities and edge residues with a restricted tree domain.
// Input: repeated k n m, then m pairs u v, vertices 0..n-1 in a connected order.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

struct Test {
    int k, n, m;
    bool edge[24][24]{};
    int a[24]{};
    std::vector<int> before[24];
    struct Arc {
        int y, w;
    };
    std::vector<Arc> ready[24];
    std::uint64_t nodes = 0;
    unsigned allowed;
    int target;

    // All alternative simple paths between the ends of the next edge.
    void dfs(int x, int total, unsigned seen) {
        if (x == target) {
            allowed &= ~(1U << ((k - total % k) % k));
            return;
        }
        seen |= 1U << x;
        for (auto [y, w] : ready[x]) {
            if (!(seen & (1U << y)))
                dfs(y, total + w + a[y], seen);
            if (!allowed)
                break;
        }
    }

    bool assign(int v, unsigned j = 0) {
        if (v == n)
            return true;
        ++nodes;
        if (j == before[v].size())
            return assign(v + 1);
        int x = before[v][j];
        const bool binary = !(k % 2);
        // Vertex v is first seen at its edge to the earliest neighbor.
        for (int p = 0; p <= int(binary && j == 0); ++p) {
            if (!j)
                a[v] = p;
            int lim = (binary && !j) ? k / 2 : k;
            allowed = (1U << lim) - 1;
            target = x;
            dfs(v, a[v], 0);
            unsigned choices = allowed;
            for (int w = 0; w < lim; ++w) {
                if (!(choices & (1U << w)))
                    continue;
                ready[v].push_back({x, w});
                ready[x].push_back({v, w});
                if (assign(v, j + 1))
                    return true;
                ready[v].pop_back();
                ready[x].pop_back();
            }
        }
        return false;
    }

    bool read() {
        if (!(std::cin >> k >> n >> m))
            return false;
        if (k < 2 || k > 16 || n < 1 || n > 24 || m < 0 || m > n * (n - 1) / 2)
            throw std::invalid_argument("header");
        for (int i = 0; i < m; ++i) {
            int u, v;
            if (!(std::cin >> u >> v) || u < 0 || u >= n || v < 0 || v >= n || u == v || edge[u][v])
                throw std::invalid_argument("edges");
            edge[u][v] = edge[v][u] = true;
        }
        for (int i = 1; i < n; ++i) {
            for (int j = 0; j < i; ++j)
                if (edge[i][j])
                    before[i].push_back(j);
            if (before[i].empty())
                throw std::invalid_argument("order");
        }
        return true;
    }
};

int main() {
    for (;;) {
        Test t;
        if (!t.read())
            break;
        bool possible = t.assign(1);
        std::cout << (possible ? "SAT" : "UNSAT") << ' ' << t.nodes << std::endl;
    }
}
