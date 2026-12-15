// Independent finite check via preorder levels and a field evaluation.
// Each order is separate. Pairwise distinct values and the exact number
// of rooted shapes certify both enumeration and separation.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
constexpr U P = (U(1) << 61) - 1;
constexpr int N = 21;
U factor[N+1], inverse[N+1], count[N+1];

inline U add(U x, U y) {
    U t = x+y;
    return t >= P ? t-P : t;
}
inline U mul(U x, U y) {
    const Wide val = Wide(x)*y;
    return add(U(val) & P, U(val >> 61));
}

// Coefficients of f(1+y,t0) at a single field element t0.
struct Poly {
    int n = 0;
    U data[N+1];
    Poly() { data[0] = 1; }
    void graft() {
        data[n+1] = mul(factor[n+1], data[n]);
        for (int j = n; j > 0; --j)
            data[j] = add(data[j], mul(factor[j], data[j-1]));
        ++n;
    }
    void combine(const Poly& b) {
        for (int i = n+1; i <= n+b.n; ++i) data[i] = 0;
        for (int i = n; i >= 0; --i) {
            for (int j = 1; j <= b.n; ++j)
                data[i+j] = add(data[i+j], mul(data[i], b.data[j]));
        }
        n += b.n;
    }
};

U eval(const int* levels, int n) {
    Poly stack[N];
    for (int i = n-1; i > 0; --i) {
        const int d = levels[i];
        Poly& child = stack[d];
        child.graft();
        stack[d-1].combine(child);
        child.n = 0;
    }
    Poly& t = stack[0];
    if (t.n != n-1) throw std::logic_error("wrong order");
    t.graft();
    U y = 0;
    for (int j = 0; j <= n; ++j) y = add(y, j % 2 ? P-t.data[j] : t.data[j]);
    return y;
}

bool next_level(int* v, int n) {
    int p = n-1;
    while (p > 0 && v[p] == 1) --p;
    if (!p) return false;
    int q = p-1;
    while (v[q] != v[p]-1) --q;
    for (int i = p; i < n; ++i) v[i] = v[i-(p-q)];
    return true;
}

void compute_counts() {
    // T(z) = z product_{i>=1} (1-z^i)^(-t_i).
    count[1] = 1;
    for (int n = 2; n <= N; ++n) {
        U sum = 0;
        for (int j = 1; j < n; ++j)
            for (int i = 1; i <= j; ++i)
                if (j % i == 0) sum += count[n-j] * i * count[i];
        if (sum % (n-1)) throw std::logic_error("rooted counts");
        count[n] = sum/(n-1);
    }
}

int main(int argc, char** argv) {
    const int through = argc > 1 ? std::atoi(argv[1]) : N;
    const U t = argc > 2 ? std::strtoull(argv[2], nullptr, 10) : 982451653;
    if (through < 1 || through > N || t >= P) return 2;
    compute_counts();
    inverse[1] = 1;
    for (int j = 1; j <= N; ++j) {
        if (j > 1) inverse[j] = P - mul(P/j, inverse[P%j]);
        if (mul(j, inverse[j]) != 1) throw std::logic_error("inverse");
        factor[j] = add(1, P-mul(t, inverse[j]));
    }
    for (int n = 1; n <= through; ++n) {
        int levels[N];
        for (int j = 0; j < n; ++j) levels[j] = j;
        std::vector<U> values;
        values.reserve(count[n]);
        do {
            values.push_back(eval(levels, n));
        } while (next_level(levels, n));
        if (values.size() != count[n]) throw std::logic_error("enumeration count");
        std::sort(values.begin(), values.end());
        if (std::adjacent_find(values.begin(), values.end()) != values.end())
            throw std::logic_error("residue tie, inconclusive");
        std::printf("PASS order=%d residues=%zu\n", n, values.size());
        std::fflush(stdout);
    }
    std::printf("PASS rooted trees through %d, t=%llu modulo 2^61-1\n",
                through, (unsigned long long)t);
}
