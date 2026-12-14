// Fast single-threaded Heilbronn unit-square solver (n=15, n=16)
// Strategies (none use deletions from n>=17):
//  1. Continuous 4D-hypercube projection scan (n=16, exact SL(2,R) parallelogram embed)
//  2. Symmetry-orbit smooth continuation (C2, C4, RX, RD, D2 in square; C1/C2/C3/C5 in disk)
//  3. Growing n=15 -> n=16 (inserting a 16th point into top cells + smooth/SLP reorganization)
//  4. Exact bounded-variable primal simplex Trust-Region SLP (adaptive active set)
//  5. Multi-walker Record-to-Record Travel (RRT) Basin-Hopping:
//     - Chains of 1-pt & 2-pt global LP relocations, C2-pair relocations,
//       multi-line crossings, SL(2,R) multi-parallelogram re-embeddings,
//       and D4-aligned matched crossover with smooth untangling.
//
// Compile: g++ -O3 -march=native -std=c++20 -Wall -Wextra solver.cpp -o solver

#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <limits>
#include <numeric>
#include <sstream>
#include <string>
#include <utility>
#include <vector>

namespace {

constexpr int MAX_N = 16;
constexpr int MAX_TRI = 560; // C(16, 3)

struct RNG {
    uint64_t s[4];
    explicit RNG(uint64_t seed) {
        for (int i = 0; i < 4; ++i) {
            seed += 0x9e3779b97f4a7c15ULL;
            uint64_t z = seed;
            z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
            z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
            s[i] = z ^ (z >> 31);
        }
    }
    static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
    inline uint64_t next_u64() {
        uint64_t res = rotl(s[1] * 5, 7) * 9;
        uint64_t t = s[1] << 17;
        s[2] ^= s[0];
        s[3] ^= s[1];
        s[1] ^= s[2];
        s[0] ^= s[3];
        s[2] ^= t;
        s[3] = rotl(s[3], 45);
        return res;
    }
    inline double uniform() { return (next_u64() >> 11) * (1.0 / 9007199254740992.0); }
    inline double uniform(double a, double b) { return a + (b - a) * uniform(); }
    inline int randint(int n) { return static_cast<int>(next_u64() % static_cast<uint64_t>(n)); }
    inline double normal() {
        double u1 = std::max(1e-15, uniform());
        double u2 = uniform();
        return std::sqrt(-2.0 * std::log(u1)) * std::cos(6.28318530717958647692 * u2);
    }
};

struct Pt {
    double x = 0.0, y = 0.0;
};

struct Config {
    int n = 16;
    std::array<Pt, MAX_N> p{};
};

struct Tri {
    uint8_t i, j, k;
};

struct TriTable {
    int n = 0;
    int m = 0;
    std::array<Tri, MAX_TRI> tris{};
    void init(int n_) {
        n = n_;
        m = 0;
        for (int i = 0; i < n; ++i)
            for (int j = i + 1; j < n; ++j)
                for (int k = j + 1; k < n; ++k)
                    tris[m++] = {static_cast<uint8_t>(i), static_cast<uint8_t>(j), static_cast<uint8_t>(k)};
    }
};

inline double tri_det(const Pt& a, const Pt& b, const Pt& c) {
    return (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x);
}

double eval_min_det(const Config& cfg, const TriTable& tt, int* argmin = nullptr) {
    double best = 1e30;
    int idx = 0;
    for (int t = 0; t < tt.m; ++t) {
        const auto& tr = tt.tris[t];
        double d = std::fabs(tri_det(cfg.p[tr.i], cfg.p[tr.j], cfg.p[tr.k]));
        if (d < best) {
            best = d;
            idx = t;
        }
    }
    if (argmin) *argmin = idx;
    return best;
}

inline double eval_area(const Config& cfg, const TriTable& tt) {
    return 0.5 * eval_min_det(cfg, tt);
}

inline void clamp_square(Config& cfg) {
    for (int i = 0; i < cfg.n; ++i) {
        cfg.p[i].x = std::clamp(cfg.p[i].x, 0.0, 1.0);
        cfg.p[i].y = std::clamp(cfg.p[i].y, 0.0, 1.0);
    }
}

// ============================================================================
// Exact Minimum-Area Enclosing Parallelogram (stack-allocated, zero heap alloc)
// ============================================================================
struct HullEdge {
    double nx, ny;
    double min_p, max_p, w;
};

static int convex_hull_inplace(const Config& cfg, Pt* hull_out) {
    std::array<Pt, MAX_N> pts{};
    for (int i = 0; i < cfg.n; ++i) pts[i] = cfg.p[i];
    std::sort(pts.begin(), pts.begin() + cfg.n, [](const Pt& a, const Pt& b) {
        return a.x < b.x || (a.x == b.x && a.y < b.y);
    });
    Pt h[2 * MAX_N];
    int sz = 0;
    auto cross = [](const Pt& o, const Pt& a, const Pt& b) {
        return (a.x - o.x) * (b.y - o.y) - (a.y - o.y) * (b.x - o.x);
    };
    for (int i = 0; i < cfg.n; ++i) {
        while (sz >= 2 && cross(h[sz - 2], h[sz - 1], pts[i]) <= 1e-13) sz--;
        h[sz++] = pts[i];
    }
    int lower = sz + 1;
    for (int i = cfg.n - 2; i >= 0; --i) {
        while (sz >= lower && cross(h[sz - 2], h[sz - 1], pts[i]) <= 1e-13) sz--;
        h[sz++] = pts[i];
    }
    if (sz > 0) sz--;
    for (int i = 0; i < sz; ++i) hull_out[i] = h[i];
    return sz;
}

// Returns best area-normalized Config in [0,1]^2; optionally fills top-K embeddings & returns min B
Config best_parallelogram_embed(const Config& cfg, std::vector<Config>* top_k = nullptr,
                                int max_k = 0, double* out_min_B = nullptr) {
    Pt hull[2 * MAX_N];
    int h = convex_hull_inplace(cfg, hull);
    if (h < 3) {
        if (out_min_B) *out_min_B = 1e30;
        return cfg;
    }

    HullEdge edges[MAX_N];
    int ne = 0;
    for (int i = 0; i < h; ++i) {
        Pt a = hull[i], b = hull[(i + 1) % h];
        double dx = b.x - a.x, dy = b.y - a.y;
        double len = std::hypot(dx, dy);
        if (len < 1e-12) continue;
        double nx = -dy / len, ny = dx / len;
        double mn = 1e30, mx = -1e30;
        for (int k = 0; k < cfg.n; ++k) {
            double proj = cfg.p[k].x * nx + cfg.p[k].y * ny;
            if (proj < mn) mn = proj;
            if (proj > mx) mx = proj;
        }
        if (mx - mn > 1e-12) edges[ne++] = {nx, ny, mn, mx, mx - mn};
    }
    if (ne < 2) {
        if (out_min_B) *out_min_B = 1e30;
        return cfg;
    }

    struct Cand {
        double area;
        int a, b;
    };
    Cand cands[MAX_N * MAX_N];
    int nc = 0;
    for (int a = 0; a < ne; ++a) {
        for (int b = a + 1; b < ne; ++b) {
            double det = std::fabs(edges[a].nx * edges[b].ny - edges[a].ny * edges[b].nx);
            if (det < 1e-7) continue;
            double B = (edges[a].w * edges[b].w) / det;
            cands[nc++] = {B, a, b};
        }
    }
    if (nc == 0) {
        if (out_min_B) *out_min_B = 1e30;
        return cfg;
    }
    if (!top_k || max_k <= 1) {
        int best_i = 0;
        for (int i = 1; i < nc; ++i)
            if (cands[i].area < cands[best_i].area) best_i = i;
        if (out_min_B) *out_min_B = cands[best_i].area;
        const auto& ea = edges[cands[best_i].a];
        const auto& eb = edges[cands[best_i].b];
        Config out = cfg;
        for (int k = 0; k < cfg.n; ++k) {
            out.p[k].x = std::clamp((cfg.p[k].x * ea.nx + cfg.p[k].y * ea.ny - ea.min_p) / ea.w, 0.0, 1.0);
            out.p[k].y = std::clamp((cfg.p[k].x * eb.nx + cfg.p[k].y * eb.ny - eb.min_p) / eb.w, 0.0, 1.0);
        }
        return out;
    }

    std::sort(cands, cands + nc, [](const Cand& x, const Cand& y) { return x.area < y.area; });
    if (out_min_B) *out_min_B = cands[0].area;
    auto build = [&](int a, int b) {
        Config out = cfg;
        const auto& ea = edges[a];
        const auto& eb = edges[b];
        for (int k = 0; k < cfg.n; ++k) {
            out.p[k].x = std::clamp((cfg.p[k].x * ea.nx + cfg.p[k].y * ea.ny - ea.min_p) / ea.w, 0.0, 1.0);
            out.p[k].y = std::clamp((cfg.p[k].x * eb.nx + cfg.p[k].y * eb.ny - eb.min_p) / eb.w, 0.0, 1.0);
        }
        return out;
    };
    top_k->clear();
    int cnt = std::min(max_k, nc);
    for (int i = 0; i < cnt; ++i) top_k->push_back(build(cands[i].a, cands[i].b));
    return (*top_k)[0];
}

// ============================================================================
// Bounded-Variable Primal Simplex for Minimax LP
// ============================================================================
struct MinimaxLPSolver {
    static constexpr int MAX_ROWS = 96;
    static constexpr int MAX_VARS = 2 * MAX_N;
    static constexpr int MAX_COLS = 1 + 2 * MAX_VARS + MAX_ROWS;

    double A[MAX_ROWS][MAX_COLS];
    double c[MAX_COLS];
    double U[MAX_COLS];
    double val[MAX_ROWS];
    int B[MAX_ROWS];
    int8_t state[MAX_COLS];

    double solve(int m, int V,
                 const double* r,
                 const double* G,
                 const double* lb,
                 const double* ub,
                 double tau_cap,
                 double* d_out,
                 int max_pivots = 450) {
        std::fill(d_out, d_out + V, 0.0);
        if (m <= 0 || V <= 0) return 0.0;

        int pos_col[MAX_VARS], neg_col[MAX_VARS];
        int n_x = 1;
        U[0] = tau_cap;
        for (int j = 0; j < V; ++j) {
            if (ub[j] > 1e-15) {
                pos_col[j] = n_x;
                U[n_x++] = ub[j];
            } else {
                pos_col[j] = -1;
            }
            if (-lb[j] > 1e-15) {
                neg_col[j] = n_x;
                U[n_x++] = -lb[j];
            } else {
                neg_col[j] = -1;
            }
        }
        int n_tot = n_x + m;
        for (int i = 0; i < m; ++i) U[n_x + i] = 1e30;

        for (int i = 0; i < m; ++i) {
            double* row = A[i];
            std::memset(row, 0, sizeof(double) * n_tot);
            row[0] = 1.0;
            const double* gi = G + i * V;
            for (int j = 0; j < V; ++j) {
                double gij = gi[j];
                if (pos_col[j] >= 0) row[pos_col[j]] = -gij;
                if (neg_col[j] >= 0) row[neg_col[j]] = gij;
            }
            row[n_x + i] = 1.0;
            val[i] = std::max(0.0, r[i]);
            B[i] = n_x + i;
        }
        std::memset(c, 0, sizeof(double) * n_tot);
        c[0] = 1.0;
        for (int j = 0; j < n_x; ++j) state[j] = -1;
        for (int i = 0; i < m; ++i) state[n_x + i] = 0;

        int deg_streak = 0;
        constexpr double EPS_C = 1e-11;
        constexpr double EPS_P = 1e-12;

        for (int iter = 0; iter < max_pivots; ++iter) {
            int e = -1;
            int dir = 0;
            bool use_bland = (deg_streak >= 12);
            if (use_bland) {
                for (int j = 0; j < n_tot; ++j) {
                    if (state[j] == -1 && c[j] > EPS_C) {
                        e = j;
                        dir = 1;
                        break;
                    }
                    if (state[j] == 1 && c[j] < -EPS_C) {
                        e = j;
                        dir = -1;
                        break;
                    }
                }
            } else {
                double best_rc = EPS_C;
                for (int j = 0; j < n_tot; ++j) {
                    if (state[j] == -1 && c[j] > best_rc) {
                        best_rc = c[j];
                        e = j;
                        dir = 1;
                    } else if (state[j] == 1 && -c[j] > best_rc) {
                        best_rc = -c[j];
                        e = j;
                        dir = -1;
                    }
                }
            }
            if (e < 0) break;

            double theta = U[e];
            int p = -1;
            int8_t leave_state = 0;
            double best_piv_mag = 0.0;

            for (int i = 0; i < m; ++i) {
                double alpha = dir * A[i][e];
                if (alpha > EPS_P) {
                    double ratio = val[i] / alpha;
                    if (ratio < theta - 1e-13 ||
                        (std::fabs(ratio - theta) <= 1e-13 &&
                         (p < 0 || (use_bland ? B[i] < B[p] : std::fabs(alpha) > best_piv_mag)))) {
                        theta = std::max(0.0, ratio);
                        p = i;
                        leave_state = -1;
                        best_piv_mag = std::fabs(alpha);
                    }
                } else if (alpha < -EPS_P && U[B[i]] < 1e20) {
                    double ratio = (U[B[i]] - val[i]) / (-alpha);
                    if (ratio < theta - 1e-13 ||
                        (std::fabs(ratio - theta) <= 1e-13 &&
                         (p < 0 || (use_bland ? B[i] < B[p] : std::fabs(alpha) > best_piv_mag)))) {
                        theta = std::max(0.0, ratio);
                        p = i;
                        leave_state = 1;
                        best_piv_mag = std::fabs(alpha);
                    }
                }
            }

            if (theta > 1e25) break;
            if (theta < 1e-14)
                deg_streak++;
            else
                deg_streak = 0;

            for (int i = 0; i < m; ++i) {
                val[i] -= (dir * A[i][e]) * theta;
                if (val[i] < 0.0 && val[i] > -1e-11) val[i] = 0.0;
                if (U[B[i]] < 1e20 && val[i] > U[B[i]] && val[i] < U[B[i]] + 1e-11) val[i] = U[B[i]];
            }

            if (p < 0) {
                state[e] = -state[e];
                continue;
            }

            double new_val_e = (state[e] == -1) ? theta : (U[e] - theta);
            val[p] = std::clamp(new_val_e, 0.0, U[e]);

            double piv = A[p][e];
            double inv_piv = 1.0 / piv;
            double* prow = A[p];
            for (int j = 0; j < n_tot; ++j) prow[j] *= inv_piv;
            prow[e] = 1.0;

            for (int i = 0; i < m; ++i) {
                if (i == p) continue;
                double f = A[i][e];
                if (std::fabs(f) < 1e-16) continue;
                double* row = A[i];
                for (int j = 0; j < n_tot; ++j) row[j] -= f * prow[j];
                row[e] = 0.0;
            }
            double fc = c[e];
            if (std::fabs(fc) > 1e-16) {
                for (int j = 0; j < n_tot; ++j) c[j] -= fc * prow[j];
                c[e] = 0.0;
            }

            int old_b = B[p];
            B[p] = e;
            state[e] = 0;
            state[old_b] = leave_state;
        }

        double xsol[MAX_COLS];
        for (int j = 0; j < n_x; ++j) xsol[j] = (state[j] == 1) ? U[j] : 0.0;
        for (int i = 0; i < m; ++i) {
            if (B[i] < n_x) xsol[B[i]] = val[i];
        }
        for (int j = 0; j < V; ++j) {
            double dp = (pos_col[j] >= 0) ? xsol[pos_col[j]] : 0.0;
            double dq = (neg_col[j] >= 0) ? xsol[neg_col[j]] : 0.0;
            d_out[j] = std::clamp(dp - dq, lb[j], ub[j]);
        }
        return std::max(0.0, xsol[0]);
    }
};

// ============================================================================
// Symmetry Parameterization
// ============================================================================
enum class SymMode { NONE = 0, C2 = 1, C4 = 2, RX = 3, RD = 4, D2 = 5 };

struct SymMap {
    SymMode mode = SymMode::NONE;
    int n = 16;
    int V = 32;
    int pid[2 * MAX_N]{};
    double sign[2 * MAX_N]{};
    double offset[2 * MAX_N]{};

    void init(SymMode m_, int n_) {
        mode = m_;
        n = n_;
        if (mode == SymMode::NONE) {
            V = 2 * n;
            for (int k = 0; k < V; ++k) {
                pid[k] = k;
                sign[k] = 1.0;
                offset[k] = 0.0;
            }
        } else if (mode == SymMode::C2) {
            int h = n / 2;
            V = 2 * h;
            for (int i = 0; i < h; ++i) {
                pid[2 * i] = 2 * i;         sign[2 * i] = 1.0;     offset[2 * i] = 0.0;
                pid[2 * i + 1] = 2 * i + 1; sign[2 * i + 1] = 1.0; offset[2 * i + 1] = 0.0;
                int j = i + h;
                pid[2 * j] = 2 * i;         sign[2 * j] = -1.0;     offset[2 * j] = 1.0;
                pid[2 * j + 1] = 2 * i + 1; sign[2 * j + 1] = -1.0; offset[2 * j + 1] = 1.0;
            }
        } else if (mode == SymMode::C4) {
            int q = n / 4;
            V = 2 * q;
            for (int i = 0; i < q; ++i) {
                int px = 2 * i, py = 2 * i + 1;
                int i0 = 4 * i, i1 = 4 * i + 1, i2 = 4 * i + 2, i3 = 4 * i + 3;
                pid[2 * i0] = px;     sign[2 * i0] = 1.0;     offset[2 * i0] = 0.0;
                pid[2 * i0 + 1] = py; sign[2 * i0 + 1] = 1.0; offset[2 * i0 + 1] = 0.0;
                pid[2 * i1] = py;     sign[2 * i1] = -1.0;    offset[2 * i1] = 1.0;
                pid[2 * i1 + 1] = px; sign[2 * i1 + 1] = 1.0; offset[2 * i1 + 1] = 0.0;
                pid[2 * i2] = px;     sign[2 * i2] = -1.0;    offset[2 * i2] = 1.0;
                pid[2 * i2 + 1] = py; sign[2 * i2 + 1] = -1.0; offset[2 * i2 + 1] = 1.0;
                pid[2 * i3] = py;     sign[2 * i3] = 1.0;     offset[2 * i3] = 0.0;
                pid[2 * i3 + 1] = px; sign[2 * i3 + 1] = -1.0; offset[2 * i3 + 1] = 1.0;
            }
        } else if (mode == SymMode::RX) {
            int pairs = n / 2;
            int extra = n % 2;
            V = 2 * pairs + extra;
            for (int i = 0; i < pairs; ++i) {
                int px = 2 * i, py = 2 * i + 1;
                int a = 2 * i, b = 2 * i + 1;
                pid[2 * a] = px;     sign[2 * a] = 1.0;     offset[2 * a] = 0.0;
                pid[2 * a + 1] = py; sign[2 * a + 1] = 1.0; offset[2 * a + 1] = 0.0;
                pid[2 * b] = px;     sign[2 * b] = -1.0;    offset[2 * b] = 1.0;
                pid[2 * b + 1] = py; sign[2 * b + 1] = 1.0; offset[2 * b + 1] = 0.0;
            }
            if (extra) {
                int idx = n - 1;
                pid[2 * idx] = -1;              sign[2 * idx] = 0.0;     offset[2 * idx] = 0.5;
                pid[2 * idx + 1] = 2 * pairs;   sign[2 * idx + 1] = 1.0; offset[2 * idx + 1] = 0.0;
            }
        } else if (mode == SymMode::RD) {
            int pairs = n / 2;
            int extra = n % 2;
            V = 2 * pairs + extra;
            for (int i = 0; i < pairs; ++i) {
                int px = 2 * i, py = 2 * i + 1;
                int a = 2 * i, b = 2 * i + 1;
                pid[2 * a] = px;     sign[2 * a] = 1.0;     offset[2 * a] = 0.0;
                pid[2 * a + 1] = py; sign[2 * a + 1] = 1.0; offset[2 * a + 1] = 0.0;
                pid[2 * b] = py;     sign[2 * b] = 1.0;     offset[2 * b] = 0.0;
                pid[2 * b + 1] = px; sign[2 * b + 1] = 1.0; offset[2 * b + 1] = 0.0;
            }
            if (extra) {
                int idx = n - 1;
                pid[2 * idx] = 2 * pairs;     sign[2 * idx] = 1.0;     offset[2 * idx] = 0.0;
                pid[2 * idx + 1] = 2 * pairs; sign[2 * idx + 1] = 1.0; offset[2 * idx + 1] = 0.0;
            }
        } else if (mode == SymMode::D2) {
            int q = n / 4;
            V = 2 * q;
            for (int i = 0; i < q; ++i) {
                int px = 2 * i, py = 2 * i + 1;
                int i0 = 4 * i, i1 = 4 * i + 1, i2 = 4 * i + 2, i3 = 4 * i + 3;
                pid[2 * i0] = px;     sign[2 * i0] = 1.0;      offset[2 * i0] = 0.0;
                pid[2 * i0 + 1] = py; sign[2 * i0 + 1] = 1.0;  offset[2 * i0 + 1] = 0.0;
                pid[2 * i1] = px;     sign[2 * i1] = -1.0;     offset[2 * i1] = 1.0;
                pid[2 * i1 + 1] = py; sign[2 * i1 + 1] = 1.0;  offset[2 * i1 + 1] = 0.0;
                pid[2 * i2] = px;     sign[2 * i2] = 1.0;      offset[2 * i2] = 0.0;
                pid[2 * i2 + 1] = py; sign[2 * i2 + 1] = -1.0; offset[2 * i2 + 1] = 1.0;
                pid[2 * i3] = px;     sign[2 * i3] = -1.0;     offset[2 * i3] = 1.0;
                pid[2 * i3 + 1] = py; sign[2 * i3 + 1] = -1.0; offset[2 * i3 + 1] = 1.0;
            }
        }
    }

    Config expand(const double* params) const {
        Config cfg;
        cfg.n = n;
        for (int i = 0; i < n; ++i) {
            int px = pid[2 * i], py = pid[2 * i + 1];
            double vx = offset[2 * i] + (px >= 0 ? sign[2 * i] * params[px] : 0.0);
            double vy = offset[2 * i + 1] + (py >= 0 ? sign[2 * i + 1] * params[py] : 0.0);
            cfg.p[i] = {std::clamp(vx, 0.0, 1.0), std::clamp(vy, 0.0, 1.0)};
        }
        return cfg;
    }

    void extract(const Config& cfg, double* params) const {
        std::fill(params, params + V, 0.0);
        int cnt[2 * MAX_N] = {};
        for (int i = 0; i < n; ++i) {
            int px = pid[2 * i], py = pid[2 * i + 1];
            if (px >= 0) {
                params[px] += (cfg.p[i].x - offset[2 * i]) * sign[2 * i];
                cnt[px]++;
            }
            if (py >= 0) {
                params[py] += (cfg.p[i].y - offset[2 * i + 1]) * sign[2 * i + 1];
                cnt[py]++;
            }
        }
        for (int k = 0; k < V; ++k) {
            if (cnt[k] > 0) params[k] = std::clamp(params[k] / cnt[k], 0.0, 1.0);
        }
    }

    void reduce_grad(const double* gfull, double* gred) const {
        std::fill(gred, gred + V, 0.0);
        for (int k = 0; k < 2 * n; ++k) {
            if (pid[k] >= 0) gred[pid[k]] += sign[k] * gfull[k];
        }
    }
};

// ============================================================================
// Adaptive Trust-Region Sequential Linear Programming (TR-SLP)
// ============================================================================
double tr_slp(Config& cfg, const TriTable& tt, MinimaxLPSolver& lp,
              const SymMap& sym, int max_iters = 85, double init_rho = 0.03,
              double min_rho = 1e-11, int active_k = 72) {
    double params[2 * MAX_N];
    sym.extract(cfg, params);
    cfg = sym.expand(params);

    double cur_min = eval_min_det(cfg, tt);
    double rho = init_rho;
    int K_max = std::min(active_k, std::min(tt.m, MinimaxLPSolver::MAX_ROWS));

    double dets[MAX_TRI]{};
    int order[MAX_TRI]{};
    double r[MinimaxLPSolver::MAX_ROWS];
    double G[MinimaxLPSolver::MAX_ROWS * 2 * MAX_N];
    double lb[2 * MAX_N], ub[2 * MAX_N], d[2 * MAX_N];
    double gfull[2 * MAX_N];

    for (int it = 0; it < max_iters && rho >= min_rho; ++it) {
        int K = (rho > 0.004) ? std::min(48, K_max) : K_max;
        for (int t = 0; t < tt.m; ++t) {
            const auto& tr = tt.tris[t];
            dets[t] = tri_det(cfg.p[tr.i], cfg.p[tr.j], cfg.p[tr.k]);
            order[t] = t;
        }
        std::nth_element(order, order + K, order + tt.m, [&](int a, int b) {
            return std::fabs(dets[a]) < std::fabs(dets[b]);
        });
        std::sort(order, order + K, [&](int a, int b) {
            return std::fabs(dets[a]) < std::fabs(dets[b]);
        });
        cur_min = std::fabs(dets[order[0]]);

        for (int row = 0; row < K; ++row) {
            int t = order[row];
            const auto& tr = tt.tris[t];
            double dt = dets[t];
            double s = (dt >= 0.0) ? 1.0 : -1.0;
            r[row] = std::fabs(dt) - cur_min;

            std::memset(gfull, 0, sizeof(double) * 2 * cfg.n);
            const Pt& pi = cfg.p[tr.i];
            const Pt& pj = cfg.p[tr.j];
            const Pt& pk = cfg.p[tr.k];
            gfull[2 * tr.i]     = s * (pj.y - pk.y);
            gfull[2 * tr.i + 1] = s * (pk.x - pj.x);
            gfull[2 * tr.j]     = s * (pk.y - pi.y);
            gfull[2 * tr.j + 1] = s * (pi.x - pk.x);
            gfull[2 * tr.k]     = s * (pi.y - pj.y);
            gfull[2 * tr.k + 1] = s * (pj.x - pi.x);

            sym.reduce_grad(gfull, G + row * sym.V);
        }

        for (int j = 0; j < sym.V; ++j) {
            lb[j] = std::max(-rho, -params[j]);
            ub[j] = std::min(rho, 1.0 - params[j]);
        }

        double tau_pred = lp.solve(K, sym.V, r, G, lb, ub, 6.0 * rho + 1e-6, d, 380);
        if (tau_pred < 1e-15) {
            if (rho <= 1e-9) break;
            rho *= 0.4;
            continue;
        }

        double cand_params[2 * MAX_N];
        for (int j = 0; j < sym.V; ++j) cand_params[j] = std::clamp(params[j] + d[j], 0.0, 1.0);
        Config cand = sym.expand(cand_params);
        double new_min = eval_min_det(cand, tt);
        double actual = new_min - cur_min;

        if (actual > 0.0) {
            std::memcpy(params, cand_params, sizeof(double) * sym.V);
            cfg = cand;
            cur_min = new_min;
            double ratio = actual / std::max(tau_pred, 1e-16);
            if (ratio > 0.70)
                rho = std::min(rho * 1.45, 0.15);
            else if (ratio < 0.20)
                rho *= 0.6;
        } else {
            for (int j = 0; j < sym.V; ++j) cand_params[j] = std::clamp(params[j] + 0.5 * d[j], 0.0, 1.0);
            Config cand2 = sym.expand(cand_params);
            double new_min2 = eval_min_det(cand2, tt);
            if (new_min2 > cur_min) {
                std::memcpy(params, cand_params, sizeof(double) * sym.V);
                cfg = cand2;
                cur_min = new_min2;
                rho *= 0.55;
            } else {
                rho *= 0.45;
            }
        }
    }
    return 0.5 * cur_min;
}

// ============================================================================
// Smooth Soft-Min Continuation
// ============================================================================
static double smooth_obj_and_grad(const Config& cfg, const TriTable& tt,
                                  double beta, double eps, double* gfull) {
    double dets[MAX_TRI];
    double a[MAX_TRI];
    double min_a = 1e30;
    for (int t = 0; t < tt.m; ++t) {
        const auto& tr = tt.tris[t];
        double d = tri_det(cfg.p[tr.i], cfg.p[tr.j], cfg.p[tr.k]);
        dets[t] = d;
        double at = std::sqrt(d * d + eps * eps);
        a[t] = at;
        if (at < min_a) min_a = at;
    }
    double sum_w = 0.0;
    double w[MAX_TRI];
    for (int t = 0; t < tt.m; ++t) {
        double e = std::exp(-beta * (a[t] - min_a));
        w[t] = e;
        sum_w += e;
    }
    double inv_sum = 1.0 / sum_w;
    std::memset(gfull, 0, sizeof(double) * 2 * cfg.n);
    for (int t = 0; t < tt.m; ++t) {
        double wt = w[t] * inv_sum;
        if (wt < 1e-14) continue;
        double coeff = wt * (dets[t] / a[t]);
        const auto& tr = tt.tris[t];
        const Pt& pi = cfg.p[tr.i];
        const Pt& pj = cfg.p[tr.j];
        const Pt& pk = cfg.p[tr.k];
        gfull[2 * tr.i]     += coeff * (pj.y - pk.y);
        gfull[2 * tr.i + 1] += coeff * (pk.x - pj.x);
        gfull[2 * tr.j]     += coeff * (pk.y - pi.y);
        gfull[2 * tr.j + 1] += coeff * (pi.x - pk.x);
        gfull[2 * tr.k]     += coeff * (pi.y - pj.y);
        gfull[2 * tr.k + 1] += coeff * (pj.x - pi.x);
    }
    return min_a - std::log(sum_w) / beta;
}

void smooth_continue_square(Config& cfg, const TriTable& tt, const SymMap& sym,
                            int start_stage = 0, int end_stage = 4) {
    static constexpr double BETAS[5] = {25.0, 80.0, 240.0, 750.0, 2000.0};
    static constexpr double EPSS[5]  = {0.014, 0.005, 0.0015, 0.0004, 0.0001};
    static constexpr int ITERS[5]    = {45, 50, 55, 60, 50};

    double x[2 * MAX_N], x_new[2 * MAX_N], g[2 * MAX_N], g_new[2 * MAX_N], gfull[2 * MAX_N];
    sym.extract(cfg, x);
    int V = sym.V;

    for (int st = start_stage; st < std::min(end_stage, 5); ++st) {
        double beta = BETAS[st];
        double eps = EPSS[st];
        cfg = sym.expand(x);
        double f = smooth_obj_and_grad(cfg, tt, beta, eps, gfull);
        sym.reduce_grad(gfull, g);

        double step = 0.25;
        double f_hist[6];
        for (double& fh : f_hist) fh = f;

        for (int it = 0; it < ITERS[st]; ++it) {
            double f_ref = *std::min_element(f_hist, f_hist + 6);
            double alpha = step;
            bool ok = false;
            double f_cand = f;
            for (int ls = 0; ls < 12; ++ls) {
                double dg = 0.0;
                for (int j = 0; j < V; ++j) {
                    x_new[j] = std::clamp(x[j] + alpha * g[j], 0.0, 1.0);
                    dg += g[j] * (x_new[j] - x[j]);
                }
                if (dg <= 1e-16) break;
                Config c_new = sym.expand(x_new);
                f_cand = smooth_obj_and_grad(c_new, tt, beta, eps, gfull);
                if (f_cand >= f_ref + 1e-4 * dg) {
                    ok = true;
                    break;
                }
                alpha *= 0.45;
            }
            if (!ok) break;

            sym.reduce_grad(gfull, g_new);
            double ss = 0.0, sy = 0.0;
            for (int j = 0; j < V; ++j) {
                double dx = x_new[j] - x[j];
                double dy = g[j] - g_new[j];
                ss += dx * dx;
                sy += dx * dy;
            }
            std::memcpy(x, x_new, sizeof(double) * V);
            std::memcpy(g, g_new, sizeof(double) * V);
            f = f_cand;
            f_hist[it % 6] = f;
            if (ss < 1e-16) break;
            step = (sy > 1e-15) ? std::clamp(ss / sy, 1e-4, 2.0) : std::min(step * 1.5, 1.0);
        }
    }
    cfg = sym.expand(x);
}

Config smooth_continue_disk(int n, int sym_k, RNG& rng, const TriTable& tt) {
    int orbits = n / sym_k;
    int has_center = n % sym_k;
    int V = 2 * orbits;
    double x[2 * MAX_N], x_new[2 * MAX_N], g[2 * MAX_N], g_new[2 * MAX_N], gfull[2 * MAX_N];

    for (int o = 0; o < orbits; ++o) {
        double r = std::sqrt(rng.uniform(0.05, 0.98));
        double th = rng.uniform(0.0, 6.28318530717958647692 / sym_k);
        x[2 * o] = r * std::cos(th);
        x[2 * o + 1] = r * std::sin(th);
    }

    double cs[8], sn[8];
    for (int s = 0; s < sym_k; ++s) {
        double ang = 6.28318530717958647692 * s / sym_k;
        cs[s] = std::cos(ang);
        sn[s] = std::sin(ang);
    }

    auto expand_disk = [&](const double* v) {
        Config cfg;
        cfg.n = n;
        int idx = 0;
        for (int o = 0; o < orbits; ++o) {
            double ux = v[2 * o], uy = v[2 * o + 1];
            for (int s = 0; s < sym_k; ++s) {
                cfg.p[idx++] = {ux * cs[s] - uy * sn[s], ux * sn[s] + uy * cs[s]};
            }
        }
        if (has_center) cfg.p[idx++] = {0.0, 0.0};
        return cfg;
    };

    auto project_disk = [&](double* v) {
        for (int o = 0; o < orbits; ++o) {
            double r = std::hypot(v[2 * o], v[2 * o + 1]);
            if (r > 1.0) {
                v[2 * o] /= r;
                v[2 * o + 1] /= r;
            }
        }
    };

    auto reduce_disk = [&](const double* gf, double* gr) {
        std::fill(gr, gr + V, 0.0);
        int idx = 0;
        for (int o = 0; o < orbits; ++o) {
            for (int s = 0; s < sym_k; ++s) {
                double gx = gf[2 * idx], gy = gf[2 * idx + 1];
                gr[2 * o]     += gx * cs[s] + gy * sn[s];
                gr[2 * o + 1] += -gx * sn[s] + gy * cs[s];
                idx++;
            }
        }
    };

    static constexpr double BETAS[4] = {10.0, 35.0, 120.0, 380.0};
    static constexpr double EPSS[4]  = {0.04, 0.015, 0.004, 0.001};
    static constexpr int ITERS[4]    = {45, 50, 55, 55};

    for (int st = 0; st < 4; ++st) {
        Config cfg = expand_disk(x);
        double f = smooth_obj_and_grad(cfg, tt, BETAS[st], EPSS[st], gfull);
        reduce_disk(gfull, g);
        double step = 0.25;
        double f_hist[6];
        for (double& fh : f_hist) fh = f;
        for (int it = 0; it < ITERS[st]; ++it) {
            double f_ref = *std::min_element(f_hist, f_hist + 6);
            double alpha = step;
            bool ok = false;
            double f_cand = f;
            for (int ls = 0; ls < 12; ++ls) {
                for (int j = 0; j < V; ++j) x_new[j] = x[j] + alpha * g[j];
                project_disk(x_new);
                double dg = 0.0;
                for (int j = 0; j < V; ++j) dg += g[j] * (x_new[j] - x[j]);
                if (dg <= 1e-16) break;
                Config c_new = expand_disk(x_new);
                f_cand = smooth_obj_and_grad(c_new, tt, BETAS[st], EPSS[st], gfull);
                if (f_cand >= f_ref + 1e-4 * dg) {
                    ok = true;
                    break;
                }
                alpha *= 0.45;
            }
            if (!ok) break;
            reduce_disk(gfull, g_new);
            double ss = 0.0, sy = 0.0;
            for (int j = 0; j < V; ++j) {
                double dx = x_new[j] - x[j];
                double dy = g[j] - g_new[j];
                ss += dx * dx;
                sy += dx * dy;
            }
            std::memcpy(x, x_new, sizeof(double) * V);
            std::memcpy(g, g_new, sizeof(double) * V);
            f = f_cand;
            f_hist[it % 6] = f;
            if (ss < 1e-16) break;
            step = (sy > 1e-15) ? std::clamp(ss / sy, 1e-4, 2.0) : std::min(step * 1.5, 1.0);
        }
    }
    return best_parallelogram_embed(expand_disk(x));
}

// ============================================================================
// Continuous 4D-Hypercube Projection Explorer for n=16
//   Points: e1*(1,0) + e2*(0,1) + e3*(a,b) + e4*(c,d)  for e in {0,1}^4
//   Exact best square score = min_area(P) / min_enclosing_parallelogram_area(P)
// ============================================================================
static Config build_4cube(double a, double b, double c, double d) {
    Config cfg;
    cfg.n = 16;
    int idx = 0;
    for (int e1 = 0; e1 <= 1; ++e1)
        for (int e2 = 0; e2 <= 1; ++e2)
            for (int e3 = 0; e3 <= 1; ++e3)
                for (int e4 = 0; e4 <= 1; ++e4) {
                    cfg.p[idx++] = {e1 + e3 * a + e4 * c, e2 + e3 * b + e4 * d};
                }
    return cfg;
}

static double eval_4cube_score(double a, double b, double c, double d, const TriTable& tt,
                               Config* out_emb = nullptr) {
    // Quick pre-filter: check generator determinants (cannot be near 0)
    if (std::fabs(a) < 1e-3 || std::fabs(b) < 1e-3 || std::fabs(c) < 1e-3 || std::fabs(d) < 1e-3)
        return 0.0;
    double det34 = std::fabs(a * d - b * c);
    if (det34 < 1e-3) return 0.0;
    Config raw = build_4cube(a, b, c, d);
    double B = 1e30;
    Config emb = best_parallelogram_embed(raw, nullptr, 0, &B);
    if (B <= 1e-9 || B > 1e20) return 0.0;
    double sc = eval_area(emb, tt);
    if (out_emb) *out_emb = emb;
    return sc;
}

// ============================================================================
// Exact 2D Cell LP Refinement + Global 1-Point & C2-Pair Relocation
// ============================================================================
struct Line2D {
    double a, b, c;
};

static double refine_point_2d(Pt& pt, const Line2D* lines, int L, MinimaxLPSolver& lp) {
    if (L <= 0) return 0.0;
    double vals[128]{};
    int ord[128]{};
    double r[24], G[24 * 2], lb[2], ub[2], d[2];
    int K = std::min(24, L);
    double rho = 0.03;

    auto eval_pt = [&](double x, double y) {
        double mn = 1e30;
        for (int l = 0; l < L; ++l) {
            double v = std::fabs(lines[l].a * x + lines[l].b * y + lines[l].c);
            if (v < mn) mn = v;
        }
        return mn;
    };

    double cur = eval_pt(pt.x, pt.y);
    for (int it = 0; it < 18 && rho >= 1e-9; ++it) {
        for (int l = 0; l < L; ++l) {
            vals[l] = lines[l].a * pt.x + lines[l].b * pt.y + lines[l].c;
            ord[l] = l;
        }
        std::nth_element(ord, ord + K, ord + L, [&](int i, int j) {
            return std::fabs(vals[i]) < std::fabs(vals[j]);
        });
        std::sort(ord, ord + K, [&](int i, int j) {
            return std::fabs(vals[i]) < std::fabs(vals[j]);
        });
        cur = std::fabs(vals[ord[0]]);
        for (int row = 0; row < K; ++row) {
            int l = ord[row];
            double s = (vals[l] >= 0.0) ? 1.0 : -1.0;
            r[row] = std::fabs(vals[l]) - cur;
            G[2 * row]     = s * lines[l].a;
            G[2 * row + 1] = s * lines[l].b;
        }
        lb[0] = std::max(-rho, -pt.x);
        ub[0] = std::min(rho, 1.0 - pt.x);
        lb[1] = std::max(-rho, -pt.y);
        ub[1] = std::min(rho, 1.0 - pt.y);

        double tau = lp.solve(K, 2, r, G, lb, ub, 4.0 * rho + 1e-6, d, 100);
        if (tau < 1e-13) break;
        double nx = std::clamp(pt.x + d[0], 0.0, 1.0);
        double ny = std::clamp(pt.y + d[1], 0.0, 1.0);
        double nv = eval_pt(nx, ny);
        if (nv > cur) {
            pt.x = nx;
            pt.y = ny;
            cur = nv;
            rho = std::min(rho * 1.4, 0.12);
        } else {
            rho *= 0.45;
        }
    }
    return cur;
}

struct RelocCand {
    double score;
    Pt pt;
};

std::vector<RelocCand> find_best_placements(const Pt* pts, int m, MinimaxLPSolver& lp,
                                            int top_r = 6, int grid_n = 48,
                                            const Pt* avoid = nullptr, double avoid_dist = 0.0) {
    Line2D lines[128];
    int L = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            lines[L++] = {pts[i].y - pts[j].y, pts[j].x - pts[i].x,
                          pts[i].x * pts[j].y - pts[i].y * pts[j].x};

    int G = grid_n;
    std::vector<RelocCand> raw;
    raw.reserve(G * G / 2);
    double inv = 1.0 / (G - 1);
    for (int gx = 0; gx < G; ++gx) {
        double x = gx * inv;
        for (int gy = 0; gy < G; ++gy) {
            double y = gy * inv;
            if (avoid && std::hypot(x - avoid->x, y - avoid->y) < avoid_dist) continue;
            double mn = 1e30;
            for (int l = 0; l < L; ++l) {
                double v = std::fabs(lines[l].a * x + lines[l].b * y + lines[l].c);
                if (v < mn) {
                    mn = v;
                    if (mn < 0.005) break;
                }
            }
            if (mn >= 0.005) raw.push_back({mn, {x, y}});
        }
    }
    if (raw.size() < static_cast<size_t>(top_r)) {
        raw.clear();
        for (int gx = 0; gx < G; gx += 2) {
            double x = gx * inv;
            for (int gy = 0; gy < G; gy += 2) {
                double y = gy * inv;
                double mn = 1e30;
                for (int l = 0; l < L; ++l) {
                    double v = std::fabs(lines[l].a * x + lines[l].b * y + lines[l].c);
                    if (v < mn) mn = v;
                }
                raw.push_back({mn, {x, y}});
            }
        }
    }
    std::sort(raw.begin(), raw.end(), [](const RelocCand& a, const RelocCand& b) {
        return a.score > b.score;
    });

    std::vector<RelocCand> out;
    for (const auto& rc : raw) {
        bool close = false;
        for (const auto& ex : out) {
            if (std::hypot(rc.pt.x - ex.pt.x, rc.pt.y - ex.pt.y) < 0.055) {
                close = true;
                break;
            }
        }
        if (close) continue;
        Pt p = rc.pt;
        double sc = refine_point_2d(p, lines, L, lp);
        bool dup = false;
        for (const auto& ex : out) {
            if (std::hypot(p.x - ex.pt.x, p.y - ex.pt.y) < 0.03) {
                dup = true;
                break;
            }
        }
        if (!dup) out.push_back({sc, p});
        if (static_cast<int>(out.size()) >= top_r) break;
    }
    std::sort(out.begin(), out.end(), [](const RelocCand& a, const RelocCand& b) {
        return a.score > b.score;
    });
    return out;
}

std::vector<RelocCand> find_best_c2_pair(const Config& cfg, int pair_idx, int top_r = 6, int grid_n = 48) {
    Pt rem[14];
    int m = 0;
    for (int i = 0; i < 8; ++i) {
        if (i == pair_idx) continue;
        rem[m++] = cfg.p[i];
        rem[m++] = cfg.p[i + 8];
    }
    Line2D lines[91];
    int L = 0;
    for (int i = 0; i < m; ++i)
        for (int j = i + 1; j < m; ++j)
            lines[L++] = {rem[i].y - rem[j].y, rem[j].x - rem[i].x,
                          rem[i].x * rem[j].y - rem[i].y * rem[j].x};

    std::vector<RelocCand> raw;
    double inv_x = 1.0 / (grid_n - 1);
    double inv_y = 0.5 / (grid_n / 2);
    for (int gx = 0; gx < grid_n; ++gx) {
        double x = gx * inv_x;
        for (int gy = 0; gy <= grid_n / 2; ++gy) {
            double y = gy * inv_y;
            double x2 = 1.0 - x, y2 = 1.0 - y;
            double dx = x2 - x, dy = y2 - y;
            double mn = 1e30;
            for (int i = 0; i < m; ++i) {
                double d = std::fabs(dx * (rem[i].y - y) - dy * (rem[i].x - x));
                if (d < mn) {
                    mn = d;
                    if (mn < 0.008) break;
                }
            }
            if (mn < 0.008) continue;
            for (int l = 0; l < L; ++l) {
                double d = std::fabs(lines[l].a * x + lines[l].b * y + lines[l].c);
                if (d < mn) {
                    mn = d;
                    if (mn < 0.008) break;
                }
            }
            if (mn >= 0.008) raw.push_back({mn, {x, y}});
        }
    }
    std::sort(raw.begin(), raw.end(), [](const RelocCand& a, const RelocCand& b) {
        return a.score > b.score;
    });
    std::vector<RelocCand> out;
    for (const auto& rc : raw) {
        bool close = false;
        for (const auto& ex : out) {
            double d1 = std::hypot(rc.pt.x - ex.pt.x, rc.pt.y - ex.pt.y);
            double d2 = std::hypot((1.0 - rc.pt.x) - ex.pt.x, (1.0 - rc.pt.y) - ex.pt.y);
            if (std::min(d1, d2) < 0.06) {
                close = true;
                break;
            }
        }
        if (!close) out.push_back(rc);
        if (static_cast<int>(out.size()) >= top_r) break;
    }
    return out;
}

// ============================================================================
// Exact Hungarian Algorithm (n <= 16) for D4-Aligned Crossover & Deduplication
// ============================================================================
static double hungarian_min_cost(int n, const double cost[MAX_N][MAX_N], int* match_out) {
    double u[MAX_N + 1]{}, v[MAX_N + 1]{};
    int p[MAX_N + 1]{}, way[MAX_N + 1]{};
    for (int i = 1; i <= n; ++i) {
        p[0] = i;
        int j0 = 0;
        double minv[MAX_N + 1];
        bool used[MAX_N + 1]{};
        for (int j = 0; j <= n; ++j) minv[j] = 1e30;
        do {
            used[j0] = true;
            int i0 = p[j0], j1 = 0;
            double delta = 1e30;
            for (int j = 1; j <= n; ++j) {
                if (!used[j]) {
                    double cur = cost[i0 - 1][j - 1] - u[i0] - v[j];
                    if (cur < minv[j]) {
                        minv[j] = cur;
                        way[j] = j0;
                    }
                    if (minv[j] < delta) {
                        delta = minv[j];
                        j1 = j;
                    }
                }
            }
            for (int j = 0; j <= n; ++j) {
                if (used[j]) {
                    u[p[j]] += delta;
                    v[j] -= delta;
                } else {
                    minv[j] -= delta;
                }
            }
            j0 = j1;
        } while (p[j0] != 0);
        do {
            int j1 = way[j0];
            p[j0] = p[j1];
            j0 = j1;
        } while (j0);
    }
    double total = 0.0;
    for (int j = 1; j <= n; ++j) {
        int i = p[j] - 1;
        match_out[i] = j - 1;
        total += cost[i][j - 1];
    }
    return total;
}

static Config align_d4(const Config& ref, const Config& src, double* out_rms = nullptr) {
    int n = ref.n;
    double best_sum = 1e30;
    Config best_cfg = src;
    for (int sw = 0; sw < 2; ++sw) {
        for (int fx = 0; fx < 2; ++fx) {
            for (int fy = 0; fy < 2; ++fy) {
                Config t = src;
                for (int i = 0; i < n; ++i) {
                    double x = sw ? src.p[i].y : src.p[i].x;
                    double y = sw ? src.p[i].x : src.p[i].y;
                    if (fx) x = 1.0 - x;
                    if (fy) y = 1.0 - y;
                    t.p[i] = {x, y};
                }
                double cost[MAX_N][MAX_N];
                for (int i = 0; i < n; ++i)
                    for (int j = 0; j < n; ++j) {
                        double dx = ref.p[i].x - t.p[j].x;
                        double dy = ref.p[i].y - t.p[j].y;
                        cost[i][j] = dx * dx + dy * dy;
                    }
                int match[MAX_N];
                double s = hungarian_min_cost(n, cost, match);
                if (s < best_sum) {
                    best_sum = s;
                    for (int i = 0; i < n; ++i) best_cfg.p[i] = t.p[match[i]];
                }
            }
        }
    }
    if (out_rms) *out_rms = std::sqrt(best_sum / n);
    return best_cfg;
}

// ============================================================================
// Perturbation / Move Operators
// ============================================================================
Config random_config(RNG& rng, const SymMap& sym) {
    double params[2 * MAX_N];
    for (int j = 0; j < sym.V; ++j) params[j] = rng.uniform(0.0, 1.0);
    return sym.expand(params);
}

int pick_stressed_point(const Config& cfg, const TriTable& tt, RNG& rng, double tol = 0.002) {
    double md = eval_min_det(cfg, tt);
    int w[MAX_N] = {};
    int tot = 0;
    for (int t = 0; t < tt.m; ++t) {
        const auto& tr = tt.tris[t];
        double d = std::fabs(tri_det(cfg.p[tr.i], cfg.p[tr.j], cfg.p[tr.k]));
        if (d <= md + tol) {
            w[tr.i]++;
            w[tr.j]++;
            w[tr.k]++;
            tot += 3;
        }
    }
    if (tot == 0) return rng.randint(cfg.n);
    int r = rng.randint(tot);
    for (int i = 0; i < cfg.n; ++i) {
        r -= w[i];
        if (r < 0) return i;
    }
    return cfg.n - 1;
}

void kick_cross_line(Config& cfg, const TriTable& tt, RNG& rng, int num_flips = 1) {
    double dets[MAX_TRI]{};
    int ord[MAX_TRI]{};
    for (int f = 0; f < num_flips; ++f) {
        for (int t = 0; t < tt.m; ++t) {
            const auto& tr = tt.tris[t];
            dets[t] = std::fabs(tri_det(cfg.p[tr.i], cfg.p[tr.j], cfg.p[tr.k]));
            ord[t] = t;
        }
        int K = std::min(48, tt.m);
        std::nth_element(ord, ord + K, ord + tt.m, [&](int a, int b) { return dets[a] < dets[b]; });
        int t = ord[rng.randint(K)];
        const auto& tr = tt.tris[t];
        int ids[3] = {tr.i, tr.j, tr.k};
        int perm = rng.randint(3);
        int i = ids[perm], j = ids[(perm + 1) % 3], k = ids[(perm + 2) % 3];
        double ex = cfg.p[k].x - cfg.p[j].x, ey = cfg.p[k].y - cfg.p[j].y;
        double e2 = ex * ex + ey * ey;
        if (e2 < 1e-12) continue;
        double proj = ((cfg.p[i].x - cfg.p[j].x) * ex + (cfg.p[i].y - cfg.p[j].y) * ey) / e2;
        double fx = cfg.p[j].x + proj * ex, fy = cfg.p[j].y + proj * ey;
        double mult = rng.uniform(0.3, 1.5);
        cfg.p[i].x = std::clamp(fx + mult * (fx - cfg.p[i].x), 0.0, 1.0);
        cfg.p[i].y = std::clamp(fy + mult * (fy - cfg.p[i].y), 0.0, 1.0);
    }
}

// ============================================================================
// I/O Helpers
// ============================================================================
bool load_points_json(const std::string& path, Config& cfg) {
    std::ifstream in(path);
    if (!in) return false;
    std::string s((std::istreambuf_iterator<char>(in)), std::istreambuf_iterator<char>());
    auto pos = s.find("\"points\"");
    if (pos == std::string::npos) return false;
    pos = s.find('[', pos);
    if (pos == std::string::npos) return false;
    std::vector<Pt> pts;
    size_t i = pos + 1;
    while (i < s.size()) {
        while (i < s.size() && s[i] != '[' && s[i] != ']') ++i;
        if (i >= s.size() || s[i] == ']') break;
        ++i;
        char* end1 = nullptr;
        double x = std::strtod(s.c_str() + i, &end1);
        i = static_cast<size_t>(end1 - s.c_str());
        while (i < s.size() && s[i] != ',') ++i;
        if (i < s.size()) ++i;
        char* end2 = nullptr;
        double y = std::strtod(s.c_str() + i, &end2);
        i = static_cast<size_t>(end2 - s.c_str());
        while (i < s.size() && s[i] != ']') ++i;
        if (i < s.size()) ++i;
        pts.push_back({x, y});
    }
    if (pts.empty() || static_cast<int>(pts.size()) > MAX_N) return false;
    cfg.n = static_cast<int>(pts.size());
    for (int k = 0; k < cfg.n; ++k) cfg.p[k] = pts[k];
    return true;
}

void save_config_json(const std::string& path, const Config& cfg, double area,
                      const std::string& tag, uint64_t seed) {
    std::ofstream out(path);
    out << std::setprecision(17);
    out << "{\n";
    out << "  \"n\": " << cfg.n << ",\n";
    out << "  \"area_float\": " << area << ",\n";
    out << "  \"source\": \"" << tag << "\",\n";
    out << "  \"seed\": " << seed << ",\n";
    out << "  \"points\": [\n";
    for (int i = 0; i < cfg.n; ++i) {
        out << "    [" << cfg.p[i].x << ", " << cfg.p[i].y << "]"
            << (i + 1 < cfg.n ? "," : "") << "\n";
    }
    out << "  ]\n}\n";
}

// ============================================================================
// Self-Test
// ============================================================================
int run_selftest(const std::string& seed15_path, const std::string& seed16_path) {
    MinimaxLPSolver lp;
    Config c15, c16;
    if (load_points_json(seed15_path, c15)) {
        TriTable tt15;
        tt15.init(15);
        double a15 = eval_area(c15, tt15);
        Config emb15 = best_parallelogram_embed(c15);
        std::printf("TEST_N15 area=%.17f emb_area=%.17f\n", a15, eval_area(emb15, tt15));
    }
    if (load_points_json(seed16_path, c16)) {
        TriTable tt16;
        tt16.init(16);
        double a16 = eval_area(c16, tt16);
        Config emb16 = best_parallelogram_embed(c16);
        std::printf("TEST_N16 area=%.17f emb_area=%.17f target_7_341=%.17f\n",
                    a16, eval_area(emb16, tt16), 7.0 / 341.0);
    }
    RNG rng(42);
    int m = 48, V = 30;
    double r[48], G[48 * 30], lb[30], ub[30], d[30];
    for (int i = 0; i < m; ++i) {
        r[i] = (i < 5) ? 0.0 : rng.uniform(0.0, 0.01);
        for (int j = 0; j < V; ++j) G[i * V + j] = rng.uniform(-1.0, 1.0);
    }
    for (int j = 0; j < V; ++j) {
        lb[j] = (j % 7 == 0) ? 0.0 : -0.02;
        ub[j] = (j % 11 == 0) ? 0.0 : 0.02;
    }
    double tau = lp.solve(m, V, r, G, lb, ub, 1.0, d, 400);
    std::printf("TEST_LP tau=%.15f\n", tau);
    return 0;
}

// ============================================================================
// Main Multi-Walker Basin-Hopping Search Engine
// ============================================================================
struct PoolEntry {
    double area = 0.0;
    Config cfg{};
    std::string origin = "none";
};

static bool is_same_basin(const Config& a, const Config& b, double a_area, double b_area) {
    if (std::fabs(a_area - b_area) > 4e-5) return false;
    double rms = 0.0;
    align_d4(a, b, &rms);
    return rms < 0.012;
}

struct SearchStats {
    int cube4_evals = 0;
    int smooth_runs = 0;
    int slp_runs = 0;
    int reloc1_runs = 0;
    int reloc2_runs = 0;
    int c2_reloc_runs = 0;
    int crossover_runs = 0;
    int grow_runs = 0;
    int para_jumps = 0;
    int rrt_steps = 0;
    int rrt_accepts = 0;
};

struct Walker {
    Config cfg;
    double area = 0.0;
    double best_area = 0.0;
    double delta_accept = 0.0010;
    int stale_steps = 0;
    bool is_c2 = false;
    std::string tag;
};

void run_search(int n, double seconds_budget, uint64_t seed,
                const std::string& out_dir,
                const std::string& seed15_path,
                const std::string& seed16_path) {
    using Clock = std::chrono::steady_clock;
    auto t0 = Clock::now();
    auto elapsed = [&]() {
        return std::chrono::duration<double>(Clock::now() - t0).count();
    };

    RNG rng(seed);
    TriTable tt;
    tt.init(n);
    MinimaxLPSolver lp;

    SymMap sym_none, sym_c2, sym_c4, sym_rx, sym_rd, sym_d2;
    sym_none.init(SymMode::NONE, n);
    if (n % 2 == 0) sym_c2.init(SymMode::C2, n);
    if (n % 4 == 0) sym_c4.init(SymMode::C4, n);
    if (n % 4 == 0) sym_d2.init(SymMode::D2, n);
    sym_rx.init(SymMode::RX, n);
    sym_rd.init(SymMode::RD, n);

    double target = (n == 16) ? (7.0 / 341.0) : 0.02121054100549062830;
    Config known_ref;
    bool has_ref = false;
    if (n == 16 && !seed16_path.empty()) has_ref = load_points_json(seed16_path, known_ref);
    if (n == 15 && !seed15_path.empty()) has_ref = load_points_json(seed15_path, known_ref);
    double ref_area = has_ref ? eval_area(known_ref, tt) : 0.0;

    std::vector<PoolEntry> elite;
    std::vector<PoolEntry> c2_elite;
    constexpr int MAX_ELITE = 32;
    constexpr int MAX_C2_ELITE = 16;

    PoolEntry best_overall{0.0, {}, "none"};
    PoolEntry best_distinct{0.0, {}, "none"};
    SearchStats stats;

    auto try_submit = [&](const Config& c_in, const std::string& origin, bool also_c2 = false) -> double {
        Config c = c_in;
        clamp_square(c);
        double a = eval_area(c, tt);
        if (a <= 0.0) return 0.0;

        if (!also_c2) {
            Config emb = best_parallelogram_embed(c);
            double a_emb = eval_area(emb, tt);
            if (a_emb > a + 1e-11) {
                c = emb;
                a = a_emb;
                double a2 = tr_slp(c, tt, lp, sym_none, 35, 0.015, 1e-11, 72);
                stats.slp_runs++;
                if (a2 > a) a = a2;
            }
        }

        if (a > best_overall.area + 1e-14) {
            best_overall = {a, c, origin};
            std::printf("[n=%d t=%6.2fs] NEW BEST overall: %.12f (delta vs target %+.3e) via %s\n",
                        n, elapsed(), a, a - target, origin.c_str());
            std::fflush(stdout);
        }
        bool is_ref = has_ref && is_same_basin(c, known_ref, a, ref_area);
        if (!is_ref && a > best_distinct.area + 1e-14) {
            best_distinct = {a, c, origin};
            std::printf("[n=%d t=%6.2fs] NEW BEST distinct: %.12f (delta vs target %+.3e) via %s\n",
                        n, elapsed(), a, a - target, origin.c_str());
            std::fflush(stdout);
        }

        auto insert_pool = [&](std::vector<PoolEntry>& pool, int cap) {
            for (auto& e : pool) {
                if (is_same_basin(c, e.cfg, a, e.area)) {
                    if (a > e.area) {
                        e.area = a;
                        e.cfg = c;
                        e.origin = origin;
                    }
                    return;
                }
            }
            if (static_cast<int>(pool.size()) < cap || a > pool.back().area) {
                pool.push_back({a, c, origin});
                std::sort(pool.begin(), pool.end(),
                          [](const PoolEntry& x, const PoolEntry& y) { return x.area > y.area; });
                if (static_cast<int>(pool.size()) > cap) pool.pop_back();
            }
        };

        insert_pool(elite, MAX_ELITE);
        if (also_c2) insert_pool(c2_elite, MAX_C2_ELITE);
        return a;
    };

    auto deep_polish = [&](Config& c, const SymMap& sym, int slp_iters = 75) -> double {
        double a = tr_slp(c, tt, lp, sym, slp_iters, 0.03, 1e-11, 72);
        stats.slp_runs++;
        return a;
    };

    // Exhaustive greedy 1-point relocation hill-climb (used to harvest peaks of hot neighborhoods!)
    auto greedy_reloc_harvest = [&](Config& c, int max_rounds = 4) -> double {
        double cur = eval_area(c, tt);
        for (int rd = 0; rd < max_rounds; ++rd) {
            bool improved = false;
            int idx_order[MAX_N];
            std::iota(idx_order, idx_order + n, 0);
            for (int k = n - 1; k > 0; --k) std::swap(idx_order[k], idx_order[rng.randint(k + 1)]);
            for (int k = 0; k < std::min(n, 6); ++k) {
                int idx = (k < 3) ? pick_stressed_point(c, tt, rng) : idx_order[k];
                Pt rem[MAX_N];
                int m = 0;
                for (int i = 0; i < n; ++i)
                    if (i != idx) rem[m++] = c.p[i];
                auto cands = find_best_placements(rem, m, lp, 4, 48, &c.p[idx], 0.035);
                stats.reloc1_runs++;
                for (const auto& rc : cands) {
                    Config trial = c;
                    trial.p[idx] = rc.pt;
                    double a = deep_polish(trial, sym_none, 65);
                    if (a > cur + 1e-9) {
                        c = trial;
                        cur = a;
                        improved = true;
                        break;
                    }
                }
            }
            if (!improved) break;
        }
        return cur;
    };

    // ========================================================================
    // STAGE 1 (~25% of budget): Diverse Global Seeding
    // ========================================================================
    double stage1_end = seconds_budget * 0.25;

    // 1A. Continuous 4D-Hypercube Projection Scan (n=16 only!)
    if (n == 16) {
        double cube_end = std::min(stage1_end * 0.35, 6.0);
        struct CubeSeed {
            double sc;
            double a, b, c, d;
        };
        std::vector<CubeSeed> top_cubes;
        while (elapsed() < cube_end) {
            double a = rng.uniform(-6.0, 6.0);
            double b = rng.uniform(-6.0, 6.0);
            double c = rng.uniform(-6.0, 6.0);
            double d = rng.uniform(-6.0, 6.0);
            double sc = eval_4cube_score(a, b, c, d, tt);
            stats.cube4_evals++;
            if (sc > 0.0155) {
                // Quick coordinate pattern polish in 4D parameter space!
                double step = 0.08;
                double v[4] = {a, b, c, d};
                while (step > 1e-4) {
                    bool imp = false;
                    for (int dim = 0; dim < 4; ++dim) {
                        for (int sgn : {-1, 1}) {
                            double old = v[dim];
                            v[dim] = old + sgn * step;
                            double sc2 = eval_4cube_score(v[0], v[1], v[2], v[3], tt);
                            stats.cube4_evals++;
                            if (sc2 > sc + 1e-12) {
                                sc = sc2;
                                imp = true;
                            } else {
                                v[dim] = old;
                            }
                        }
                    }
                    if (!imp) step *= 0.45;
                }
                if (sc > 0.0175) {
                    top_cubes.push_back({sc, v[0], v[1], v[2], v[3]});
                    Config emb;
                    eval_4cube_score(v[0], v[1], v[2], v[3], tt, &emb);
                    // Reorder into C2 pairs: e and (1,1,1,1)-e -> idx and 15-idx!
                    Config c2_ord;
                    c2_ord.n = 16;
                    for (int i = 0; i < 8; ++i) {
                        c2_ord.p[i] = emb.p[i];
                        c2_ord.p[i + 8] = emb.p[15 - i];
                    }
                    deep_polish(c2_ord, sym_c2, 70);
                    try_submit(c2_ord, "cube4_C2", true);
                    Config asym = c2_ord;
                    for (int i = 0; i < 16; ++i) {
                        asym.p[i].x = std::clamp(asym.p[i].x + rng.normal() * 0.004, 0.0, 1.0);
                        asym.p[i].y = std::clamp(asym.p[i].y + rng.normal() * 0.004, 0.0, 1.0);
                    }
                    deep_polish(asym, sym_none, 75);
                    try_submit(asym, "cube4_break");
                }
            }
        }
        std::printf("[n=16 t=%6.2fs] 4-cube scan done: evals=%d hits=%zu best=%.10f\n",
                    elapsed(), stats.cube4_evals, top_cubes.size(), best_overall.area);
        std::fflush(stdout);
    }

    // 1B. Grow n=15 -> n=16 (adding 16th point into Sudermann-Merx n=15)
    if (n == 16 && !seed15_path.empty()) {
        Config s15;
        if (load_points_json(seed15_path, s15) && s15.n == 15) {
            auto cands = find_best_placements(s15.p.data(), 15, lp, 24, 64);
            for (size_t ci = 0; ci < cands.size() && elapsed() < stage1_end; ++ci) {
                Config c;
                c.n = 16;
                for (int i = 0; i < 15; ++i) c.p[i] = s15.p[i];
                c.p[15] = cands[ci].pt;
                Config c1 = c;
                deep_polish(c1, sym_none, 85);
                stats.grow_runs++;
                try_submit(c1, "grow15_direct");

                Config c2 = c;
                smooth_continue_square(c2, tt, sym_none, 1, 4);
                stats.smooth_runs++;
                deep_polish(c2, sym_none, 85);
                try_submit(c2, "grow15_smooth");
            }
        }
    }

    // 1C. Diverse symmetry-seeded & free smooth continuation
    int s1_iter = 0;
    while (elapsed() < stage1_end) {
        s1_iter++;
        int mode = s1_iter % 10;

        if (n == 16 && (mode == 0 || mode == 1 || mode == 2)) {
            Config c = random_config(rng, sym_c2);
            smooth_continue_square(c, tt, sym_c2, 0, 4);
            stats.smooth_runs++;
            double a_c2 = deep_polish(c, sym_c2, 75);
            try_submit(c, "sym_C2", true);
            if (a_c2 > 0.0185) {
                Config brk = c;
                for (int i = 0; i < n; ++i) {
                    brk.p[i].x = std::clamp(brk.p[i].x + rng.normal() * 0.008, 0.0, 1.0);
                    brk.p[i].y = std::clamp(brk.p[i].y + rng.normal() * 0.008, 0.0, 1.0);
                }
                deep_polish(brk, sym_none, 80);
                try_submit(brk, "sym_C2_break");
            }
        } else if (n == 16 && mode == 3) {
            const SymMap& sm = (rng.randint(2) == 0) ? sym_c4 : sym_d2;
            Config c = random_config(rng, sm);
            smooth_continue_square(c, tt, sm, 0, 4);
            stats.smooth_runs++;
            deep_polish(c, sm, 55);
            try_submit(c, sm.mode == SymMode::C4 ? "sym_C4" : "sym_D2", true);
            Config c2 = c;
            for (int i = 0; i < 8; ++i) {
                c2.p[i].x = std::clamp(c2.p[i].x + rng.normal() * 0.015, 0.0, 1.0);
                c2.p[i].y = std::clamp(c2.p[i].y + rng.normal() * 0.015, 0.0, 1.0);
                c2.p[i + 8] = {1.0 - c2.p[i].x, 1.0 - c2.p[i].y};
            }
            deep_polish(c2, sym_c2, 65);
            try_submit(c2, "sym_C4D2_to_C2", true);
        } else if (mode == 4 || mode == 5) {
            const SymMap& sm = (mode == 4) ? sym_rx : sym_rd;
            Config c = random_config(rng, sm);
            smooth_continue_square(c, tt, sm, 0, 4);
            stats.smooth_runs++;
            double a_s = deep_polish(c, sm, 75);
            try_submit(c, mode == 4 ? "sym_RX" : "sym_RD");
            if (a_s > (n == 16 ? 0.0180 : 0.0190)) {
                Config brk = c;
                for (int i = 0; i < n; ++i) {
                    brk.p[i].x = std::clamp(brk.p[i].x + rng.normal() * 0.01, 0.0, 1.0);
                    brk.p[i].y = std::clamp(brk.p[i].y + rng.normal() * 0.01, 0.0, 1.0);
                }
                deep_polish(brk, sym_none, 80);
                try_submit(brk, mode == 4 ? "sym_RX_break" : "sym_RD_break");
            }
        } else if (mode == 6 || mode == 7) {
            int ks15[4] = {1, 3, 5, 1};
            int ks16[4] = {1, 2, 3, 5};
            int sym_k = (n == 15) ? ks15[rng.randint(4)] : ks16[rng.randint(4)];
            Config c = smooth_continue_disk(n, sym_k, rng, tt);
            stats.smooth_runs++;
            deep_polish(c, sym_none, 80);
            try_submit(c, "disk_C" + std::to_string(sym_k));
        } else {
            Config c = random_config(rng, sym_none);
            smooth_continue_square(c, tt, sym_none, 0, 4);
            stats.smooth_runs++;
            deep_polish(c, sym_none, 80);
            try_submit(c, "free_smooth");
        }
    }

    std::printf("[n=%d t=%6.2fs] Stage 1 complete: elite=%zu c2_elite=%zu best=%.10f distinct=%.10f\n",
                n, elapsed(), elite.size(), c2_elite.size(), best_overall.area, best_distinct.area);
    std::fflush(stdout);

    // ========================================================================
    // STAGE 2 (remaining ~75% of budget):
    //   Multi-Walker Record-to-Record Travel (RRT) Basin-Hopping!
    //   6 independent walkers explore multi-step relocation chains across
    //   energy barriers, plus matched crossover & periodic fresh restarts.
    // ========================================================================
    constexpr int NUM_WALKERS = 6;
    std::vector<Walker> walkers(NUM_WALKERS);
    double deltas[NUM_WALKERS] = {0.0005, 0.0009, 0.0014, 0.0020, 0.0012, 0.0018};
    for (int w = 0; w < NUM_WALKERS; ++w) {
        walkers[w].delta_accept = deltas[w];
        if (n == 16 && w == 5 && !c2_elite.empty()) {
            walkers[w].is_c2 = true;
            walkers[w].cfg = c2_elite[0].cfg;
            walkers[w].area = c2_elite[0].area;
            walkers[w].best_area = c2_elite[0].area;
            walkers[w].tag = "rrt_C2";
        } else if (w < static_cast<int>(elite.size())) {
            walkers[w].cfg = elite[w].cfg;
            walkers[w].area = elite[w].area;
            walkers[w].best_area = elite[w].area;
            walkers[w].tag = "rrt_w" + std::to_string(w);
        } else {
            walkers[w].cfg = random_config(rng, sym_none);
            smooth_continue_square(walkers[w].cfg, tt, sym_none, 0, 4);
            walkers[w].area = deep_polish(walkers[w].cfg, sym_none, 75);
            walkers[w].best_area = walkers[w].area;
            walkers[w].tag = "rrt_w" + std::to_string(w);
        }
    }

    int step_cnt = 0;
    double next_log_t = elapsed() + 15.0;
    while (elapsed() < seconds_budget) {
        step_cnt++;
        stats.rrt_steps++;
        int wi = step_cnt % NUM_WALKERS;
        Walker& W = walkers[wi];

        // If walker has been stale for 18 steps, re-seed it from elite or fresh basin or large ruin!
        if (W.stale_steps >= 18) {
            W.stale_steps = 0;
            if (W.is_c2 && !c2_elite.empty()) {
                int ci = rng.randint(std::min(6, static_cast<int>(c2_elite.size())));
                W.cfg = c2_elite[ci].cfg;
                // Destroy 2 C2 pairs!
                for (int k = 0; k < 2; ++k) {
                    int pi = rng.randint(8);
                    double rx = rng.uniform(), ry = rng.uniform();
                    W.cfg.p[pi] = {rx, ry};
                    W.cfg.p[pi + 8] = {1.0 - rx, 1.0 - ry};
                }
                smooth_continue_square(W.cfg, tt, sym_c2, 1, 4);
                stats.smooth_runs++;
                W.area = deep_polish(W.cfg, sym_c2, 75);
                W.best_area = W.area;
                try_submit(W.cfg, "rrt_C2_reseed", true);
            } else if (rng.uniform() < 0.35 && elite.size() >= 2) {
                // Matched D4 crossover between two distinct elite basins + smooth untangling!
                int i1 = rng.randint(std::min(8, static_cast<int>(elite.size())));
                int i2 = rng.randint(std::min(16, static_cast<int>(elite.size())));
                if (i2 == i1) i2 = (i1 + 1) % static_cast<int>(elite.size());
                Config aligned = align_d4(elite[i1].cfg, elite[i2].cfg);
                Config child = elite[i1].cfg;
                double blend = rng.uniform(0.3, 0.7);
                if (rng.randint(2) == 0) {
                    for (int i = 0; i < n; ++i) {
                        child.p[i].x = blend * child.p[i].x + (1.0 - blend) * aligned.p[i].x;
                        child.p[i].y = blend * child.p[i].y + (1.0 - blend) * aligned.p[i].y;
                    }
                } else {
                    // Spatial half-plane splice!
                    bool use_x = rng.randint(2) == 0;
                    double cut = rng.uniform(0.3, 0.7);
                    for (int i = 0; i < n; ++i) {
                        double coord = use_x ? child.p[i].x : child.p[i].y;
                        if (coord > cut) child.p[i] = aligned.p[i];
                    }
                }
                smooth_continue_square(child, tt, sym_none, 1, 4);
                stats.smooth_runs++;
                stats.crossover_runs++;
                double a = deep_polish(child, sym_none, 80);
                try_submit(child, "rrt_crossover");
                W.cfg = child;
                W.area = a;
                W.best_area = a;
            } else if (rng.uniform() < 0.55 && !elite.empty()) {
                // Re-seed from top elite + 4-point ruin (genuine multi-point escape!)
                int ei = rng.randint(std::min(8, static_cast<int>(elite.size())));
                Config c = elite[ei].cfg;
                // Also occasionally start from a 4-point ruin of known_ref (NOT deletion from n>=17)
                if (has_ref && rng.uniform() < 0.25) c = known_ref;
                int ruin_k = 3 + rng.randint(3); // 3..5 points destroyed
                for (int k = 0; k < ruin_k; ++k) {
                    int idx = rng.randint(n);
                    c.p[idx] = {rng.uniform(), rng.uniform()};
                }
                smooth_continue_square(c, tt, sym_none, 1, 4);
                stats.smooth_runs++;
                double a = deep_polish(c, sym_none, 80);
                try_submit(c, "rrt_ruin_reseed");
                W.cfg = c;
                W.area = a;
                W.best_area = a;
            } else {
                // Brand new disk or square restart
                Config c = (rng.randint(2) == 0)
                               ? smooth_continue_disk(n, (n == 15 ? 3 : 2), rng, tt)
                               : random_config(rng, sym_none);
                if (c.n == n && eval_area(c, tt) < 0.01) smooth_continue_square(c, tt, sym_none, 0, 4);
                stats.smooth_runs++;
                double a = deep_polish(c, sym_none, 80);
                try_submit(c, "rrt_fresh_restart");
                W.cfg = c;
                W.area = a;
                W.best_area = a;
            }
            continue;
        }

        // Propose a move from walker W's current state!
        Config best_cand = W.cfg;
        double best_cand_area = -1.0;
        std::string move_tag = W.tag;

        if (W.is_c2) {
            // Dedicated C2 symmetric move (pair relocation or C2 perturbation)
            int pair_idx = rng.randint(8);
            auto cands = find_best_c2_pair(W.cfg, pair_idx, 5, 44);
            stats.c2_reloc_runs++;
            for (const auto& rc : cands) {
                Config trial = W.cfg;
                trial.p[pair_idx] = rc.pt;
                trial.p[pair_idx + 8] = {1.0 - rc.pt.x, 1.0 - rc.pt.y};
                double a = deep_polish(trial, sym_c2, 75);
                if (!is_same_basin(trial, W.cfg, a, W.area) && a > best_cand_area) {
                    best_cand_area = a;
                    best_cand = trial;
                    move_tag = "rrt_C2_pair";
                }
                try_submit(trial, "rrt_C2_pair", true);
                // Break symmetry on strong C2 discoveries!
                if (a > 0.0196) {
                    Config brk = trial;
                    for (int i = 0; i < n; ++i) {
                        brk.p[i].x = std::clamp(brk.p[i].x + rng.normal() * 0.005, 0.0, 1.0);
                        brk.p[i].y = std::clamp(brk.p[i].y + rng.normal() * 0.005, 0.0, 1.0);
                    }
                    deep_polish(brk, sym_none, 90);
                    try_submit(brk, "rrt_C2_asym_break");
                }
            }
        } else {
            int mv = rng.randint(10);
            if (mv < 4) {
                // Global 1-point LP relocation (forces jump to DIFFERENT cell!)
                int idx = (rng.uniform() < 0.7) ? pick_stressed_point(W.cfg, tt, rng) : rng.randint(n);
                Pt rem[MAX_N];
                int m = 0;
                for (int i = 0; i < n; ++i)
                    if (i != idx) rem[m++] = W.cfg.p[i];
                auto cands = find_best_placements(rem, m, lp, 5, 48, &W.cfg.p[idx], 0.04);
                stats.reloc1_runs++;
                for (const auto& rc : cands) {
                    Config trial = W.cfg;
                    trial.p[idx] = rc.pt;
                    double a = deep_polish(trial, sym_none, 68);
                    if (!is_same_basin(trial, W.cfg, a, W.area) && a > best_cand_area) {
                        best_cand_area = a;
                        best_cand = trial;
                        move_tag = W.tag + "_reloc1";
                    }
                    if (a > best_overall.area - 0.00045) {
                        greedy_reloc_harvest(trial, 3);
                        deep_polish(trial, sym_none, 100);
                    }
                    try_submit(trial, W.tag + "_reloc1");
                }
            } else if (mv < 7) {
                // 2-Point Ruin-and-Recreate
                int i1 = (rng.uniform() < 0.65) ? pick_stressed_point(W.cfg, tt, rng) : rng.randint(n);
                int i2 = rng.randint(n - 1);
                if (i2 >= i1) i2++;
                Pt rem2[MAX_N];
                int m2 = 0;
                for (int i = 0; i < n; ++i)
                    if (i != i1 && i != i2) rem2[m2++] = W.cfg.p[i];
                auto cands1 = find_best_placements(rem2, m2, lp, 4, 42);
                stats.reloc2_runs++;
                int t1_lim = std::min(3, static_cast<int>(cands1.size()));
                for (int t1 = 0; t1 < t1_lim; ++t1) {
                    Pt rem1[MAX_N];
                    for (int k = 0; k < m2; ++k) rem1[k] = rem2[k];
                    rem1[m2] = cands1[t1].pt;
                    auto cands2 = find_best_placements(rem1, m2 + 1, lp, 2, 42);
                    for (const auto& rc2 : cands2) {
                        Config trial = W.cfg;
                        trial.p[i1] = cands1[t1].pt;
                        trial.p[i2] = rc2.pt;
                        double a = deep_polish(trial, sym_none, 68);
                        if (!is_same_basin(trial, W.cfg, a, W.area) && a > best_cand_area) {
                            best_cand_area = a;
                            best_cand = trial;
                            move_tag = W.tag + "_reloc2";
                        }
                        if (a > best_overall.area - 0.0005) {
                            greedy_reloc_harvest(trial, 3);
                            deep_polish(trial, sym_none, 100);
                        }
                        try_submit(trial, W.tag + "_reloc2");
                    }
                }
            } else if (mv < 9) {
                // Multi-line crossing (1-3 orientation flips) + TR-SLP
                for (int tr = 0; tr < 3; ++tr) {
                    Config trial = W.cfg;
                    kick_cross_line(trial, tt, rng, 1 + rng.randint(3));
                    double a = deep_polish(trial, sym_none, 72);
                    if (!is_same_basin(trial, W.cfg, a, W.area) && a > best_cand_area) {
                        best_cand_area = a;
                        best_cand = trial;
                        move_tag = W.tag + "_cross";
                    }
                    try_submit(trial, W.tag + "_cross");
                }
            } else {
                // Shear + top-4 parallelogram re-embedding!
                Config c = W.cfg;
                double sh = rng.normal() * 0.25;
                for (int i = 0; i < n; ++i) {
                    double x = c.p[i].x + rng.normal() * 0.015;
                    double y = c.p[i].y + rng.normal() * 0.015;
                    c.p[i] = {x + sh * y, y};
                }
                std::vector<Config> embs;
                best_parallelogram_embed(c, &embs, 4);
                stats.para_jumps++;
                for (auto& ec : embs) {
                    double a = deep_polish(ec, sym_none, 70);
                    if (!is_same_basin(ec, W.cfg, a, W.area) && a > best_cand_area) {
                        best_cand_area = a;
                        best_cand = ec;
                        move_tag = W.tag + "_para";
                    }
                    try_submit(ec, W.tag + "_para");
                }
            }
        }

        // Record-to-Record Travel (RRT) Acceptance!
        if (best_cand_area >= W.best_area - W.delta_accept) {
            W.cfg = best_cand;
            W.area = best_cand_area;
            stats.rrt_accepts++;
            if (best_cand_area > W.best_area + 1e-9) {
                W.best_area = best_cand_area;
                W.stale_steps = 0;
                // Harvest full local neighborhood around new walker peak!
                if (!W.is_c2 && best_cand_area > best_overall.area - 0.0008) {
                    Config harv = W.cfg;
                    double ah = greedy_reloc_harvest(harv, 4);
                    if (ah > W.best_area) {
                        W.cfg = harv;
                        W.area = ah;
                        W.best_area = ah;
                        try_submit(harv, move_tag + "_harvest");
                    }
                }
            } else {
                W.stale_steps++;
            }
        } else {
            W.stale_steps++;
        }

        if (elapsed() >= next_log_t) {
            next_log_t += 15.0;
            std::printf("[n=%d t=%6.2fs] progress: best=%.10f distinct=%.10f slp=%d reloc1=%d reloc2=%d rrt=%d/%d\n",
                        n, elapsed(), best_overall.area, best_distinct.area,
                        stats.slp_runs, stats.reloc1_runs, stats.reloc2_runs,
                        stats.rrt_accepts, stats.rrt_steps);
            std::fflush(stdout);
        }
    }

    // Final ultra-tight TR-SLP polish on top-8 elite configs
    for (int i = 0; i < std::min(8, static_cast<int>(elite.size())); ++i) {
        Config c = elite[i].cfg;
        double a = tr_slp(c, tt, lp, sym_none, 200, 0.005, 1e-13, 88);
        if (a > elite[i].area) {
            elite[i].area = a;
            elite[i].cfg = c;
        }
        try_submit(c, elite[i].origin + "_final_polish");
    }

    std::string prefix = out_dir + "/n" + std::to_string(n);
    save_config_json(prefix + "_best_overall.json", best_overall.cfg, best_overall.area,
                     best_overall.origin, seed);
    if (best_distinct.area > 0.0) {
        save_config_json(prefix + "_best_distinct.json", best_distinct.cfg, best_distinct.area,
                         best_distinct.origin, seed);
    }
    // Also save top-5 distinct elite configs for inspection/polishing
    int save_k = std::min(5, static_cast<int>(elite.size()));
    for (int i = 0; i < save_k; ++i) {
        save_config_json(prefix + "_elite" + std::to_string(i + 1) + ".json",
                         elite[i].cfg, elite[i].area, elite[i].origin, seed);
    }

    std::ofstream sum(prefix + "_summary.json");
    sum << std::setprecision(17);
    sum << "{\n";
    sum << "  \"n\": " << n << ",\n";
    sum << "  \"seed\": " << seed << ",\n";
    sum << "  \"elapsed_sec\": " << elapsed() << ",\n";
    sum << "  \"target\": " << target << ",\n";
    sum << "  \"best_overall\": " << best_overall.area << ",\n";
    sum << "  \"best_overall_origin\": \"" << best_overall.origin << "\",\n";
    sum << "  \"best_distinct\": " << best_distinct.area << ",\n";
    sum << "  \"best_distinct_origin\": \"" << best_distinct.origin << "\",\n";
    sum << "  \"stats\": {\n";
    sum << "    \"cube4_evals\": " << stats.cube4_evals << ",\n";
    sum << "    \"smooth_runs\": " << stats.smooth_runs << ",\n";
    sum << "    \"slp_runs\": " << stats.slp_runs << ",\n";
    sum << "    \"reloc1_runs\": " << stats.reloc1_runs << ",\n";
    sum << "    \"reloc2_runs\": " << stats.reloc2_runs << ",\n";
    sum << "    \"c2_reloc_runs\": " << stats.c2_reloc_runs << ",\n";
    sum << "    \"crossover_runs\": " << stats.crossover_runs << ",\n";
    sum << "    \"grow_runs\": " << stats.grow_runs << ",\n";
    sum << "    \"para_jumps\": " << stats.para_jumps << ",\n";
    sum << "    \"rrt_steps\": " << stats.rrt_steps << ",\n";
    sum << "    \"rrt_accepts\": " << stats.rrt_accepts << "\n";
    sum << "  },\n";
    sum << "  \"top_elite\": [\n";
    int n_top = std::min(12, static_cast<int>(elite.size()));
    for (int i = 0; i < n_top; ++i) {
        sum << "    {\"rank\": " << (i + 1)
            << ", \"area\": " << elite[i].area
            << ", \"origin\": \"" << elite[i].origin << "\"}"
            << (i + 1 < n_top ? "," : "") << "\n";
    }
    sum << "  ]\n}\n";

    std::printf("DONE n=%d elapsed=%.2fs best_overall=%.12f (%s) best_distinct=%.12f (%s)\n",
                n, elapsed(), best_overall.area, best_overall.origin.c_str(),
                best_distinct.area, best_distinct.origin.c_str());
}

} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::fprintf(stderr,
                     "Usage:\n"
                     "  %s selftest <seed15.json> <seed16.json>\n"
                     "  %s search <n> <seconds> <seed> <out_dir> [seed15.json] [seed16.json]\n",
                     argv[0], argv[0]);
        return 1;
    }
    std::string cmd = argv[1];
    if (cmd == "selftest") {
        std::string s15 = (argc > 2) ? argv[2] : "";
        std::string s16 = (argc > 3) ? argv[3] : "";
        return run_selftest(s15, s16);
    } else if (cmd == "search") {
        if (argc < 6) {
            std::fprintf(stderr, "Missing arguments for search.\n");
            return 1;
        }
        int n = std::atoi(argv[2]);
        double secs = std::atof(argv[3]);
        uint64_t seed = std::strtoull(argv[4], nullptr, 10);
        std::string out_dir = argv[5];
        std::string s15 = (argc > 6) ? argv[6] : "";
        std::string s16 = (argc > 7) ? argv[7] : "";
        if (n != 15 && n != 16) {
            std::fprintf(stderr, "Only n=15 or n=16 supported.\n");
            return 1;
        }
        run_search(n, secs, seed, out_dir, s15, s16);
        return 0;
    }
    std::fprintf(stderr, "Unknown command: %s\n", cmd.c_str());
    return 1;
}
