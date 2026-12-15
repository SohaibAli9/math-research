// Search for a positive certificate at the indicated rank, modulo seven.
// Pull a requested family of disjoint paths back across the last added star.
// C++20. Fails explicitly if a bound or a logical invariant is violated.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using Word = uint64_t;
using Set = unsigned;
constexpr int B = 12;

constexpr int K = 7, ALL = 127;
using Signature = array<unsigned char, 35>;
struct Stats {
    Word states = 0, stars = 0, hits = 0, resets = 0, aligned = 0, triads = 0, reused = 0,
         failed = 0, larger = 0;
    int width = 0, height = 0;
} stats;
set<Signature> registry, skipped;
vector<Signature> pending;
unordered_map<uint64_t, vector<unsigned>> by_pair;
Word dominates = 0, comparisons = 0;
uint64_t aligned_key(const Signature &x) {
    uint64_t h = 0;
    for (int i = 0; i < 4; ++i)
        h = (h << 3) | x[i];
    for (int i = 4; i < 8; ++i)
        h = (h << 1) | x[i];
    for (int i = 8; i < 32; i += 4)
        h = (h << 7) | x[i];
    return h;
}
bool covered(const Signature &x) {
    auto found = by_pair.find(aligned_key(x));
    if (found == by_pair.end())
        return false;
    auto &indices = found->second;
    for (unsigned int i : indices) {
        const auto &y = pending[i];
        ++comparisons;
        bool ok = true;
        for (int p = 34; p >= 8; --p)
            if (y[p] & ~x[p]) {
                ok = false;
                break;
            }
        if (ok)
            return true;
    }
    return false;
}
void rollback(size_t pos) {
    while (pending.size() > pos) {
        auto it = by_pair.find(aligned_key(pending.back()));
        if (it == by_pair.end() || it->second.empty() || it->second.back() + 1 != pending.size())
            throw logic_error("index rollback");
        it->second.pop_back();
        if (it->second.empty())
            by_pair.erase(it);
        registry.erase(pending.back());
        pending.pop_back();
    }
}
struct DeadEnd {
    string trace;
    DeadEnd(string s = "") : trace(move(s)) {}
};
int root_rank = 2;
int stage = 0;
long long qtested = 0, qblocked = 0, quickly = 0;
int sums[128][128], opp[128][7], shape[128], size_[128];

void tables() {
    for (unsigned i = 0; i < 128; ++i) {
        int r = 127;
        size_[i] = popcount(i);
        for (int a = 0; a < 7; ++a) {
            r = min(r, int(((i << a) | (i >> (7 - a))) & 127));
            for (int b = 0; b < 7; ++b)
                if (!(i >> ((a + 7 - b) % 7) & 1))
                    opp[i][a] |= 1 << b;
        }
        shape[i] = r;
        for (unsigned j = 0; j < 128; ++j)
            for (int a = 0; a < 7; ++a)
                if (!(i >> a & 1))
                    sums[i][j] |= (((127 ^ j) << a) | ((127 ^ j) >> (7 - a))) & 127;
    }
}
long long budget[8]{};
using Trial = uint64_t;
unordered_map<Trial, bool> trials;
vector<Trial> wins;
struct Slot {
    Trial id = 0;
    bool win = false;
} last_trial[1 << 19];
int mx[7][128];
void init_transform() {
    for (int u = 1; u <= 6; ++u)
        for (int a = 0; a < 128; ++a) {
            int sum = 0;
            for (int i = 0; i < 7; ++i)
                if (a >> i & 1)
                    sum |= 1 << ((u * i) % 7);
            mx[u][a] = sum;
        }
}
Trial canon3(Trial raw, bool high) {
    int w[3];
    for (int i = 2; i >= 0; --i) {
        w[i] = int(raw & 16383);
        raw >>= 14;
    }
    Trial best = ~Trial(0);
    for (int u = 1; u < 7; ++u) {
        int vals[3];
        for (int i = 0; i < 3; ++i)
            vals[i] = (mx[u][w[i] >> 7] << 7) | mx[u][w[i] & 127];
        if (!high && vals[0] > vals[1])
            swap(vals[0], vals[1]);
        if (vals[1] > vals[2])
            swap(vals[1], vals[2]);
        if (!high && vals[0] > vals[1])
            swap(vals[0], vals[1]);
        Trial q = raw;
        for (int x : vals)
            q = (q << 14) | x;
        best = min(best, q);
    }
    return best;
}
int proofs[8]{};
constexpr int depth_cap = 60;

void require(bool ok, const char *reason) {
    if (!ok)
        throw runtime_error(reason);
}

int shift(int bits, int offset) {
    offset = (offset + 16 * K) % K;
    return ((bits << offset) | (bits >> (K - offset))) & ALL;
}

int next_index(Set &s) {
    int i = countr_zero(s);
    s &= s - 1;
    return i;
}

Set bit_at(int i) {
    return 1U << i;
}

// An edge in a matching stores (partner + 1) at both ends.
Word pair_code(int x, int y) {
    return (Word(x + 1) << (4 * y)) | (Word(y + 1) << (4 * x));
}
int mate(Word pairing, int i) {
    return int((pairing >> (4 * i)) & 15) - 1;
}

struct State {
    int n = 0;
    array<int, B> cost{}, degree{};
    int pair_weights[B][B]{};
    // Definition in terms of the predecessor.
    State *prev = nullptr;
    array<int, B> old{}, gain{}, single{};
    Set arms = 0, bead = 0;
    // Materialized base after a projection. At three terminals a single
    // blocked path per pair suffices. At four, include both avoidances and sums.
    unsigned short base[4][4][16]{};
    unsigned short joint[4]{};
    unordered_map<Word, int> cache;

    // Sum sets for matchings with disjoint paths avoiding vertex set avoid.
    int query(Word pairs, Set avoid = 0) {
        if (!pairs)
            return 1;
        if (!avoid) {
            int x = countr_zero(pairs) / 4;
            int y = mate(pairs, x);
            if (pairs == pair_code(x, y))
                return pair_weights[x][y];
        }
        if (!prev) {
            require(n == 3 || n == 4, "base size");
            int x = countr_zero(pairs) / 4;
            int y = mate(pairs, x);
            if (pairs == pair_code(x, y))
                return base[x][y][avoid];
            require(n == 4 && !avoid && x == 0 && y > 0, "base pairing");
            return joint[y];
        }
        Word id = pairs | (Word(avoid) << 48);
        auto it = cache.find(id);
        if (it != cache.end())
            return it->second;
        int result = pull(pairs, avoid);
        cache.emplace(id, result);
        return result;
    }

    int pull(Word pairs, Set avoid) {
        int v = n - 1;
        int end = mate(pairs, v);
        Set occupied = 0, banned = 0;
        Word plain = 0;
        for (int i = 0; i < v; ++i) {
            int x = old[i], j = mate(pairs, i);
            if (avoid & bit_at(i))
                banned |= bit_at(x);
            if (j >= 0)
                occupied |= bit_at(x);
            if (j > i && j < v)
                plain |= pair_code(x, old[j]);
        }
        Set unused = arms & ~(occupied | banned);
        Set forbidden = banned & ~bead;
        if (end >= 0) {
            int x = old[end];
            int mask = 0;
            // Direct v-x path leaves the old terminal x unused if a bead
            // separates its new position from the old one.
            if (arms & bit_at(x))
                mask |=
                    shift(prev->query(plain, forbidden | (bit_at(x) & ~bead)), gain[x] + single[x]);
            for (Set p = unused; p && mask != ALL;) {
                int i = next_index(p);
                mask |= shift(prev->query(plain | pair_code(i, x), forbidden), gain[i]);
            }
            return mask;
        }
        // The new vertex can be absent, or internal on precisely one path.
        int mask = prev->query(plain, forbidden);
        if (mask == ALL || (avoid & bit_at(v)))
            return mask;
        for (int i = 0; i < v && mask != ALL; ++i) {
            int j = mate(pairs, i);
            if (j < i)
                continue;
            int x = old[i], y = old[j];
            Word rest = plain ^ pair_code(x, y);
            for (Set pa = unused | (arms & bit_at(x)); pa && mask != ALL;) {
                int p = next_index(pa);
                for (Set qa = (unused | (arms & bit_at(y))) & ~bit_at(p); qa && mask != ALL;) {
                    int q = next_index(qa);
                    Word sub = rest;
                    Set no = forbidden;
                    int extra = gain[p] + gain[q] - cost[v];
                    if (p == x) {
                        no |= bit_at(x) & ~bead;
                        extra += single[x];
                    } else
                        sub |= pair_code(p, x);
                    if (q == y) {
                        no |= bit_at(y) & ~bead;
                        extra += single[y];
                    } else
                        sub |= pair_code(q, y);
                    mask |= shift(prev->query(sub, no), extra);
                }
            }
        }
        return mask;
    }

    bool quartet() {
        for (int i = 3; i < n; ++i)
            for (int j = 2; j < i; ++j)
                for (int k = 1; k < j; ++k)
                    for (int l = 0; l < k; ++l) {
                        int a = sums[pair_weights[i][j]][pair_weights[k][l]];
                        int b = sums[pair_weights[i][k]][pair_weights[j][l]];
                        int c = sums[pair_weights[i][l]][pair_weights[j][k]];
                        if (a & b & c)
                            continue;
                        ++qtested;
                        // A star with all four branches identified would give a common sum.
                        // Otherwise a split requires disjoint paths on its two sides.
                        int J = -1, K2 = -1, L = -1;
                        if (b & c) {
                            K2 = query(pair_code(i, k) | pair_code(j, l));
                            L = query(pair_code(i, l) | pair_code(j, k));
                            if (a & ~(K2 | L))
                                continue;
                        }
                        if (a & c) {
                            J = query(pair_code(i, j) | pair_code(k, l));
                            if (L < 0)
                                L = query(pair_code(i, l) | pair_code(j, k));
                            if (b & ~(J | L))
                                continue;
                        }
                        if (a & b) {
                            if (J < 0)
                                J = query(pair_code(i, j) | pair_code(k, l));
                            if (K2 < 0)
                                K2 = query(pair_code(i, k) | pair_code(j, l));
                            if (c & ~(J | K2))
                                continue;
                        }
                        ++qblocked;
                        return true;
                    }
        return false;
    }
    bool finish() {
        for (int i = 1; i < n; ++i)
            for (int j = 0; j < i; ++j) {
                int p = pair_weights[i][j], r = popcount(unsigned(p));
                if (r == K - 1 && min(degree[i], degree[j]) <= 6) {
                    for (int z = 0; z < n; ++z)
                        if (i != z && j != z && degree[z] <= 6) {
                            int a = ALL ^ pair_weights[i][z], b = ALL ^ pair_weights[j][z];
                            if (!has_single_bit(unsigned(a)) || !has_single_bit(unsigned(b)))
                                continue;
                            int w = (countr_zero(unsigned(a)) + countr_zero(unsigned(b)) + K -
                                     cost[z]) %
                                    K;
                            if (((p & bit_at(w)) == 0) ||
                                (query(pair_code(i, j), bit_at(z)) & bit_at(w)))
                                return true;
                        }
                }
                if (r > root_rank && r <= 5 && max(degree[i], degree[j]) <= r) {
                    for (int z = 0; z < n; ++z)
                        if (z != i && z != j && degree[z] <= r) {
                            int a = 0, b = 0;
                            for (; a < K && shift(p, a) != pair_weights[i][z]; ++a) {
                            }
                            for (; b < K && shift(p, b) != pair_weights[j][z]; ++b) {
                            }
                            if (a != K && b != K && query(pair_code(i, j), bit_at(z)) == p)
                                return true;
                        }
                }
            }
        return false;
    }
    // Record precisely the linkages on four selected indices, including paths
    // through any forgotten positions. Materialization cuts the recursion chain.
    void retain(State &t, Set keep) {
        require(popcount(keep) == 4 && t.n == 0, "four selected");
        int idx[4];
        while (keep) {
            int x = next_index(keep);
            idx[t.n] = x;
            t.cost[t.n] = cost[x];
            t.degree[t.n++] = degree[x];
        }
        for (int i = 1; i < 4; ++i)
            for (int j = 0; j < i; ++j) {
                int a = idx[i], b = idx[j];
                t.pair_weights[i][j] = t.pair_weights[j][i] = pair_weights[a][b];
                for (Set z = 0; z < 16; ++z)
                    if (!(z & (bit_at(i) | bit_at(j)))) {
                        Set forbidden = 0;
                        for (Set m = z; m;)
                            forbidden |= bit_at(idx[next_index(m)]);
                        t.base[i][j][z] = t.base[j][i][z] = query(pair_code(a, b), forbidden);
                    }
            }
        for (int i = 1; i <= 3; ++i) {
            Set rest = 14U ^ bit_at(i);
            int j = next_index(rest), l = next_index(rest);
            t.joint[i] = query(pair_code(idx[0], idx[i]) | pair_code(idx[j], idx[l]));
        }
    }

    Signature canonical() const {
        require(n == 4 && !prev, "four marks");
        array<int, 4> order = {0, 1, 2, 3};
        Signature best;
        best.fill(255);
        int delta[4], total = 0;
        for (int i = 0; i < 4; ++i) {
            delta[i] = 3 * cost[i];
            total += delta[i];
        }
        int T[4][4][16]{};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < 4; ++j)
                for (int z = 0; z < 16; ++z)
                    T[i][j][z] = shift(base[i][j][z], delta[i] + delta[j]);
        do {
            if (degree[order[0]] > degree[order[1]] || degree[order[1]] > degree[order[2]] ||
                degree[order[2]] > degree[order[3]])
                continue;
            Signature now{};
            for (int i = 0; i < 4; ++i)
                now[i] = degree[order[i]];
            int pos = 8;
            for (int i = 1; i < 4; ++i)
                for (int j = 0; j < i; ++j) {
                    int a = order[i], b = order[j];
                    Set other = 15 ^ (bit_at(i) | bit_at(j));
                    int x = order[next_index(other)], y = order[next_index(other)];
                    now[pos++] = T[a][b][0];
                    now[pos++] = T[a][b][bit_at(x)];
                    now[pos++] = T[a][b][bit_at(y)];
                    now[pos++] = T[a][b][bit_at(y) | bit_at(x)];
                }
            for (int j = 1; j <= 3; ++j) {
                Set pa = bit_at(order[0]) | bit_at(order[j]);
                if (!(pa & 1U))
                    pa ^= 15;
                now[pos++] = shift(joint[countr_zero(pa - 1)], total);
            }
            require(pos == int(now.size()), "key size");
            for (int u = 1; u < 7; ++u) {
                Signature candidate = now;
                for (int j = 8; j < pos; ++j)
                    candidate[j] = mx[u][now[j]];
                best = min(best, candidate);
            }
        } while (next_permutation(order.begin(), order.end()));
        require(best[0] < 8, "empty orbit");
        return best;
    }
    void expand(int depth);
    bool project(int depth);

    string dump() const {
        ostringstream cerr;
        for (int i = 0; i < n; ++i) {
            cerr << degree[i] << " a" << cost[i] << " |";
            for (int j = 0; j < n; ++j)
                cerr << " " << pair_weights[i][j];
            cerr << "\n";
        }
        return cerr.str();
    }
    void visit(int depth);
};

bool enough(int bits, int x, int y) {
    return popcount(unsigned(bits)) >= min(7, max(x, y) + 1);
}
struct Step {
    State &s;
    int dep;
    Set selected, retained;
    int g, h;
    int gain[B]{}, single[B]{}, indirect[B]{};

    void instantiate() {
        State t;
        t.prev = &s;
        t.arms = selected;
        for (int i = 0; i < s.n; ++i) {
            t.gain[i] = gain[i];
            if (!(retained & bit_at(i)))
                continue;
            t.old[t.n] = i;
            bool hit = selected & bit_at(i);
            t.degree[t.n] = s.degree[i] + int(hit);
            t.cost[t.n] = hit ? single[i] : s.cost[i];
            t.single[i] = t.cost[t.n];
            if (t.cost[t.n] != s.cost[i])
                t.bead |= bit_at(i);
            ++t.n;
        }
        if (t.n >= B)
            throw DeadEnd{"width limit"};
        int center = t.n++;
        t.cost[center] = g;
        t.degree[center] = h;
        // Check the full path rule on all surviving pairs before projecting.
        for (int i = 0; i < center; ++i) {
            int x = t.old[i];
            int mask = indirect[x];
            if (selected & bit_at(x))
                mask |= shift(1, single[x] + gain[x]);
            require(mask, "no center path");
            if (enough(mask, h, t.degree[i]))
                return;
            t.pair_weights[center][i] = t.pair_weights[i][center] = mask;
            for (int j = 0; j < i; ++j) {
                int bits = t.pull(pair_code(i, j), 0);
                if (enough(bits, t.degree[i], t.degree[j]))
                    return;
                require(bits != 0, "disconnected state");
                t.pair_weights[i][j] = t.pair_weights[j][i] = bits;
            }
        }
        try {
            t.visit(dep + 1);
        } catch (DeadEnd &e) {
            if (!stage) {
                ostringstream msg;
                msg << s.dump() << "hit " << selected << " g=" << g << " ";
                for (Set t = selected; t;) {
                    int u = next_index(t);
                    msg << u << ":" << gain[u] << "/" << single[u] << " ";
                }
                msg << "\n";
                e.trace = msg.str() + e.trace;
            }
            throw;
        }
    }

    void label(Set left) {
        if (!left) {
            instantiate();
            return;
        }
        int x = next_index(left);
        for (int t = 0; t < K; ++t) {
            if (enough(indirect[x] | shift(1, t + gain[x]), h, s.degree[x] + 1))
                continue;
            // Use one direct spoke and then an old path avoiding the old
            // position of x only when it coincides with the retained position.
            bool ok = true;
            for (Set r = retained & ~bit_at(x); r;) {
                int y = next_index(r);
                int bits = s.pair_weights[x][y];
                if (y < x && (selected & bit_at(y)))
                    bits |= shift(1, t + single[y] + gain[x] + gain[y] - g);
                for (Set q = selected & ~(bit_at(x) | bit_at(y)); q;) {
                    int j = next_index(q);
                    int extra = s.query(pair_code(j, y), t == s.cost[x] ? bit_at(x) : 0);
                    bits |= shift(extra, gain[x] + gain[j] + t - g);
                }
                if (enough(bits, s.degree[x] + 1, s.degree[y] + int(bool(selected & bit_at(y))))) {
                    ok = false;
                    break;
                }
            }
            if (!ok)
                continue;
            single[x] = t;
            label(left);
        }
    }

    void extend(Set left) {
        if (!left) {
            ++stats.stars;
            if (h > 7) {
                if (stage)
                    throw DeadEnd{};
                ostringstream msg;
                msg << s.dump() << "final star " << selected << " " << g;
                for (Set t = selected; t;)
                    msg << " " << gain[next_index(t)];
                msg << "\n";
                throw DeadEnd{msg.str()};
            }
            for (Set r = retained; r;) {
                int x = next_index(r);
                int mask = 0;
                for (Set others = selected & ~bit_at(x); others;) {
                    int y = next_index(others);
                    mask |= shift(s.pair_weights[x][y], gain[y]);
                }
                if (enough(mask, h, s.degree[x] + int(bool(selected & bit_at(x)))))
                    return;
                indirect[x] = mask;
            }
            if (!stage && h <= 6)
                for (Set aa = retained; aa;) {
                    int i = next_index(aa);
                    int di = s.degree[i] + int(bool(selected & bit_at(i)));
                    for (Set bb = aa; bb;) {
                        int j = next_index(bb);
                        int dj = s.degree[j] + int(bool(selected & bit_at(j)));
                        int w = s.pair_weights[i][j], r = size_[w];
                        if ((r == 6 && min(di, dj) <= 6 && size_[indirect[i]] >= 6 &&
                             size_[indirect[j]] >= 6) ||
                            ((r <= 5) && r > root_rank && max(di, dj) <= r &&
                             shape[w] == shape[indirect[i]] && shape[w] == shape[indirect[j]])) {
                            ++quickly;
                            return;
                        }
                    }
                }
            label(selected & retained);
            return;
        }
        int x = next_index(left);
        Set options = 127;
        for (Set yset = selected & (bit_at(x) - 1); options && yset;) {
            int y = next_index(yset);
            options &= opp[s.pair_weights[x][y]][(g + 7 - gain[y]) % 7];
        }
        while (options) {
            int a = next_index(options);
            gain[x] = a;
            extend(left);
        }
    }

    void all() {
        for (Set mask = bit_at(s.n) - 1; mask; --mask) {
            if (popcount(mask) < 2)
                continue;
            h = 8;
            retained = 0;
            int lows = 0;
            for (int i = 0; i < s.n; ++i) {
                int d = s.degree[i] + int(bool(mask & bit_at(i)));
                h = min(h, d);
                lows += int(d == root_rank);
                if (d <= 7)
                    retained |= bit_at(i);
            }
            if (popcount(mask) > h)
                continue;
            if (lows >= 2) {
                ++stats.resets;
                continue;
            }
            ++stats.hits;
            selected = mask;
            int first = countr_zero(mask);
            gain[first] = 0;
            for (g = 0; g < K; ++g)
                extend(mask ^ bit_at(first));
        }
    }
};

// A failed projection only rejects that particular attempt to forget marks.
// Discard every provisional record it generated before trying another subset.
bool State::project(int depth) {
    const int low = *min_element(degree.begin(), degree.begin() + n);
    vector<pair<int, Set>> choices;
    for (Set mask = bit_at(n) - 1; mask; --mask)
        if (popcount(mask) == 4) {
            int count_low = 0, score = 0;
            for (Set s = mask; s;) {
                int i = next_index(s);
                count_low += int(degree[i] == low);
                score -= 80 * degree[i];
                for (Set r = s; r;)
                    score += popcount(unsigned(pair_weights[i][next_index(r)]));
            }
            if (count_low >= 2)
                choices.push_back({score, mask});
        }
    require(!choices.empty(), "no projection retaining both minimum caps");
    sort(choices.rbegin(), choices.rend());
    for (auto entry : choices) {
        State t;
        retain(t, entry.second);
        Signature key = t.canonical();
        if (registry.contains(key)) {
            ++stats.reused;
            return true;
        }
        if (covered(key)) {
            ++dominates;
            return true;
        }
        if (skipped.contains(key))
            continue;
        const size_t checkpoint = pending.size();
        by_pair[aligned_key(key)].push_back(checkpoint);
        pending.push_back(key);
        registry.insert(key);
        try {
            t.expand(depth);
            return true;
        } catch (DeadEnd) {
            if (n == 4)
                throw;
            rollback(checkpoint);
            skipped.insert(key);
            ++stats.failed;
        }
    }
    if (n == 4)
        throw DeadEnd{"skipped " + dump()};
    ++stats.larger;
    return false;
}
void State::expand(int depth) {
    require(n <= B, "terminal capacity");
    stats.height = max(stats.height, depth);
    stats.width = max(stats.width, n);
    Step engine{*this, depth, 0, 0, 0, 0};
    engine.all();
}

bool test_three(State &s, int lev) {
    const int d = lev;
    for (int i = 0; i < s.n; ++i)
        if (s.degree[i] <= d + 1)
            for (int j = 1; j < s.n; ++j)
                if (s.degree[j] <= d && i != j)
                    for (int z = 0; z < j; ++z)
                        if (s.degree[z] <= d && i != z && (s.degree[i] == d + 1 || i > j)) {
                            int r = popcount(unsigned(s.pair_weights[i][j]));
                            int t = popcount(unsigned(s.pair_weights[i][z]));
                            int v = popcount(unsigned(s.pair_weights[j][z]));
                            if (max({r, t, v}) < d || r + t + v < 3 * d - 2 - int(d == 6))
                                continue;
                            int idx[3] = {i, j, z};
                            array<array<unsigned short, 3>, 3> name;
                            int delta[3];
                            for (int p = 0; p < 3; ++p) {
                                int a = s.cost[idx[p]];
                                delta[p] = 3 * a;
                            }
                            for (int p = 0; p < 3; ++p) {
                                int a = idx[(p + 1) % 3], b = idx[(p + 2) % 3];
                                int y = delta[(p + 1) % 3] + delta[(p + 2) % 3];
                                name[p][0] = (s.cost[idx[p]] + 2 * delta[p]) % K;
                                name[p][1] = shift(s.pair_weights[a][b], y);
                                name[p][2] = shift(s.query(pair_code(a, b), bit_at(idx[p])), y);
                            }
                            bool high = s.degree[i] == d + 1;
                            if (!high)
                                sort(name.begin(), name.end());
                            else if (name[1] > name[2])
                                swap(name[1], name[2]);
                            Trial raw = lev * 2 + high;
                            for (auto c : name)
                                raw = (raw << 14) | (c[1] << 7) | c[2];
                            Slot &slot = last_trial[(raw * 11400714819323198485ULL) >> (64 - 19)];
                            if (slot.id == raw) {
                                if (slot.win)
                                    return true;
                                continue;
                            }
                            Trial key = canon3(raw, high);
                            auto found = trials.find(key);
                            if (found != trials.end()) {
                                slot = {raw, found->second};
                                if (found->second)
                                    return true;
                                continue;
                            }
                            State q;
                            q.n = 3;
                            for (int a = 0; a < 3; ++a) {
                                q.degree[a] = d + int(high && a == 0);
                                q.cost[a] = name[a][0];
                                for (int b = 0; b < a; ++b) {
                                    int k = 3 - a - b;
                                    q.pair_weights[a][b] = q.pair_weights[b][a] = name[k][1];
                                    q.base[a][b][bit_at(k)] = q.base[b][a][bit_at(k)] = name[k][2];
                                }
                            }
                            int last = stage;
                            stage = lev;
                            budget[stage] = lev == 4 ? 1200 : lev == 5 ? 350 : 60;
                            bool done = true;
                            try {
                                q.visit(0);
                            } catch (DeadEnd) {
                                done = false;
                            }
                            stage = last;
                            if (trials.size() > 3000000)
                                trials.clear();
                            trials.emplace(key, done);
                            slot = {raw, done};
                            if (done) {
                                ++proofs[lev];
                                wins.push_back(key);
                                return true;
                            }
                        }
    return false;
}
void State::visit(int depth) {
    ++stats.states;
    if (registry.size() > 2700000)
        throw runtime_error("memory limit");

    if (stats.states % 10000000 == 0)
        cerr << "nodes " << stats.states << " stars " << stats.stars << " keys " << registry.size()
             << " skip " << skipped.size() << " enlarged " << stats.larger << " probes "
             << trials.size() << " proven " << proofs[4] << "/" << proofs[5] << "/" << proofs[6]
             << " dom " << dominates << "/" << comparisons << " quart " << qblocked << "/"
             << qtested << " quick " << quickly << " depth " << stats.height << " width "
             << stats.width << "\n";
    if (stage && (--budget[stage] < 0 || depth >= 7))
        throw DeadEnd{};
    if (depth >= depth_cap || n > B)
        throw DeadEnd{"bound " + to_string(depth) + " " + to_string(n) + "\n"};
    require(n >= 2, "missing terminal");
    int low = *min_element(degree.begin(), degree.begin() + n);
    require(count(degree.begin(), degree.begin() + n, low) >= 2, "unique minimum");

    if (finish()) {
        ++stats.triads;
        return;
    }
    if (!stage && low >= 5 && quartet())
        return;
    if (root_rank <= 4)
        for (int level = 6; level >= 4 && level > root_rank && level > stage; --level)
            if (test_three(*this, level))
                return;

    if (!stage && low <= 6 && n >= 4 && project(depth))
        return;
    expand(depth);
}

int main(int argc, char **argv) {
    try {
        if (argc != 3)
            throw invalid_argument("usage: seven MODE OUTPUT");
        tables();
        init_transform();
        root_rank = stoi(argv[1]);
        if (root_rank < 2 || root_rank > 5)
            throw invalid_argument("rank");
        if (root_rank > 2) {
            for (int bits : root_rank == 3
                                ? vector<int>{14, 22}
                                : (root_rank == 4 ? vector<int>{30, 46} : vector<int>{62})) {

                for (int i = 0; i < 7; ++i)
                    for (int j = i; j < 7; ++j) {
                        State t;
                        t.n = 3;
                        t.cost[0] = i;
                        t.cost[1] = j;
                        for (int x = 0; x < 3; ++x) {
                            t.degree[x] = root_rank;
                            for (int y = 0; y < x; ++y)
                                t.pair_weights[x][y] = t.pair_weights[y][x] = bits;
                        }
                        t.base[0][1][4] = t.base[1][0][4] = bits;
                        t.visit(0);
                    }
                cerr << "bits " << bits << " total states " << stats.states << " records "
                     << registry.size() << "\n";
            }
        } else
            for (int l = 1; l <= 1; ++l) {
                int i = 0, j = 0;
                State t;
                t.n = 3;
                int r[] = {i, j, l};
                for (int x = 0; x < 3; ++x) {
                    t.degree[x] = 2;
                    t.cost[x] = (7 - r[x]) % 7;
                    for (int y = 0; y < x; ++y) {
                        int z = 3 - x - y;
                        t.pair_weights[x][y] = t.pair_weights[y][x] = 1 | bit_at(r[z]);
                        t.base[x][y][bit_at(z)] = t.base[y][x][bit_at(z)] = 1;
                    }
                }
                t.visit(0);
                cerr << "triangle " << i << j << l << " total states " << stats.states
                     << " records " << registry.size() << "\n";
            }
        ofstream out(argv[2], ios::binary);
        out << "DIWAN7 " << root_rank << "\n";
        for (const auto &row : registry) {
            out.put('F');
            for (auto x : row)
                out.put(char(33 + x));
            out.put('\n');
        }
        sort(wins.begin(), wins.end());
        wins.erase(unique(wins.begin(), wins.end()), wins.end());
        for (Trial code : wins) {
            int fields[10];
            for (int i = 2; i >= 0; --i) {
                fields[3 * i + 3] = code & 127;
                code >>= 7;
                fields[3 * i + 2] = code & 127;
                code >>= 7;
                fields[3 * i + 1] = 0;
            }
            fields[0] = int(code);
            out.put('T');
            for (auto x : fields)
                out.put(char(33 + x));
            out.put('\n');
        }
        out.close();
        require(bool(out), "output file");
        cout << "PASS k=" << K << " rank=" << root_rank << " accepted_triples=" << wins.size()
             << " rejected_projections=" << stats.failed << " enlarged=" << stats.larger
             << " dominated=" << dominates << " quartets=" << qblocked << " states=" << stats.states
             << " stars=" << stats.stars << " triads=" << stats.triads << " resets=" << stats.resets
             << " height=" << stats.height << " width=" << stats.width
             << " records=" << registry.size() << "\n";
    } catch (DeadEnd &e) {
        cerr << e.trace << "INCOMPLETE extinction, visits " << stats.states << "\n";
        return 1;
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << " visits " << stats.states << "\n";
        return 1;
    }
}
