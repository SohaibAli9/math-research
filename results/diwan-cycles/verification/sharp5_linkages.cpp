// Sharp modulo-five proof using terminal linkages. No graph construction.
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
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;

using Word = uint64_t;
using Set = unsigned;
constexpr int B = 12;
constexpr int MAX_DEPTH = 80;
constexpr int K = 5, ALL = 31;
using Signature = array<unsigned char, 31>;
struct Stats {
    Word states = 0, stars = 0, hits = 0, resets = 0, aligned = 0, triads = 0, reused = 0,
         failed = 0, larger = 0;
    int width = 0, height = 0;
} stats;
set<Signature> registry, skipped;
vector<Signature> pending;
struct DeadEnd {};
bool auxiliary = true;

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
    unsigned char base[4][4][16]{};
    unsigned char joint[4]{};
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

    bool finish() {
        for (int i = 1; i < n; ++i)
            for (int j = 0; j < i; ++j) {
                int p = pair_weights[i][j], r = popcount(unsigned(p));
                require(r >= 1 && r < 5, "unprocessed pair");
                if (r == 4 && min(degree[i], degree[j]) <= 4) {
                    for (int z = 0; z < n; ++z)
                        if (i != z && j != z && degree[z] <= 4) {
                            int a = ALL ^ pair_weights[i][z], b = ALL ^ pair_weights[j][z];
                            if (!has_single_bit(unsigned(a)) || !has_single_bit(unsigned(b)))
                                continue;
                            int w = (countr_zero(unsigned(a)) + countr_zero(unsigned(b)) + 5 -
                                     cost[z]) %
                                    5;
                            if (((p & bit_at(w)) == 0) ||
                                (query(pair_code(i, j), bit_at(z)) & bit_at(w))) {
                                ++stats.triads;
                                return true;
                            }
                        }
                }
                if (!auxiliary && r == 3 && max(degree[i], degree[j]) <= 3) {
                    int contains = 0;
                    for (int s = 0; s < 5; ++s)
                        contains |= 1U << shift(p, s);
                    for (int z = 0; z < n; ++z)
                        if (z != i && z != j && degree[z] <= 3) {
                            if (!(contains & bit_at(pair_weights[i][z])) ||
                                !(contains & bit_at(pair_weights[j][z])))
                                continue;
                            if (query(pair_code(i, j), bit_at(z)) == p) {
                                ++stats.aligned;
                                return true;
                            }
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
        require(n == 4 && prev == nullptr, "materialized signature");
        Signature best;
        best.fill(255);
        array<int, 4> order = {0, 1, 2, 3};
        do {
            if (degree[order[0]] > degree[order[1]] || degree[order[1]] > degree[order[2]] ||
                degree[order[2]] > degree[order[3]])
                continue;
            int delta[4], dt = 0;
            for (int i = 0; i < 4; ++i) {
                delta[i] = (2 * cost[i]) % 5;
                dt += delta[i];
            }
            Signature now;
            for (int i = 0; i < 4; ++i)
                now[i] = degree[order[i]];
            int pos = 4;
            for (int i = 1; i <= 3; ++i)
                for (int j = 0; j < i; ++j) {
                    int a = order[i], b = order[j];
                    for (Set s = 0; s < 16; ++s)
                        if (!(s & (bit_at(i) | bit_at(j)))) {
                            Set mask = 0;
                            for (Set r = s; r;)
                                mask |= bit_at(order[next_index(r)]);
                            now[pos++] = shift(base[a][b][mask], delta[a] + delta[b]);
                        }
                }
            for (int i = 1; i <= 3; ++i) {
                Set pair = bit_at(order[0]) | bit_at(order[i]);
                if (!(pair & 1))
                    pair ^= 15;
                now[pos++] = shift(joint[countr_zero(pair - 1)], dt);
            }
            require(pos == int(now.size()), "signature length");
            for (int u = 1; u <= 4; ++u) {
                Signature candidate = now;
                for (int j = 4; j < pos; ++j) {
                    unsigned out = 0;
                    for (Set r = now[j]; r;)
                        out |= bit_at((u * next_index(r)) % 5);
                    candidate[j] = out;
                }
                best = min(best, candidate);
            }
        } while (next_permutation(order.begin(), order.end()));
        require(best[0] < 6, "missing signature");
        return best;
    }
    void visit(int depth);
    void expand(int depth);
    bool project(int depth);
};

bool enough(int bits, int x, int y) {
    int bound = max(x, y);
    int threshold = bound <= 2 ? 3 : bound == 3 ? 4 : 5;
    return popcount(unsigned(bits)) >= threshold;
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
        require(t.n < B, "terminal capacity");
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
        t.visit(dep + 1);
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
            if (h > K)
                throw DeadEnd{};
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
            label(selected & retained);
            return;
        }
        int x = next_index(left);
        for (int a = 0; a < K; ++a) {
            bool ok = true;
            for (Set yset = selected & (bit_at(x) - 1); yset;) {
                int y = next_index(yset);
                if (shift(s.pair_weights[x][y], a + gain[y] - g) & 1) {
                    ok = false;
                    break;
                }
            }
            if (!ok)
                continue;
            gain[x] = a;
            extend(left);
        }
    }

    void all() {
        for (Set mask = bit_at(s.n) - 1; mask; --mask) {
            if (popcount(mask) < 2)
                continue;
            h = K + 1;
            retained = 0;
            int lows = 0;
            for (int i = 0; i < s.n; ++i) {
                int d = s.degree[i] + int(bool(mask & bit_at(i)));
                h = min(h, d);
                lows += int(d == (auxiliary ? 3 : 2));
                if (d <= K)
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

// The optional probe forgets all but a triple and rounds its caps upward.
// Incomplete probes are discarded. No main proof state is learned from one.
unordered_map<unsigned, bool> probed;
bool probing = false;
int budget = 0;
Word probe_wins = 0;
bool test_three(State &s) {
    for (int i = 0; i < s.n; ++i)
        for (int j = 1; j < s.n; ++j)
            if (s.degree[j] <= 4 && i != j)
                for (int z = 0; z < j; ++z)
                    if (s.degree[z] <= 4 && i != z && (s.degree[i] == 5 || i > j)) {
                        int r = popcount(unsigned(s.pair_weights[i][j]));
                        int t = popcount(unsigned(s.pair_weights[i][z]));
                        int v = popcount(unsigned(s.pair_weights[j][z]));
                        if (max({r, t, v}) < 4 || r + t + v < 9)
                            continue;
                        int idx[3] = {i, j, z};
                        array<unsigned, 3> code;
                        for (int p = 0; p < 3; ++p) {
                            int a = idx[(p + 1) % 3], b = idx[(p + 2) % 3];
                            int delta = 2 * (s.cost[a] + s.cost[b]);
                            int unrestricted = shift(s.pair_weights[a][b], delta);
                            int avoiding = shift(s.query(pair_code(a, b), bit_at(idx[p])), delta);
                            code[p] = 32 * unrestricted + avoiding;
                        }
                        bool high = s.degree[i] == 5;
                        sort(code.begin() + int(high), code.end());
                        unsigned key = unsigned(high);
                        for (unsigned c : code)
                            key = (key << 10) | c;
                        auto found = probed.find(key);
                        if (found != probed.end()) {
                            if (found->second)
                                return true;
                            continue;
                        }
                        State q;
                        q.n = 3;
                        for (int a = 0; a < 3; ++a) {
                            q.degree[a] = 4 + int(high && a == 0);
                            for (int b = 0; b < a; ++b) {
                                int k = 3 - a - b;
                                q.pair_weights[a][b] = q.pair_weights[b][a] = code[k] >> 5;
                                q.base[a][b][bit_at(k)] = q.base[b][a][bit_at(k)] = code[k] & 31;
                            }
                        }
                        probing = true;
                        budget = 200;
                        bool done = true;
                        try {
                            q.visit(0);
                        } catch (DeadEnd) {
                            done = false;
                        }
                        probing = false;
                        probed.emplace(key, done);
                        if (done) {
                            ++probe_wins;
                            return true;
                        }
                    }
    return false;
}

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
        if (skipped.contains(key))
            continue;
        const size_t checkpoint = pending.size();
        pending.push_back(key);
        registry.insert(key);
        try {
            t.expand(depth);
            return true;
        } catch (DeadEnd) {
            if (n == 4)
                throw;
            while (pending.size() > checkpoint) {
                registry.erase(pending.back());
                pending.pop_back();
            }
            skipped.insert(key);
            ++stats.failed;
        }
    }
    if (n == 4)
        throw DeadEnd{};
    ++stats.larger;
    return false;
}
void State::expand(int depth) {
    require(n < B, "terminal capacity");
    stats.height = max(stats.height, depth);
    stats.width = max(stats.width, n);
    Step engine{*this, depth, 0, 0, 0, 0};
    engine.all();
}
void State::visit(int depth) {
    ++stats.states;
    if (stats.states % 1000000 == 0)
        cerr << "visits " << stats.states << " stored " << registry.size() << " rejected "
             << skipped.size() << " enlarged " << stats.larger << "\n";
    if (probing && (--budget < 0 || depth >= 5))
        throw DeadEnd{};
    require(depth < MAX_DEPTH, "depth limit");
    require(n >= 2, "missing terminal");
    int low = *min_element(degree.begin(), degree.begin() + n);
    require(count(degree.begin(), degree.begin() + n, low) >= 2, "unique minimum");
    if (finish())
        return;
    if (!auxiliary && !probing) {
#ifndef NO_PROBE
        if (test_three(*this))
            return;
#endif
        if (low <= 3 && n >= 4 && project(depth))
            return;
    }
    expand(depth);
}
void report(const string &label) {
    cout << "PASS " << label << " states=" << stats.states << " stars=" << stats.stars
         << " hitsets=" << stats.hits << " resets=" << stats.resets << " aligned=" << stats.aligned
         << " triads=" << stats.triads << " cached=" << registry.size()
         << " reused=" << stats.reused << " rejected=" << stats.failed
         << " enlarged=" << stats.larger << " probes=" << probed.size() << " proven=" << probe_wins
         << " depth=" << stats.height << " width=" << stats.width << "\n"
         << flush;
}
int main(int argc, char **argv) {
    try {
        for (int i = 0; i < 5; ++i)
            for (int j = 0; j < 5; ++j) {
                State t;
                t.n = 3;
                t.cost[0] = i;
                t.cost[1] = j;
                for (int x = 0; x < 3; ++x) {
                    t.degree[x] = 3;
                    for (int y = 0; y < x; ++y)
                        t.pair_weights[x][y] = t.pair_weights[y][x] = 28;
                }
                t.base[0][1][4] = t.base[1][0][4] = 28;
                t.visit(0);
            }
        report("aligned triple");
        stats = Stats{};
        auxiliary = false;
        for (int i = 0; i < 5; ++i)
            for (int j = i; j < 5; ++j)
                for (int l = j; l < 5; ++l)
                    if ((i + j + l) % 5) {
                        State t;
                        t.n = 3;
                        int r[] = {i, j, l};
                        for (int x = 0; x < 3; ++x) {
                            t.degree[x] = 2;
                            t.cost[x] = (5 - r[x]) % 5;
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
        if (argc > 1) {
            ofstream trace(argv[1]);
            for (const auto &record : registry) {
                trace << "K";
                for (auto c : record)
                    trace << " " << int(c);
                trace << "\n";
            }
            map<unsigned, bool> ordered(probed.begin(), probed.end());
            for (const auto &[key, accepted] : ordered)
                trace << "T " << key << " " << accepted << "\n";
            trace.close();
            if (!trace)
                throw runtime_error("cannot export records");
        }
        report("k=5 degree=6");
    } catch (DeadEnd) {
        cerr << "INCOMPLETE extinction, visits " << stats.states << "\n";
        return 1;
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << "\n";
        return 1;
    }
}
