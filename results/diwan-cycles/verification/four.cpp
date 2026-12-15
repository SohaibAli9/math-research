// Generate closed tables for both groups of order four.
// Pull a requested family of disjoint paths back across the last added star.
// C++20. Fails explicitly if a bound or a logical invariant is violated.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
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
constexpr int K = 4, ALL = 15;
using Signature = array<unsigned char, 35>;
struct Stats {
    Word states = 0, stars = 0, hits = 0, resets = 0, aligned = 0, triads = 0, reused = 0,
         failed = 0, larger = 0;
    int width = 0, height = 0;
} stats;
set<Signature> registry, skipped;
vector<Signature> pending;
struct DeadEnd {};
bool klein = false;
int add(int a, int b) {
    return klein ? (a ^ b) : (a + b) % 4;
}
int neg(int a) {
    return klein ? a : (4 - a) % 4;
}

void require(bool ok, const char *reason) {
    if (!ok)
        throw runtime_error(reason);
}

int shift(int bits, int offset) {
    int out = 0;
    for (int i = 0; i < 4; i++)
        if (bits >> i & 1)
            out |= 1 << add(i, offset);
    return out;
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
                mask |= shift(prev->query(plain, forbidden | (bit_at(x) & ~bead)),
                              add(gain[x], single[x]));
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
                    int extra = add(add(gain[p], gain[q]), neg(cost[v]));
                    if (p == x) {
                        no |= bit_at(x) & ~bead;
                        extra = add(extra, single[x]);
                    } else
                        sub |= pair_code(p, x);
                    if (q == y) {
                        no |= bit_at(y) & ~bead;
                        extra = add(extra, single[y]);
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
                if (r == 3 && min(degree[i], degree[j]) <= 3) {
                    for (int z = 0; z < n; ++z)
                        if (i != z && j != z && degree[z] <= 3) {
                            int a = ALL ^ pair_weights[i][z], b = ALL ^ pair_weights[j][z];
                            if (!has_single_bit(unsigned(a)) || !has_single_bit(unsigned(b)))
                                continue;
                            int w = add(add(countr_zero(unsigned(a)), countr_zero(unsigned(b))),
                                        neg(cost[z]));
                            if (((p & bit_at(w)) == 0) ||
                                (query(pair_code(i, j), bit_at(z)) & bit_at(w))) {
                                ++stats.triads;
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
        Signature best;
        best.fill(127);
        array<int, 4> order = {0, 1, 2, 3};
        do {
            if (degree[order[0]] > degree[order[1]] || degree[order[1]] > degree[order[2]] ||
                degree[order[2]] > degree[order[3]])
                continue;
            Signature out{};
            int pos = 0;
            for (int i : order)
                out[pos++] = degree[i];
            for (int i : order)
                out[pos++] = cost[i];
            for (int i = 1; i < 4; i++)
                for (int j = 0; j < i; ++j) {
                    int a = order[i], b = order[j];
                    for (int s = 0; s < 16; ++s)
                        if (!(s & ((1 << i) | (1 << j)))) {
                            int forbid = 0;
                            for (int t = 0; t < 4; ++t)
                                if (s >> t & 1)
                                    forbid |= 1 << order[t];
                            out[pos++] = base[a][b][forbid];
                        }
                }
            for (int j = 1; j < 4; ++j) {
                int mask = (1 << order[0]) | (1 << order[j]);
                if (!(mask & 1))
                    mask ^= 15;
                out[pos++] = joint[countr_zero(unsigned(mask ^ 1))];
            }
            require(pos == 35, "key");
            best = min(best, out);
        } while (next_permutation(order.begin(), order.end()));
        return best;
    }
    void load(const Signature &key) {
        n = 4;
        for (int i = 0; i < 4; i++) {
            degree[i] = key[i];
            cost[i] = key[4 + i];
        }
        int t = 8;
        for (int i = 1; i < 4; ++i)
            for (int j = 0; j < i; ++j) {
                for (int z = 0; z < 16; ++z)
                    if (!(z & (bit_at(i) | bit_at(j))))
                        base[i][j][z] = base[j][i][z] = key[t++];
                pair_weights[i][j] = pair_weights[j][i] = base[i][j][0];
            }
        for (int j = 1; j <= 3; ++j)
            joint[j] = key[t++];
        require(t == 35, "stored signature");
    }
    void expand(int depth);
    bool project(int depth);
    void visit(int depth);
};

bool enough(int bits, int x, int y) {
    return popcount(unsigned(bits)) >= min(4, max(x, y) + 1);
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
                mask |= shift(1, add(single[x], gain[x]));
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
            if (enough(indirect[x] | shift(1, add(t, gain[x])), h, s.degree[x] + 1))
                continue;
            // Use one direct spoke and then an old path avoiding the old
            // position of x only when it coincides with the retained position.
            bool ok = true;
            for (Set r = retained & ~bit_at(x); r;) {
                int y = next_index(r);
                int bits = s.pair_weights[x][y];
                if (y < x && (selected & bit_at(y)))
                    bits |= shift(1, add(add(t, single[y]), add(add(gain[x], gain[y]), neg(g))));
                for (Set q = selected & ~(bit_at(x) | bit_at(y)); q;) {
                    int j = next_index(q);
                    int extra = s.query(pair_code(j, y), t == s.cost[x] ? bit_at(x) : 0);
                    bits |= shift(extra, add(add(gain[x], gain[j]), add(t, neg(g))));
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
                if (shift(s.pair_weights[x][y], add(add(a, gain[y]), neg(g))) & 1) {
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
                lows += int(d == 2);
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
            State sorted;
            sorted.load(key);
            sorted.expand(depth);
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
    if (depth > 34 || n >= B)
        throw DeadEnd{};

    require(n >= 2, "missing terminal");
    int low = *min_element(degree.begin(), degree.begin() + n);
    require(count(degree.begin(), degree.begin() + n, low) >= 2, "unique minimum");
    if (finish())
        return;
    if (low <= 3 && n >= 4 && project(depth))
        return;
    stats.height = max(stats.height, depth);
    stats.width = max(stats.width, n);
    Step engine{*this, depth, 0, 0, 0, 0};
    engine.all();
}

int main(int argc, char **argv) {
    try {
        if (argc != 3 || (string(argv[1]) != "cyclic" && string(argv[1]) != "klein"))
            throw invalid_argument("usage: four {cyclic|klein} OUTPUT");
        klein = string(argv[1]) == "klein";
        for (int l = 1; l <= (klein ? 1 : 2); ++l) {
            State t;
            t.n = 3;
            int r[] = {0, 0, l};
            for (int x = 0; x < 3; ++x) {
                t.degree[x] = 2;
                t.cost[x] = neg(r[x]);
                for (int y = 0; y < x; ++y) {
                    int z = 3 - x - y;
                    t.pair_weights[x][y] = t.pair_weights[y][x] = 1 | bit_at(r[z]);
                    t.base[x][y][bit_at(z)] = t.base[y][x][bit_at(z)] = 1;
                }
            }
            t.visit(0);
        }
        ofstream table(argv[2], ios::binary);
        table << "DIWAN4 " << argv[1] << "\n";
        for (auto &row : registry) {
            for (auto b : row)
                table.put(char(33 + b));
            table.put('\n');
        }
        table.close();
        require(bool(table), "certificate write");
        cout << "PASS " << argv[1] << " threshold=5 visits=" << stats.states
             << " stars=" << stats.stars << " records=" << registry.size()
             << " rejected=" << skipped.size() << " enlarged=" << stats.larger
             << " depth=" << stats.height << " width=" << stats.width << "\n";
    } catch (DeadEnd) {
        cerr << "INCOMPLETE " << stats.states << " depth " << stats.height << " width "
             << stats.width << "\n";
        return 1;
    } catch (const exception &e) {
        cerr << "INCOMPLETE " << e.what() << "\n";
        return 1;
    }
}
