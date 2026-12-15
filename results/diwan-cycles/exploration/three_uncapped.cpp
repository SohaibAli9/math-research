// Independent terminal calculation. No graph paths are enumerated here.
// Pull a requested family of disjoint paths back across the last added star.
// C++20. Fails explicitly if a bound or a logical invariant is violated.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <stdexcept>
#include <unordered_map>
#include <vector>
using namespace std;

using Word = uint64_t;
using Set = unsigned;
constexpr int B = 12;
constexpr int MAX_DEPTH = 80;
int K, ALL;
Word calls, hits_examined, stars, signature_count, memo_hits, repeated, limit;

int width, height;
using Signature = array<unsigned char, 31>;
set<Signature> registry;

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
            require(n == 3, "initial size");
            // Only a single edge with the other vertex forbidden is possible.
            return 1;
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

    // Enumerate the allowed potential, unit, and terminal
    // relabellings. Raw signatures are compared, without hash-based equality.
    Signature key() {
        require(K == 4 && n == 4, "signature called outside 2233");
        int paths[4][4][16]{}, joint[4][4]{};
        for (int i = 0; i < 4; ++i)
            for (int j = 0; j < i; ++j) {
                for (Set z = 0; z < 16; ++z)
                    if (!(z & (bit_at(i) | bit_at(j))))
                        paths[i][j][z] = paths[j][i][z] = query(pair_code(i, j), z);
                Set other = 15 ^ (bit_at(i) | bit_at(j));
                int x = next_index(other), y = next_index(other);
                joint[i][j] = joint[j][i] = query(pair_code(i, j) | pair_code(x, y));
            }
        Signature best;
        best.fill(255);
        array<int, 4> order = {0, 1, 2, 3};
        do {
            if (degree[order[0]] != 2 || degree[order[1]] != 2)
                continue;
            for (int u : {1, 3})
                for (int constant : {0, 1}) {
                    int negated[16]{};
                    for (int r = 0; r < 4; ++r)
                        for (int bits = 0; bits < 16; ++bits)
                            if (bits & (1 << r))
                                negated[bits] |= 1 << ((u * r) % 4);
                    for (int flips = 0; flips < 8; ++flips) {
                        int pos = 0, delta[4]{};
                        Signature now;
                        for (int i = 0; i < 4; ++i) {
                            int h = u * cost[order[i]] + constant;
                            now[pos++] = h & 1;
                            delta[i] = ((16 - h / 2) + 2 * ((flips >> i) & 1)) % 4;
                        }
                        for (int i = 0; i < 4; ++i)
                            for (int j = 0; j < i; ++j) {
                                int x = order[i], y = order[j];
                                for (Set z = 0; z < 16; ++z)
                                    if (!(z & (bit_at(i) | bit_at(j)))) {
                                        Set ban = 0;
                                        for (int l = 0; l < 4; ++l)
                                            if (z & bit_at(l))
                                                ban |= bit_at(order[l]);
                                        now[pos++] = shift(negated[paths[x][y][ban]],
                                                           constant + delta[i] + delta[j]);
                                    }
                            }
                        for (int i = 1; i < 4; ++i)
                            now[pos++] =
                                shift(negated[joint[order[0]][order[i]]],
                                      2 * constant + delta[0] + delta[1] + delta[2] + delta[3]);
                        require(pos == int(now.size()), "key length");
                        best = min(best, now);
                    }
                }
        } while (next_permutation(order.begin(), order.end()));
        require(best[0] < 2, "empty orbit");
        return best;
    }

    void visit(int depth);
};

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
            require(mask && mask != ALL, "center mask");
            t.pair_weights[center][i] = t.pair_weights[i][center] = mask;
            for (int j = 0; j < i; ++j) {
                int bits = t.pull(pair_code(i, j), 0);
                if (bits == ALL)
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
            if ((indirect[x] | shift(1, t + gain[x])) == ALL)
                continue;
            // One direct path through the new vertex can close the pair.
            bool ok = true;
            for (Set prior = (bit_at(x) - 1) & selected & retained; prior;) {
                int y = next_index(prior);
                if ((s.pair_weights[x][y] | shift(1, t + single[y] + gain[x] + gain[y] - g)) ==
                    ALL) {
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
            ++stars;
            require(h <= K, "realizable star extinguished every terminal");
            for (Set r = retained; r;) {
                int x = next_index(r);
                int mask = 0;
                for (Set others = selected & ~bit_at(x); others;) {
                    int y = next_index(others);
                    mask |= shift(s.pair_weights[x][y], gain[y]);
                }
                if (mask == ALL)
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
            int twos = 0;
            for (int i = 0; i < s.n; ++i) {
                int d = s.degree[i] + int(bool(mask & bit_at(i)));
                h = min(h, d);
                twos += int(d == 2);
                if (d <= K)
                    retained |= bit_at(i);
            }
            if (false && popcount(mask) > h)
                continue;
            if (twos >= 2) {
                ++repeated;
                continue;
            }
            ++hits_examined;
            selected = mask;
            int first = countr_zero(mask);
            gain[first] = 0;
            for (g = 0; g < K; ++g)
                extend(mask ^ bit_at(first));
        }
    }
};

void State::visit(int depth) {
    ++calls;
    if (limit && calls > limit)
        throw runtime_error("node limit");
    require(depth < MAX_DEPTH, "depth limit");
    require(n >= 2, "missing terminal");
    int h = *min_element(degree.begin(), degree.begin() + n);
    require(count(degree.begin(), degree.begin() + n, h) >= 2, "unique minimum");
    if (K == 4 && h == 2 && n >= 4 && count(degree.begin(), degree.begin() + n, 2) == 2 &&
        count(degree.begin(), degree.begin() + n, 3) >= 2) {
        // Retain the two cap-2 terminals and the first two cap-3 terminals.
        int pos = 0, taken = 0;
        for (int i = 0; i < n; ++i) {
            if (degree[i] != 2 && !(degree[i] == 3 && taken++ < 2))
                continue;
            degree[pos] = degree[i];
            cost[pos] = cost[i];
            old[pos] = old[i];

            ++pos;
        }
        // Recompute the small matrix using its original terminal indices.
        n = pos;
        require(n == 4 && degree[n - 1] == 2, "invalid 2233 projection");
        for (int i = 1; i < n; ++i)
            for (int j = 0; j < i; ++j)
                pair_weights[i][j] = pair_weights[j][i] = pull(pair_code(i, j), 0);
        if (!registry.insert(key()).second) {
            ++memo_hits;
            return;
        }
        ++signature_count;
    }
    height = max(height, depth);
    width = max(width, n);

    if (calls % 1000000 == 0)
        cerr << "nodes " << calls << " signatures " << registry.size() << '\n';
    Step engine{*this, depth, 0, 0, 0, 0};
    engine.all();
}

int main(int argc, char **argv) {
    try {
        if (argc < 2 || argc > 3 || (string(argv[1]) != "3" && string(argv[1]) != "4"))
            throw invalid_argument("usage: linkages k [node-limit]");
        K = stoi(argv[1]);
        require(K == 3 || K == 4, "choose k=3 or k=4");
        ALL = (1 << K) - 1;

        if (argc >= 3)
            limit = stoull(argv[2]);

        for (int i = 0; i < K; ++i)
            for (int j = i; j < K; ++j)
                for (int l = j; l < K; ++l) {
                    if ((i + j + l) % K == 0)
                        continue;

                    State q;
                    q.n = 3;
                    int t[3] = {i, j, l};
                    for (int x = 0; x < 3; ++x) {
                        q.degree[x] = 2;
                        q.cost[x] = (K - t[x]) % K;
                        for (int y = 0; y < x; ++y)
                            q.pair_weights[x][y] = q.pair_weights[y][x] = 1 | (1 << t[3 - x - y]);
                    }
                    q.visit(0);
                    cerr << "triangle " << i << j << l << " total states " << calls
                         << " signatures " << registry.size() << '\n';
                }
        require(calls > 0, "no root triangles");
        cout << "PASS k=" << K << " states=" << calls << " stars=" << stars
             << " hitsets=" << hits_examined << " resets=" << repeated
             << " signatures=" << signature_count << " cache_hits=" << memo_hits
             << " max_depth=" << height << " max_width=" << width << '\n';
        return 0;
    } catch (const exception &e) {
        cerr << "INCOMPLETE: " << e.what() << ", states=" << calls << " stars=" << stars
             << " signatures=" << signature_count << " cache_hits=" << memo_hits << '\n';
        return 1;
    }
}
