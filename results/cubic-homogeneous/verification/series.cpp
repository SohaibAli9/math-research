// Finite closure for SERIES.md. A row is indexed by (left exterior,
// first vertex), a column by (last vertex, right exterior). The two
// entries of each pair must differ. A single wire is the identity.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;

using Relation = array<uint16_t, 12>;
int first[12], last[12], code[4][4];
Relation wire;
int good[4][4][4];

void setup() {
    int size = 0;
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            if (i != j) {
                first[size] = i;
                last[size] = j;
                code[i][j] = size;
                wire[size] = 1u << size;
                ++size;
            }
    for (int i = 0; i < 4; i++)
        for (int j = 0; j < 4; j++)
            for (int k = 0; k < 4; k++)
                good[i][j][k] = popcount((1u << i) | (1u << j) | (1u << k)) == 2;
}
enum Menu { X0, X1, L0, L1, F, U, P };
bool offers(Menu m, int x, int b) {
    if (x == b)
        return false;
    switch (m) {
    case X0:
        return x == 0;
    case X1:
        return x == 1;
    case L0:
        return b != 0;
    case L1:
        return b != 1;
    case F:
        return x >= 2;
    case U:
        return true;
    case P:
        return b < 2;
    }
    throw runtime_error("menu");
}
bool allowed(Menu m, int a, int b, int c) {
    if (a == b || b == c)
        return false;
    for (int h = 0; h < 4; h++)
        if (offers(m, h, b) && good[a][h][c])
            return true;
    return false;
}
Relation atom(Menu m) {
    Relation out{};
    for (int i = 0; i < 12; i++)
        for (int j = 0; j < 12; j++)
            if (last[i] == first[j] && allowed(m, first[i], last[i], last[j]))
                out[i] |= 1u << j;
    return out;
}
Relation series(const Relation &a, const Relation &b) {
    Relation out{};
    for (int i = 0; i < 12; i++)
        for (unsigned q = a[i]; q; q &= q - 1)
            out[i] |= b[countr_zero(q)];
    return out;
}
Relation parallel_join(const Relation &a, const Relation &b) {
    Relation out{};
    for (int s = 0; s < 4; s++)
        for (int t = 0; t < 4; t++) {
            // Both branches start at s and end at t. On the first branch s
            // sees i and t sees k. On the second they see j and l.
            int left[3], right[3], p = 0, q = 0;
            for (int c = 0; c < 4; c++) {
                if (c != s)
                    left[p++] = c;
                if (c != t)
                    right[q++] = c;
            }
            for (int i : left)
                for (int j : left) {
                    auto r = a[code[s][i]], w = b[code[s][j]];
                    for (int k : right)
                        if (r >> code[k][t] & 1)
                            for (int l : right)
                                if (w >> code[l][t] & 1)
                                    for (int x : left)
                                        if (good[x][i][j])
                                            for (int y : right)
                                                if (good[y][k][l])
                                                    out[code[x][s]] |= 1u << code[t][y];
                }
        }
    return out;
}
// Add the deleted root of the block. The outgoing menu offers x
// to the external vertex of colour b when the other two neighbours
// of the root can be given suitable colours i,j.
unsigned root_menu(const Relation &r) {
    unsigned result = 0;
    for (int x = 0; x < 4; x++)
        for (int b = 0; b < 4; b++)
            if (x != b)
                for (int i = 0; i < 4; i++)
                    if (i != x)
                        for (int j = 0; j < 4; j++)
                            if (x != j && good[b][i][j] && (r[code[x][i]] >> code[j][x] & 1))
                                result |= 1u << code[x][b];
    return result;
}
bool serves(unsigned actual, Menu promised) {
    for (int a = 0; a < 4; a++)
        for (int b = 0; b < 4; b++)
            for (int c = 0; c < 4; c++)
                if (allowed(promised, a, b, c)) {
                    bool ok = false;
                    for (int x = 0; x < 4; x++)
                        if (x != b && good[a][x][c] && (actual >> code[x][b] & 1))
                            ok = true;
                    if (!ok)
                        return false;
                }
    return true;
}

enum Test { Literal, Soft, Release, AtRelease, TwoPorts };
struct Entry {
    Relation table;
    int tag;
    bool single; // The one-vertex network cannot be closed against a simple root.
    bool alive = true;
};
bool dominates(const Entry &a, const Entry &b) {
    if (a.tag != b.tag || a.single != b.single)
        return false;
    for (int i = 0; i < 12; i++)
        if (a.table[i] & ~b.table[i])
            return false;
    return true;
}
struct Checker {
    Test test;
    vector<Entry> pool;
    vector<size_t> basis;
    explicit Checker(Test t) : test(t) {}
    int label(Menu m) const {
        switch (test) {
        case Literal:
            return m == X0;
        case Soft:
            return m == F ? int(U) : int(m);
        case Release:
            return m == P;
        case AtRelease:
            return 0;
        case TwoPorts:
            return 1;
        }
        throw runtime_error("test");
    }
    int merge(int a, int b) const {
        switch (test) {
        case Literal:
            return a || b;
        case Soft:
            return a == b ? a : int(U);
        case Release:
        case TwoPorts:
            return a + b;
        case AtRelease:
            return 0;
        }
        throw runtime_error("test");
    }
    bool passed(const Entry &e) const {
        if (e.single)
            return true;
        unsigned q = root_menu(e.table);
        switch (test) {
        case Literal:
            return !e.tag || serves(q, X0);
        case Soft:
            return serves(q, Menu(e.tag));
        case Release:
            return !e.tag || serves(q, U) || (serves(q, X0) && serves(q, X1));
        case AtRelease:
            for (int j = 0; j < 12; j++)
                if (first[j] < 2 && (q >> j & 1))
                    return true;
            return false;
        case TwoPorts:
            for (int j = 0; j < 12; j++)
                if (last[j] == 0 && (q >> j & 1))
                    return true;
            return false;
        }
        throw runtime_error("test");
    }
    void add(Entry e) {
        for (auto j : basis)
            if (dominates(pool[j], e))
                return;
        if (!passed(e))
            throw runtime_error("root test failed");
        erase_if(basis, [&](size_t j) {
            if (!dominates(e, pool[j]))
                return false;
            pool[j].alive = false;
            return true;
        });
        basis.push_back(pool.size());
        pool.push_back(e);
    }
    void run(const vector<Menu> &alphabet) {
        for (auto m : alphabet)
            add({atom(m), label(m), true});
        for (size_t j = 0; j < pool.size(); j++) {
            if (!pool[j].alive)
                continue;
            Entry a = pool[j];
            add({parallel_join(a.table, wire), a.tag, false});
            // Iterate over a snapshot. Later insertions get their own turn.
            for (size_t k : vector<size_t>(basis))
                if (k <= j) {
                    Entry b = pool[k];
                    int t = merge(a.tag, b.tag);
                    if ((test == Release || test == TwoPorts) && t > 1)
                        continue;
                    add({series(a.table, b.table), t, false});
                    add({series(b.table, a.table), t, false});
                    add({parallel_join(a.table, b.table), t, false});
                }
        }
        cout << "PASS block test " << int(test) + 1 << " registered=" << pool.size()
             << " retained=" << basis.size() << endl;
    }
};
int main() {
    setup();
    Checker(Literal).run({X0, X1, F});
    Checker(Soft).run({L0, L1, F});
    Checker(Release).run({L0, L1, P});
    Checker(AtRelease).run({X0, X1, F});
    Checker(TwoPorts).run({X0});
}
