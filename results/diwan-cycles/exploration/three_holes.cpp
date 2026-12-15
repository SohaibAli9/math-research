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
int K=5,ALL=31,R=3; Word cap=0;
using Signature = array<unsigned char, 31>;
struct Stats {
    Word states = 0, stars = 0, hits = 0, resets = 0, aligned = 0, triads = 0, reused = 0,
         failed = 0, larger = 0;
    int width = 0, height = 0;
} stats;
set<Signature> registry, skipped;
vector<Signature> pending;
struct DeadEnd {};
bool auxiliary = true; int base_degree=12;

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


    bool finish(){
        for(int i=1;i<n;++i)for(int j=0;j<i;++j){
            int p=pair_weights[i][j],r=popcount(unsigned(p));
            if(r==K-1 && min(degree[i],degree[j])<=5){
                for(int z=0;z<n;++z)if(i!=z && j!=z && degree[z]<=5){
                    int a=ALL^pair_weights[i][z], b=ALL^pair_weights[j][z];
                    if(!has_single_bit(unsigned(a)) || !has_single_bit(unsigned(b)))continue;
                    int w=(countr_zero(unsigned(a))+countr_zero(unsigned(b))+K-cost[z])%K;
                    if(((p&bit_at(w))==0) || (query(pair_code(i,j),bit_at(z))&bit_at(w)))return true;
                }
            }
            if(r==K-2 && max(degree[i],degree[j])<=4){
                for(int z=0;z<n;++z)if(z!=i&&z!=j&&degree[z]<=4){
                    int a=0,b=0;
                    for(;a<K && shift(p,a)!=pair_weights[i][z];++a){}
                    for(;b<K && shift(p,b)!=pair_weights[j][z];++b){}
                    if(a!=K && b!=K && query(pair_code(i,j),bit_at(z))==p)return true;
                }
            }
        }
        return false;
    }
    void dump()const{
        for(int i=0;i<n;++i){
            cerr<<degree[i]<<" a"<<cost[i]<<" |";
            for(int j=0;j<n;++j)cerr<<" "<<pair_weights[i][j];
            cerr<<"\n";
        }
    }
    void visit(int depth);
};

bool enough(int bits,int x,int y){
    return popcount(unsigned(bits))>=K-(max(x,y)<=3?2:max(x,y)<=4?1:0);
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
        try{t.visit(dep + 1);}catch(...){s.dump();cerr<<"hit "<<selected<<" g="<<g<<" ";for(Set t=selected;t;){int u=next_index(t);cerr<<u<<":"<<gain[u]<<"/"<<single[u]<<" ";}cerr<<"\n";throw;}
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
            if (h > 6){cerr<<"end selected "<<selected<<" g="<<g<<" ";for(Set a=selected;a;){int u=next_index(a);cerr<<u<<":"<<gain[u]<<" ";}cerr<<"\n";s.dump();throw DeadEnd{};}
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
            h = 7;
            retained = 0;
            int lows = 0;
            for (int i = 0; i < s.n; ++i) {
                int d = s.degree[i] + int(bool(mask & bit_at(i)));
                h = min(h, d);
                lows += int(d == (auxiliary ? 3 : 2));
                if (d <= 6)
                    retained |= bit_at(i);
            }
            if (popcount(mask) > h-3+base_degree)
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


void State::visit(int depth){
    ++stats.states;
    if(cap && stats.states>cap)throw runtime_error("node limit");
    if(stats.states%500000==0)cerr<<"nodes "<<stats.states<<" stars "<<stats.stars<<"\n";
    require(n>=2 && n<B,"terminal capacity");
    require(depth<15,"depth");
    int low=*min_element(degree.begin(),degree.begin()+n);
    require(count(degree.begin(),degree.begin()+n,low)>=2,"unique minimum");
    for(int i=1;i<n;++i)for(int j=0;j<i;++j)
        require(popcount(unsigned(pair_weights[i][j]))>=R,"lost base rank");
    if(finish()){++stats.triads;return;}
    stats.height=max(stats.height,depth);
    stats.width=max(stats.width,n);
    Step engine{*this,depth,0,0,0,0};
    engine.all();
}
int main(int argc,char **argv){
    try{
        if(argc<3)throw invalid_argument("usage: order mask [limit] [u v]");
        K=stoi(argv[1]);require(K>=4&&K<=15,"order");
        int bits=stoi(argv[2]);ALL=(1<<K)-1;R=popcount(unsigned(bits));
        require(R>=2 && R+3==K && !(bits&1) && (bits&ALL)==bits,"input mask");
        if(argc>3)cap=stoull(argv[3]); if(argc>6)base_degree=stoi(argv[6]);
        for(int i=0;i<K;++i)for(int j=i;j<K;++j){
            if(argc>5 && stoi(argv[4])>=0 && (stoi(argv[4])!=i || stoi(argv[5])!=j))continue;
            State t;t.n=3;
            t.cost[0]=i;t.cost[1]=j;
            for(int x=0;x<3;++x){
                t.degree[x]=3;
                for(int y=0;y<x;++y)t.pair_weights[x][y]=t.pair_weights[y][x]=bits;
            }
            t.base[0][1][4]=t.base[1][0][4]=bits;
            t.visit(0);
            cerr<<"passed "<<i<<","<<j<<" total states "<<stats.states<<" stars "<<stats.stars<<"\n";
        }
        require(stats.states!=0,"empty");
        cout<<"PASS k="<<K<<" rank="<<R<<" bits="<<bits<<" states="<<stats.states
            <<" stars="<<stats.stars<<" triads="<<stats.triads<<" resets="<<stats.resets
            <<" height="<<stats.height<<" width="<<stats.width<<"\n";
    }catch(DeadEnd){
        cerr<<"INCOMPLETE extinction, visits "<<stats.states<<"\n";
        return 1;
    }catch(const exception& e){
        cerr<<"INCOMPLETE "<<e.what()<<" visits "<<stats.states<<"\n";
        return 1;
    }
}
