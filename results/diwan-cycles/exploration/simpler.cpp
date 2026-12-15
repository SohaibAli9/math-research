// Experimental k=5 recurrence using the last-two-residue rule.
#include <algorithm>
#include <array>
#include <map>
#include <iomanip>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

#include <set>
#include <unordered_map>
namespace triples{using namespace std;
using Word = uint64_t;
using Set = unsigned;
constexpr int B = 12;
constexpr int MAX_DEPTH = 80;
constexpr int K=5,ALL=31;
Word calls, hits_examined, stars, signature_count, memo_hits, repeated, limit;

int width, height;
using Signature = array<unsigned char, 31>;
set<Signature> registry;

void require(bool ok, const char *reason) {
    if (!ok)
        throw reason;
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
            int x=countr_zero(pairs)/4;
            int y=mate(pairs,x);
            return blocked[x][y];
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

    int blocked[3][3]{};
    bool triumphant() {
       for(int z=0;z<n;++z)if(degree[z]<=4)
        for(int i=1;i<n;++i)if(i!=z && popcount(unsigned(pair_weights[i][z]))==4)
         for(int j=0;j<i;++j)if(j!=z && min(degree[i],degree[j])<=4 && popcount(unsigned(pair_weights[j][z]))==4 && popcount(unsigned(pair_weights[i][j]))==4){
            int w=(5 + countr_zero(unsigned(ALL^pair_weights[i][z]))+countr_zero(unsigned(ALL^pair_weights[j][z]))-cost[z])%5;
            if((((int)bit_at(w))&pair_weights[i][j])==0 || (query(pair_code(i,j),bit_at(z))&bit_at(w)))return true;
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
                if (bits == ALL || (max(t.degree[i],t.degree[j])<=3 && popcount(unsigned(bits))>=4))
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
            int m=indirect[x] | shift(1,t+gain[x]);
            if(m==ALL || (s.degree[x]<3 && popcount(unsigned(m))>=4))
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
                if (mask == ALL || (s.degree[x]+int(!!(selected&bit_at(x)))<=3 && popcount(unsigned(mask))>=4))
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
            if (popcount(mask) > h)
                continue;
            if (twos >= 2) {
                ++repeated;
                continue;
            }
            bool close=false;
            for(Set u=mask;u;){
               int i=next_index(u);
               for(Set v=u;v;){
                  int j=next_index(v);
                  if(min(s.degree[i],s.degree[j])<=3 && max(s.degree[i],s.degree[j])<=4 && popcount(unsigned(s.pair_weights[i][j]))>=4)close=true;
               }
            }
            if(close)continue;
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
        throw "node limit";
    require(depth < 5, "depth limit");
    require(n >= 2, "missing terminal");
    int h = *min_element(degree.begin(), degree.begin() + n);
    require(count(degree.begin(), degree.begin() + n, h) >= 2, "unique minimum");
    if(triumphant())return;
    height = max(height, depth);
    width = max(width, n);

    
    Step engine{*this, depth, 0, 0, 0, 0};
    engine.all();
}


unordered_map<unsigned int,unsigned char> finished;
Word lookups=0,expanded=0,proven=0,closed=0,proofcost=0;
bool wins(int *p,int *a,int high) {
 unsigned score[3];
 for(int i=0;i<3;++i)score[i]=unsigned((p[i]<<5)|a[i]);
 sort(score+high,score+3);
 unsigned key=((((high<<10)|score[0])<<10)|score[1])<<10|score[2];
 ++lookups;
 auto found=finished.find(key);
 if(found!=finished.end()){closed+=found->second;return found->second;}
 ++expanded;
 State q;q.n=3;
 for(int x=0;x<3;++x)q.degree[x]=4;
 if(high)q.degree[0]=5;
 for(int x=1;x<3;++x)for(int y=0;y<x;++y){
     int w=3-x-y;
     q.pair_weights[x][y]=q.pair_weights[y][x]=score[w]>>5;
     q.blocked[x][y]=q.blocked[y][x]=score[w]&31;
 }
 calls=0;
 limit=200;
 try{q.visit(0);}catch(const char* x){
    finished.emplace(key,0);
    return false;
 }
 finished.emplace(key,1);++proven;++closed;proofcost+=calls;return true;
}
void info(){
 cerr<<"triple lookups "<<lookups<<" expanded "<<expanded<<" proven "<<proven<<" closed "<<closed<<" proofcost "<<proofcost<<" stars "<<stars<<"\n";
}

}
using namespace std;
using U = uint32_t;
using L = uint64_t;
constexpr int N = 62;
constexpr int B = 15;
constexpr int k=5, full=31;
int top=0;
long long captures=0;
struct Stat {L called=0,expanded=0,stars=0,hitsets=0;};
map<string,Stat> stats;
void printstat(){triples::info();
for(auto [profile,s]:stats)
 cerr<<left<<setw(20)<<profile<<right<<setw(12)<<s.called<<setw(10)<<s.expanded<<setw(12)<<s.hitsets<<setw(14)<<s.stars<<"\n";
}
int D=7,depth_limit=13;
L limit=1000000;
L shields=0,triads=0,third=0;
int max_ret=6;
L nodes = 0, stars = 0, hitsets = 0, resets = 0;
unordered_set<string> memo,forbidden;
vector<string> memoed;
struct Failed{};
L attempts=0,fallbacks=0,exhausted=0;

L reused = 0;
int max_width = 0, max_depth = 0;

int mod(int x) {
    return (x + 100 * k) % k;
}
int rot(int m, int t) {
    int s = mod(t);
    return (m >> (k - s) | m << s) & full;
}
int bit(U &b) {
    int x = countr_zero(b);
    b &= b - 1;
    return x;
}
int bit(L &b) {
    int x = countr_zero(b);
    b &= b - 1;
    return x;
}

// A graph models simple paths, not walks. Only actual edges of the model appear.
int a[N]{}, edgecost[N][N]{};
L adj[N]{};
void add(int x, int y, int w) {
    edgecost[x][y] = edgecost[y][x] = mod(w);
    adj[x] |= 1ULL << y;
    adj[y] |= 1ULL << x;
}
void del(int x, int y) {
    adj[x] &= ~(1ULL << y);
    adj[y] &= ~(1ULL << x);
}
int paths(int x, int y, L avoid, int cost, int ans = 0) {
    if (adj[x] >> y & 1)
        ans |= 1 << mod(cost + a[y] + edgecost[x][y]);
    avoid |= 1ULL << x;
    L avail = adj[x] & ~avoid;
    while (avail && ans != full) {
        int z = bit(avail);
        ans = paths(z, y, avoid, mod(cost + a[z] + edgecost[x][z]), ans);
    }
    return ans;
}
int two(int x, int y, int z, int t, L seen, int cost, int ans = 0) {
    if (x == y)
        return ans | rot(paths(z, t, seen | (1ULL << t), a[z]), cost);
    L avail = adj[x] & ~(seen | (1ULL << z) | (1ULL << t));
    while (avail && ans != full) {
        int j = bit(avail);
        ans = two(j, y, z, t, seen | (1ULL << j), mod(cost + a[j] + edgecost[x][j]), ans);
    }
    return ans;
}
int times_mask(int m,int sign){
 int out=0;
 for(int i=0;i<5;++i)if(m>>i&1)out |= 1<<mod(i*sign);
 return out;
}
int needed(int d,int e){
 int y=max(d,e);
 return y<=D-4?3:y<=D-3?4:5;
}
bool enough(int mask,int d,int e){return popcount(U(mask))>=needed(d,e);}

struct Frame {
    int dep = 0, n = 0, m = 0;
    int x[B]{}, d[B]{}, p[B][B]{};
    int u[B]{}, f[B]{}, b[B]{}, g, h;
    Stat *sc=nullptr;
    void print(){
      cerr<<"depth "<<dep<<" nodes "<<nodes<<" n "<<n<<" m "<<m<<"\n";
      for(int i=0;i<m;++i){
        cerr<<" "<<i<<" @"<<x[i]<<" d="<<d[i]<<" a="<<a[x[i]]<<" p ";
        for(int j=0;j<m;++j)cerr<<setw(3)<<p[i][j];
        cerr<<"\n";
      }
      cerr<<"model ";for(int i=0;i<n;++i)cerr<<a[i];cerr<<" : ";
      for(int i=0;i<n;++i)for(int j=0;j<i;++j)if(adj[i]>>j&1)cerr<<j<<","<<i<<","<<edgecost[i][j]<<" ";
      cerr<<"\n";
    }
    int8_t avoid[B * B * B];
    int extra[B][B]{};
    U hit, keep;
    int raised(int i) const{return d[i]+int(hit>>i&1);}
    bool shield(int i,int j,L blocked,L seen,int limit,int r){
        L near=0;
        for(L rest=blocked;rest;)near|=adj[bit(rest)];
        L ends=(1ULL<<x[i])|(1ULL<<x[j]);
        if((near&ends)==ends)
            return popcount(U(paths(x[i],x[j],blocked|(1ULL<<x[j]),a[x[i]])))>=r;
        if(!limit)return false;
        for(L rest=near&~(seen|ends|blocked);rest;){
            int y=bit(rest);
            if(shield(i,j,blocked|(1ULL<<y),seen,limit-1,r))return true;
            seen|=1ULL<<y;
        }
        return false;
    }
    bool aligned(int x,int y){
        if(popcount(unsigned(x))!=3 || popcount(unsigned(y))!=3)return false;
        for(int i=0;i<5;++i)if(rot(x,i)==y)return true;
        return false;
    }

    bool triple(int i,int j,int z,int high) {
       int q[]={i,j,z};
       int P[3],A[3];
       for(int r=0;r<3;++r){
         int y=q[(r+1)%3],t=q[(r+2)%3];
         int val=paths(x[y],x[t],(1ULL<<x[q[r]])|(1ULL<<x[t]),a[x[y]]);
         int shift=-3*(a[x[y]]+a[x[t]]);
         P[r]=rot(p[y][t],shift);A[r]=rot(val,shift);
       }
       return triples::wins(P,A,high);
    }
    bool triples_win(){
       for(int i=0;i<m;++i)
        for(int j=1;j<m;++j)if(d[j]<=4 && i!=j)
         for(int z=0;z<j;++z)if(d[z]<=4 && i!=z && (d[i]==5 || i>j)){
            int a=popcount(U(p[i][j])),b=popcount(U(p[i][z])),c=popcount(U(p[j][z]));
            if(max({a,b,c})<4 || a+b+c<9)continue;
            if(triple(i,j,z,int(d[i]==5)))return true;
         }
       return false;
    }
    bool wins(){
        for(int i=1;i<m;++i)if(d[i]<=3)
         for(int j=0;j<i;++j)if(d[j]<=3 && popcount(U(p[i][j]))==3)
           for(int z=0;z<m;++z)if(i!=z && j!=z && d[z]<=3 && aligned(p[i][j],p[i][z]) && aligned(p[i][j],p[j][z]))
            if(paths(x[i],x[j],(1ULL<<x[z])|(1ULL<<x[j]),a[x[i]])==p[i][j]){++shields;return true;}
        for(int i=1;i<m;++i)for(int j=0;j<i;++j){
            int r=popcount(U(p[i][j]));
            if(r<3)continue;
            if(r==3 && max(d[i],d[j])>D-3)continue;
#ifdef SKIP_THREE
            if(r==3)continue;
#endif
            if(r==4 && min(d[i],d[j])>D-2)continue;
            for(int z=0;z<m;++z)if(z!=i&&z!=j&&d[z]<=D-6+r){
                if(r==4 && popcount(U(p[i][z]))==4 && popcount(U(p[j][z]))==4){
                    int w=mod(countr_zero(U(full^p[i][z]))+countr_zero(U(full^p[j][z]))-a[x[z]]);
                    if(w==countr_zero(U(full^p[i][j])) ||
                       (paths(x[i],x[j],(1ULL<<x[z])|(1ULL<<x[j]),a[x[i]])>>w&1)){
                        ++triads;return true;
                    }
                }
#ifndef SKIP_SHIELD
                if(shield(i,j,1ULL<<x[z],0,2,r)){++shields;return true;}
#endif
            }
        }
        return false;
    }
    bool record() {
        for (int i = 1; i < m; ++i)
            for (int j = 0; j < i; ++j) {
                p[i][j] = p[j][i] = paths(x[i], x[j], 1ULL << x[j], a[x[i]]);
                if (enough(p[i][j],d[i],d[j]))
                    return false;
                if (!p[i][j])
                    throw logic_error("disconnected");
            }
        return true;
    }
    string key4() {
        // Full matching information on four terminals: paths avoiding selected
        // other terminals and the three possible two-path linkages.
        int masks[4][4][16]{};
        int joint[4][4]{};
        for (int i = 1; i < 4; ++i)
            for (int j = 0; j < i; ++j) {
                for (int z = 0; z < 16; ++z)
                    if (!(z & ((1 << i) | (1 << j)))) {
                        L seen = 1ULL << x[j];
                        for (int l = 0; l < 4; ++l)
                            if (z >> l & 1)
                                seen |= 1ULL << x[l];
                        masks[i][j][z] = masks[j][i][z] =
                            z == 0 ? p[i][j] : paths(x[i], x[j], seen, a[x[i]]);
                    }
            }
        for (int i = 1; i < 4; ++i) {
            U rest = 14U ^ (1U << i);
            int j = bit(rest), l = bit(rest);
            joint[0][i] = joint[i][0] = joint[j][l] = joint[l][j] =
                two(x[0], x[i], x[j], x[l], 1ULL << x[0], a[x[0]]);
        }
        string best(31, 127);
        array<int, 4> order = {0, 1, 2, 3};
        do {
            if (d[order[0]]>d[order[1]] || d[order[1]]>d[order[2]] || d[order[2]]>d[order[3]])
                continue;
            for (int sign : {1,2,3,4})
                for (int h = 0; h < 1; ++h)
                    for (int flip = 0; flip < 1; ++flip) {
                        string key;
                        int t[4];
                        for (int i = 0; i < 4; ++i) {
                            int c = mod(sign * a[x[order[i]]] + h);
                            t[i] = mod(-3*c);
                            key += char(d[order[i]]);
                        }
                        for (int i = 1; i < 4; ++i)
                            for (int j = 0; j < i; ++j) {
                                int id[2], pos = 0;
                                for (int l = 0; l < 4; ++l)
                                    if (l != i && l != j)
                                        id[pos++] = order[l];
                                for (int y = 0; y < 4; ++y) {
                                    int z = ((y & 1) << id[0]) | (((y >> 1) & 1) << id[1]);
                                    key += char(rot(times_mask(masks[order[i]][order[j]][z], sign),
                                                    h + t[i] + t[j]));
                                }
                            }
                        for (int i = 1; i < 4; ++i)
                            key += char(rot(times_mask(joint[order[0]][order[i]], sign),
                                            2 * h + t[0] + t[1] + t[2] + t[3]));
                        if (key.size() != 31)
                            throw logic_error("incomplete signature");
                        if (key < best)
                            best = key;
                    }
        } while (next_permutation(order.begin(), order.end()));
        if (best[0] > 5)
            throw logic_error("missing signature");
        return best;
    }
    bool compress() {
        int minimum=*min_element(d,d+m);
        if(m<4 || minimum>=4)return false;
        if(m==4){
            string key=key4();
            if(forbidden.contains(key))throw Failed{};
            if(!memo.insert(key).second){++reused;return true;}
            memoed.push_back(key);
            return false;
        }
        vector<pair<int,int>> choices;
        for(int i=3;i<m;++i)for(int j=2;j<i;++j)
         for(int k=1;k<j;++k)for(int l=0;l<k;++l){
            int ids[]={i,j,k,l};
            int nm=0,score=0;
            for(int y=0;y<4;++y) {
                int u=ids[y];
                if(d[u]==minimum)++nm;
                score-=80*d[u];
                for(int z=0;z<y;++z)score+=popcount(U(p[u][ids[z]]));
            }
            if(nm>=2)choices.push_back({score,(1<<i)|(1<<j)|(1<<k)|(1<<l)});
         }
        sort(choices.rbegin(),choices.rend());
        for(auto [score,mask]:choices){
            Frame q;
            q.n=n;q.dep=dep;
            for(int i=0;i<m;++i)if(mask>>i&1){
                q.x[q.m]=x[i];q.d[q.m]=d[i];++q.m;
            }
            if(!q.record())throw logic_error("projected pair");
            string key=q.key4();
            if(memo.contains(key)){++reused;return true;}
            if(forbidden.contains(key))continue;
            size_t pos=memoed.size();
            L save[N];copy_n(adj,n,save);
            ++attempts;
            try{
                q.search();
                return true;
            }catch(Failed){
                ++fallbacks;
                copy_n(save,n,adj);fill(adj+n,adj+N,L(0));
                while(memoed.size()>pos){memo.erase(memoed.back());memoed.pop_back();}
                forbidden.insert(key);
            }
        }
        ++exhausted;
        return false;
    }

    bool quick(int i,int j,int ni,int nj){
       if(h>4 || min(raised(i),raised(j))>4)return false;
       if(popcount(U(ni))<4 || popcount(U(nj))<4)return false;
       if(popcount(U(p[i][j]))==4)return true;
       int target=mod(countr_zero(U(full^ni))+countr_zero(U(full^nj))-g);
       if(!(p[i][j]>>target&1))return false;
       int q=p[i][j];
       if(hit>>i&1)q|=extra[i][j];
       if(hit>>j&1)q|=extra[j][i];
       if((hit>>i&1)&&(hit>>j&1))q|=1<<mod(f[i]+f[j]+b[i]+b[j]-g);
       return popcount(U(q))>=4;
    }
    void apply() {
        for(U ii=keep;ii;){
            int i=bit(ii);
            int ni=u[i]|((hit>>i&1)?1<<mod(b[i]+f[i]):0);
            for(U jj=ii;jj;){
                int j=bit(jj);
                int nj=u[j]|((hit>>j&1)?1<<mod(b[j]+f[j]):0);
                if(false && quick(i,j,ni,nj))return;
            }
        }
        if (h >= D)
            throw Failed{};
        Frame q;
        q.dep = dep + 1;
        q.n = n + 1;
        a[n] = g;
        int ext[B]{};
        for (int i = 0; i < m; ++i) {
            ext[i] = x[i];
            if (hit >> i & 1) {
                if ((keep >> i & 1) && b[i] != a[x[i]]) {
                    ext[i] = q.n++;
                    a[ext[i]] = b[i];
                    add(x[i], ext[i], -b[i]);
                }
                add(n, ext[i], f[i] - g);
            }
            if (keep >> i & 1) {
                q.x[q.m] = ext[i];
                q.d[q.m++] = d[i] + (int)(hit >> i & 1);
            }
        }
        q.x[q.m] = n;
        q.d[q.m++] = h;
        if (q.record())
            try { q.search(); } catch (Failed){throw;} catch (...) { print();cerr<<"hit "<<hit<<" g "<<g<<" f/b";for(U u=hit;u;){int j=bit(u);cerr<<" "<<j<<":"<<f[j]<<"/"<<b[j];}cerr<<"\n"; throw; }
        for (int i = 0; i < m; ++i) {
            if (hit >> i & 1) {
                del(n, ext[i]);
                if (ext[i] != x[i])
                    del(x[i], ext[i]);
            }
        }
    }
    void choose(U rem) {
        if (!rem) {
            apply();
            return;
        }
        int i = bit(rem);
        for (int w = 0; w < k; ++w) {
            if (enough(u[i]|(1<<mod(f[i]+w)),raised(i),h))
                continue;
            bool grow = false;
#ifndef BASIC
            // Directly through the new vertex from i, then through an old
            // terminal z to j. When i has a nontrivial bead, a path can use
            // i's old location. Without a bead it must avoid that location.
            for (U s = keep & ~(1U << i); s;) {
                int j = bit(s);
                int mask = 0;
                for (U t = hit & ~((1U << i) | (1U << j)); t;) {
                    int z = bit(t);
                    int v = p[z][j];
                    if (w == a[x[i]]) {
                        auto &cache = avoid[(i * m + j) * m + z];
                        if (cache < 0)
                            cache = paths(x[z], x[j], (1ULL << x[j]) | (1ULL << x[i]), a[x[z]]);
                        v = cache;
                    }
                    mask |= rot(v, f[z]);
                }
                extra[i][j] = rot(mask, f[i] + w - g);
                int all = extra[i][j] | p[i][j];
                if (j < i && (hit >> j & 1)) {
                    all |= extra[j][i] | (1 << mod(f[i] + f[j] - g + w + b[j]));
                }
                if (enough(all,raised(i),raised(j))) {
                    grow = true;
                    break;
                }
            }
#else
            for (U s = hit & keep & ((1U << i) - 1); s;) {
                int j = bit(s);
                int y = mod(f[i] + f[j] - g + w + b[j]);
                if ((p[i][j] | (1 << y)) == full) {
                    grow = true;
                    break;
                }
            }
#endif
            if (!grow) {
                b[i] = w;
                choose(rem);
            }
        }
    }
    void fix(U rem) {
        if (!rem) {
            ++sc->stars;++stars;
            for (U s = keep; s;) {
                int i = bit(s);
                u[i] = 0;
                for (U t = hit & ~(1U << i); t;) {
                    int j = bit(t);
                    u[i] |= rot(p[i][j], f[j]);
                }
                if (enough(u[i],raised(i),h))
                    return;
            }
            if(h<=4)for(U s=keep;s;){
                int i=bit(s);
                if(popcount(U(u[i]))<4)continue;
                for(U q=s;q;){
                    int j=bit(q);if(min(raised(i),raised(j))>4)continue;
                    if(popcount(U(u[j]))>=4 && popcount(U(p[i][j]))>=4)return;
                }
            }
            if(h<=3)for(U s=keep&~hit;s;){
                int i=bit(s);
                if(d[i]>3)continue;
                for(U q=s;q;){
                    int j=bit(q);if(d[j]>3)continue;
                    if(aligned(p[i][j],u[i]) && aligned(p[i][j],u[j]))return;
                }
            }
            choose(keep & hit);
            return;
        }
        int i = bit(rem);
        for (int z = 0; z < k; ++z) {
            bool ok = true;
            for (U t = hit & ((1U << i) - 1); t;) {
                int j = bit(t);
                if (p[i][j] >> mod(g - z - f[j]) & 1) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                f[i] = z;
                fix(rem);
            }
        }
    }
    void search() {
        ++nodes;
        string prof;
        for(int i=0;i<m;++i)prof.push_back('0'+d[i]);
        sort(prof.begin(),prof.end());
        sc=&stats[prof];++sc->called;
        if(top && dep<=top && captures++<100)print();
        if(nodes==limit)print();
        if (nodes % 100000 == 0)
            cerr << "nodes " << nodes << " signatures " << memo.size() << " failed "<<forbidden.size()<<" unreduced "<<exhausted<<" depth "<<max_depth<<"\n";
        if(nodes>limit)throw runtime_error("node limit");
        if(wins())return;
        if(*max_element(d,d+m)>max_ret){
            int pos=0;
            for(int i=0;i<m;++i)if(d[i]<=max_ret){d[pos]=d[i];x[pos++]=x[i];}
            m=pos;
            if(!record())throw logic_error("rescan");
        }
        if(dep>=depth_limit)throw Failed{};
#ifndef SKIP_MEMO
        if (compress()) return;
#endif
        ++sc->expanded;max_width = max(max_width, m);
        max_depth = max(max_depth, dep);
        if (m >= B - 1 || n + m + 2 >= N)
            throw Failed{};
        fill_n(avoid, m * m * m, int8_t(-1));
        if (m < 2)
            throw logic_error("lost terminals");
        int minimum = *min_element(d, d + m);
        if (count(d, d + m, minimum) < 2)
            throw logic_error("unique minimum");
        for (U hh = (1U << m) - 1; hh; --hh) {
            if (popcount(hh) < 2)
                continue;
            hit = hh;
            h = D;
            keep = 0;
            int twos = 0;
            for (int i = 0; i < m; ++i) {
                int e = d[i] + (int)(hh >> i & 1);
                h = min(h, e);
                if (e < D)
                    keep |= 1U << i;
                if (e == 2)
                    ++twos;
            }
            if (h < popcount(hh))
                continue;
            if (twos >= 2) {
                ++resets;
                continue;
            } // new vertex is a third cap-2 terminal
            bool close=false;
            for(U q=hit;q;){
                int i=bit(q);if(raised(i)>=D)continue;
                for(U z=q;z;){
                    int j=bit(z);if(raised(j)>=D)continue;
                    int r=popcount(U(p[i][j]));
                    if((r>=4 && min(raised(i),raised(j))<=D-2 && h<=D-2) ||
                       (r>=3 && max(raised(i),raised(j))<=D-3 && h<=D-3)){
                        close=true;break;
                    }
                }
            }
            if(close){++third;continue;}
            ++sc->hitsets;++hitsets;
            int z = countr_zero(hit);
            f[z] = 0;
            for (g = 0; g < k; ++g) {
                fix(hit ^ (1U << z));
            }
        }
    }
};

int main(int argc, char **argv) {
    try {
        D=argc>1?stoi(argv[1]):7;
        if(D!=6 && D!=7)throw invalid_argument("target");
        max_ret=argc>2?stoi(argv[2]):D-1;
        if(argc>3)limit=stoull(argv[3]);
        if(argc>4)depth_limit=stoi(argv[4]); if(argc>5)top=stoi(argv[5]);
        for (int i = 0; i < k; ++i)
            for (int j = i; j < k; ++j)
                for (int l = j; l < k; ++l) {
                    if ((i + j + l) % k == 0)
                        continue;
                    a[0] = mod(-i);
                    a[1] = mod(-j);
                    a[2] = mod(-l);
                    add(0, 1, i + j);
                    add(1, 2, j + l);
                    add(2, 0, l + i);
                    Frame q;
                    q.n = q.m = 3;
                    for (int y = 0; y < 3; ++y) {
                        q.d[y] = 2;
                        q.x[y] = y;
                    }
                    if (!q.record())
                        throw logic_error("invalid initial triangle");
                    q.search();
                    cerr << "triangle " << i << j << l << " total states " << nodes
                         << " signatures " << memo.size() << "\n";
                    del(0, 1);
                    del(1, 2);
                    del(0, 2);
                }
        printstat();cout<<"D="<<D<<" early="<<third<<" shields="<<shields<<" triads="<<triads<<" ";
        cout << "EXHAUSTED k=" << k << " states=" << nodes << " stars=" << stars
             << " hitsets=" << hitsets << " resets=" << resets << " signatures=" << memo.size()
             << " cache_hits=" << reused << " max_depth=" << max_depth << " max_width=" << max_width
             << "\n";
        return 0;
    } catch(Failed){cerr<<"EXHAUSTION FAILURE "<<nodes<<" memo "<<memo.size()<<" bad "<<forbidden.size()<<"\n";return 1;} catch (const exception &e) {
        printstat();cerr << "INCOMPLETE: " << e.what() << ", states=" << nodes << " stars="<<stars<<" keys="<<memo.size()<<" triads="<<triads<<" shields="<<shields<<" depth="<<max_depth<<" width="<<max_width<<"\n";
        return 1;
    }
}
