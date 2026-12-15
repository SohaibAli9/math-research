// Experimental k=5 recurrence using the last-two-residue rule.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_set>
#include <vector>

using namespace std;
using U = uint32_t;
using L = uint64_t;
constexpr int N = 62;
constexpr int B = 15;
int k=5, full=31;
int D=7,depth_limit=13;
L limit=1000000;
L shields=0,triads=0,third=0;
int max_ret=6;
L nodes = 0, stars = 0, hitsets = 0, resets = 0;
unordered_set<string> memo;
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
    bool wins(){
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
            if (d[order[0]] != 2 || d[order[1]] != 2)
                continue;
            for (int sign : {1,2,3,4})
                for (int h = 0; h < 1; ++h)
                    for (int flip = 0; flip < 1; ++flip) {
                        string key;
                        int t[4];
                        for (int i = 0; i < 4; ++i) {
                            int c = mod(sign * a[x[order[i]]] + h);
                            t[i] = mod(-3*c);
                            key += char(0);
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
        if (best[0] > 1)
            throw logic_error("missing signature");
        return best;
    }
    bool compress() {
        if (m < 4 || count(d, d + m, 2) != 2)
            return false;
        if (count(d, d + m, 3) < 2)
            return false;
        int to = 0, threes = 0;
        for (int i = 0; i < m; ++i) {
            if (d[i] != 2 && !(d[i] == 3 && threes++ < 2))
                continue;
            x[to] = x[i];
            d[to] = d[i];
            ++to;
        }
        if (to != 4)
            throw logic_error("projection");
        m = to;
        if (!record())
            throw logic_error("projected pair");
        if (!memo.insert(key4()).second) {
            ++reused;
            return true;
        }
        return false;
    }

    void apply() {
        if (h >= D)
            throw logic_error("realizable star extinguished every terminal");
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
            q.search();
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
            ++stars;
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
        if (nodes % 50000 == 0)
            cerr << "nodes " << nodes << " signatures " << memo.size() << "\n";
        if(nodes>limit)throw runtime_error("node limit");
        if(wins())return;
        if(*max_element(d,d+m)>max_ret){
            int pos=0;
            for(int i=0;i<m;++i)if(d[i]<=max_ret){d[pos]=d[i];x[pos++]=x[i];}
            m=pos;
            if(!record())throw logic_error("rescan");
        }
        if(dep>=depth_limit)throw runtime_error("depth limit");
#ifndef SKIP_MEMO
        if (compress()) return;
#endif
        max_width = max(max_width, m);
        max_depth = max(max_depth, dep);
        if (m >= B - 1 || n + m + 2 >= N)
            throw logic_error("insufficient network capacity");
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
            ++hitsets;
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
        if(argc>4)depth_limit=stoi(argv[4]);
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
        cout<<"D="<<D<<" early="<<third<<" shields="<<shields<<" triads="<<triads<<" ";
        cout << "EXHAUSTED k=" << k << " states=" << nodes << " stars=" << stars
             << " hitsets=" << hitsets << " resets=" << resets << " signatures=" << memo.size()
             << " cache_hits=" << reused << " max_depth=" << max_depth << " max_width=" << max_width
             << "\n";
        return 0;
    } catch (const exception &e) {
        cerr << "INCOMPLETE: " << e.what() << ", states=" << nodes << " stars="<<stars<<" keys="<<memo.size()<<" triads="<<triads<<" shields="<<shields<<" depth="<<max_depth<<" width="<<max_width<<"\n";
        return 1;
    }
}
