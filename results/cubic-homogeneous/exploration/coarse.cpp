#include "../verification/menus.hpp"
#include <numeric>
#include <unordered_map>
using namespace std;

using Index=array<int,16>;
struct Sym{
    Index image;
    int which[16][5];
};
constexpr int N=13*13*13, ANY=4095;
constexpr int LOOSE=5, MARK=6;
int loc[12],out[12],letter[4][4],flip[12],pow13[3]={1,13,169};
unsigned ok[7][N][3],other[7][N][3],response[4096];
int norm[12][12][12];
unordered_map<uint64_t,Set> cover;
int pack(int a,int b,int c){return a+1+13*(b+1)+169*(c+1);}
bool legal(int x,int a,int b,int c){
    unsigned u=(1u<<a)|(1u<<b)|(1u<<c);
    return !(u>>x&1)&&popcount(u)==2;
}
// Position 2..4 specifies the port not on the top edge of the prism.
bool actual(int type,int a,int b,int c){
    int u[3]={loc[a],loc[b],loc[c]},v[3]={out[a],out[b],out[c]};
    if(type==0)return u[0]==u[1]&&u[0]==u[2]&&legal(u[0],v[0],v[1],v[2]);
    if(type==1){
        for(int i=0;i<3;i++)if(!legal(u[i],v[i],u[(i+1)%3],u[(i+2)%3]))return false;
        return true;
    }
    int z=type-2,x=(z+1)%3,y=(z+2)%3;
    for(int p=0;p<4;p++)for(int q=0;q<4;q++){
        if(legal(u[x],u[y],p,v[x])&&legal(u[y],u[x],q,v[y])&&legal(u[z],p,q,v[z])
        &&legal(p,u[x],q,u[z])&&legal(q,u[y],p,u[z]))return true;
    }
    return false;
}
void support(int type,int a,int b,int c){
    int p[3]={a,b,c};
    for(int z=0;z<8;++z){
        int w=0;
        for(int i=0;i<3;i++)if(z>>i&1)w+=pow13[i]*(p[i]+1);
        for(int i=0;i<3;i++){
            ok[type][w][i]|=1u<<p[i];
            other[type][w][i]|=1u<<flip[p[i]];
        }
    }
}
Set serve(int a,int b,int c){
    // All boxes accepting these three fixed outgoing half-edge pairs.
    Set m;
    for(int i=0;i<4;i++)if(i!=loc[a]&&i!=out[a])
    for(int j=0;j<4;j++)if(j!=loc[b]&&j!=out[b])
    for(int k=0;k<4;k++)if(k!=loc[c]&&k!=out[c]){
        m.set(id[code({out[a],out[b],out[c],i,j,k})]);
    }
    return m;
}
void init(){
    setup();
    int n=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
        loc[n]=i;out[n]=j;letter[i][j]=n++;
    }
    for(int i=0;i<12;i++)flip[i]=letter[out[i]][loc[i]];
    Set admitted[6];
    for(int a=0;a<12;a++)for(int b=0;b<12;b++)for(int c=0;c<12;c++){
        norm[a][b][c]=id[code({loc[a],loc[b],loc[c],out[a],out[b],out[c]})];
        auto m=serve(a,b,c);
        for(int t=0;t<5;t++)if(actual(t,a,b,c)){
            support(t,a,b,c);admitted[t]|=m;
        }
        // The middle vertex of a marked edge can be given colour 0.
        if(loc[a]==0&&loc[b]==0)support(MARK,a,b,c);
    }
    if(admitted[0]!=trivial||admitted[1]!=triangle)throw runtime_error("primitive lists");
    Set common=admitted[1]&admitted[2]&admitted[3]&admitted[4];
    Set states;
    for(int a=0;a<12;a++)for(int b=0;b<12;b++)for(int c=0;c<12;c++){
        if((serve(a,b,c)&~common).none()){
            support(LOOSE,a,b,c);states.set(norm[a][b][c]);
        }
    }
    if(common.count()!=27||states.count()!=5)throw runtime_error("loose states");
    for(int m=0;m<4096;m++)for(int a=0;a<12;a++)if(m>>a&1)for(int f=0;f<4;f++){
        if(f!=loc[a]&&f!=out[a])response[m]|=1u<<letter[out[a]][f];
    }
}
Set coverage(unsigned a,unsigned b,unsigned c){
    uint64_t key=uint64_t(a)<<24|b<<12|c;
    auto old=cover.find(key);if(old!=cover.end())return old->second;
    Set v;
    for(unsigned x=a;x;x&=x-1)
    for(unsigned y=b;y;y&=y-1)
    for(unsigned z=c;z;z&=z-1)
        v.set(norm[countr_zero(x)][countr_zero(y)][countr_zero(z)]);
    return cover[key]=v;
}
struct Edge{int a,i,b,j;};
struct Instance{
    int n,len=0;
    Index d,q{};
    Edge e[32];
    int at[3],pos[3],letter_at[3];
    unsigned domain[3]{};
    uint64_t nodes=0;
    bool closed;
    Instance(const Graph&g,int z,int u):n(g.n),closed(u>=0){
        if(!closed)for(int j=0;j<3;j++){
            int t=g.a[z][j];at[j]=t;
            pos[j]=find(g.a[t],g.a[t]+3,z)-g.a[t];e[len++]={t,pos[j],-1,j};
        }
        for(auto [v,t]:g.edges()){
            if(!closed&&(v==z||t==z))continue;
            int a=find(g.a[v],g.a[v]+3,t)-g.a[v],b=find(g.a[t],g.a[t]+3,v)-g.a[t];
            if(closed&&z==v&&u==t){
                e[len++]={v,a,g.n,0};e[len++]={t,b,g.n,1};
            }else e[len++]={v,a,t,b};
        }
        if(!closed)n=g.n;
        else {n=g.n+1;d[g.n]=MARK;}
        if(len>=32)throw runtime_error("edge count");
    }
    unsigned choices(const Edge&w)const{
        unsigned a=ok[d[w.a]][q[w.a]][w.i];
        return a&(w.b<0?domain[w.j]:other[d[w.b]][q[w.b]][w.j]);
    }
    bool rec(unsigned remaining){
        ++nodes;
        if(!remaining)return true;
        int best=20;unsigned options=0;int t=-1;
        for(unsigned left=remaining;left;left&=left-1){
            int k=countr_zero(left);auto m=choices(e[k]);int cnt=popcount(m);
            if(!m)return false;
            if(cnt<best){best=cnt;options=m;t=k;if(best==1)break;}
        }
        auto [a,i,b,j]=e[t];
        for(unsigned x=options;x;x&=x-1){
            int y=countr_zero(x);
            q[a]+=pow13[i]*(1+y);
            if(b>=0)q[b]+=pow13[j]*(1+flip[y]);
            if(rec(remaining^(1u<<t)))return true;
            q[a]-=pow13[i]*(1+y);
            if(b>=0)q[b]-=pow13[j]*(1+flip[y]);
        }
        return false;
    }
    bool find_solution(int menu_index){
        q.fill(0);
        if(!closed)for(int j=0;j<3;j++){
            const auto&w=menus[menu_index];int y=w[j],f=w[j+3];
            domain[j]=0;
            for(int x=0;x<4;x++)if(x!=y&&x!=f)domain[j]|=1u<<letter[x][y];
        }
        if(!rec((1u<<len)-1))return false;
        // Certify the selected letters: every active incidence uses an
        // admitted tuple and each wire has reversed proper labels.
        for(int k=0;k<len;k++){
            auto [a,i,b,j]=e[k];
            int x=q[a]/pow13[i]%13-1;
            if(x<0||!(ok[d[a]][q[a]][i]>>x&1))throw runtime_error("local witness");
            if(b<0){
                if(!(domain[j]>>x&1))throw runtime_error("exterior request");
            }else if(q[b]/pow13[j]%13-1!=flip[x]||!ok[d[b]][q[b]][j])throw runtime_error("wire");
        }
        return true;
    }
    bool all_menus(uint64_t&tries){
        if(closed)return find_solution(0);
        Set pending;pending.set();
        while(pending.any()){
            ++tries;
            int j=pending._Find_first();
            if(!find_solution(j))return false;
            unsigned a[3];
            for(int i=0;i<3;i++){
                int v=at[i],p=pos[i],rest=q[v]-pow13[p]*(q[v]/pow13[p]%13);
                a[i]=response[ok[d[v]][rest][p]];
            }
            auto r=coverage(a[0],a[1],a[2]);
            if(!r[j])throw runtime_error("root certificate");
            pending&=~r;
        }
        return true;
    }
};
struct Family {
    const Graph &g;
    vector<Sym> syms;
    uint64_t checked[2]{},covered[2]{},tries=0,nodes=0,split=0,limit=0;
    unsigned adj[16]{};uint64_t sizes[17][80]{};
    Index d;
    explicit Family(const Graph &base) : g(base) {
        for(int i=0;i<g.n;i++)for(int j:g.a[i])adj[i]|=1u<<j;
        for(int k=0;k<80;k++)sizes[0][k]=k>20;
        for(int i=1;i<=g.n;i++)for(int k=0;k<78;k++)sizes[i][k]=sizes[i-1][k]+3*sizes[i-1][k+2];
        Index w{};
        auto rec = [&](auto &&self, int i, unsigned free) -> void {
            if (i == g.n) {
                Sym p{};
                p.image = w;
                for (int v = 0; v < g.n; v++) {
                    p.which[v][1] = 1;
                    for (int j = 0; j < 3; j++) {
                        int z = w[g.a[v][j]];
                        auto t = g.a[w[v]];
                        auto k = int(find(t, t + 3, z) - t);
                        if (k == 3)
                            throw runtime_error("automorphism");
                        p.which[v][2 + j] = 2 + k;
                    }
                }
                syms.push_back(p);
                return;
            }
            for (unsigned m = free; m; m &= m - 1) {
                int j = countr_zero(m);
                bool yes = true;
                for (int k = 0; k < i; k++)
                    if (g.adjacent(i, k) != g.adjacent(j, w[k])) {
                        yes = false;
                        break;
                    }
                if (yes) {
                    w[i] = j;
                    self(self, i + 1, free ^ (1u << j));
                }
            }
        };
        rec(rec, 0, (1u << g.n) - 1);
        if (syms.empty())
            throw runtime_error("no identity");
    }
    void test(Instance&model,unsigned loose,int order,uint64_t factor){
        int b=model.closed;auto num=sizes[popcount(loose)][order];
        if(!num||(limit&&checked[b]>=limit))return;
        if(model.all_menus(tries)){
            ++checked[b];covered[b]+=factor*num;
            return;
        }
        if(!loose){
            cerr<<"counterexample "<<g.g6()<<" closed="<<b<<" order="<<order<<endl;
            throw runtime_error("uncovered concrete assignment");
        }
        ++split;
        int i=countr_zero(loose);loose&=loose-1;
        for(int t=1;t<=4;t++){
            model.d[i]=t;test(model,loose,order+2*(t>1),factor);
        }
        model.d[i]=LOOSE;
    }
    void orbit(int z,int u){
        bool mark=u>=0;vector<const Sym*> stab;
        for(auto&p:syms){
            int a=p.image[z],b=mark?p.image[u]:-1;
            if(mark&&a>b)swap(a,b);
            if(pair(a,b)<pair(z,u))return;
            if(a==z&&b==u)stab.push_back(&p);
        }
        Instance m(g,z,u);
        unsigned free=(1u<<g.n)-1-(1u<<z)-(mark?1u<<u:0);
        for(unsigned x=free;x;x=(x-1)&free){
            if(limit&&checked[mark]>=limit)break;
            if(g.n+4*popcount(x)<=20)continue;
            int same=0;
            for(auto p:stab){
                unsigned y=0;
                for(unsigned bits=x;bits;bits&=bits-1)y|=1u<<p->image[countr_zero(bits)];
                if(y<x){same=0;break;}if(y==x)++same;
            }
            if(!same)continue;
            if(syms.size()%same)throw runtime_error("orbit size");
            unsigned loose=0;
            for(unsigned o=x;o;o=(o-1)&x){
                if(popcount(o)<=popcount(loose))continue;
                bool ok=true;
                for(unsigned k=o;k;k&=k-1)if(adj[countr_zero(k)]&o){ok=false;break;}
                if(ok)loose=o;
            }
            for(int i=0;i<g.n;i++)m.d[i]=(loose>>i&1)?LOOSE:0;
            auto rec=[&](auto&&self,unsigned mask,int order)->void{
                if(limit&&checked[mark]>=limit)return;
                if(!mask){test(m,loose,order,syms.size()/same);return;}
                int i=countr_zero(mask);
                for(int t=1;t<=4;t++){
                    m.d[i]=t;self(self,mask&(mask-1),order+2*(t>1));
                }
            };
            rec(rec,x^loose,g.n+2*popcount(x));
        }
        nodes+=m.nodes;
    }
    uint64_t expected(int fixed) const {
        // Compute the unquotiented count a second way. Exponents are
        // numbers of vertices added, with coefficient three for prisms.
        array<uint64_t, 61> counts{};
        counts[g.n] = 1;
        for (int i = fixed; i < g.n; i++) {
            auto old = counts;
            for (int j = 0; j <= 56; j++) {
                counts[j + 2] += old[j];
                counts[j + 4] += 3 * old[j];
            }
        }
        auto sum = accumulate(counts.begin() + 21, counts.end(), uint64_t(0));
        return sum * (fixed == 1 ? g.n : 3 * g.n / 2);
    }
    void run() {
        for (int i = 0; i < g.n; i++)
            orbit(i, -1);
        for (auto [i, j] : g.edges())
            orbit(i, j);
        if (!limit&&(covered[0] != expected(1) || covered[1] != expected(2)))
            throw runtime_error("incomplete or duplicated orbits");
        cout << g.g6() << " aut=" << syms.size() << " pole=" << checked[0]
             << " total=" << covered[0] << " tries=" << tries << " closed=" << checked[1]
             << " total=" << covered[1] << " split="<<split<<" nodes="<<nodes<<endl;
    }
};
bool prime(const Graph &g) {
    for (int m = 1; m < (1 << (g.n - 1)); m++) {
        auto k = popcount((unsigned)m);
        if (k <= 1 || k >= g.n - 1)
            continue;
        int e = 0;
        for (int i = 0; i < g.n; i++)
            if (m >> i & 1)
                for (int j : g.a[i])
                    e += !(m >> j & 1);
        if (e < 4)
            return false;
    }
    return true;
}
int main(int argc,char**argv) {
    init();
    Graph g;
    string line;
    while (getline(cin, line)) {
        g.read6(line);
        if (g.n < 4 || g.n > 12)
            throw runtime_error("small graph expected");
        for (int i = 0; i < g.n; i++)
            if (g.d[i] != 3)
                throw runtime_error("degree");
        if(prime(g)){Family f(g);if(argc>1)f.limit=stoull(argv[1]);f.run();}
    }
}
