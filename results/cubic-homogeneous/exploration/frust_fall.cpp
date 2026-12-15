#include "solve.hpp"
#include <iostream>
#include <map>
using namespace std;
struct Tw{
 const Graph&g;int n;unsigned full,adj[64],r[64],a,b,c,d;unsigned good[64],portxor;
 Tw(const Graph&h):g(h),n(g.n/2){
    full=(1u<<n)-1;
    for(int i=0;i<2*n;i++){
        adj[i]=0;for(int u:g.a[i])adj[i]|=1u<<(u%n);
    }
 }
 int binary(int a,int b,bool c3){
    int u=a/n*n,v=b/n*n;
    unsigned sel=adj[b]^(1u<<(a%n));
    unsigned endpoints=adj[a]^(1u<<(b%n));
    unsigned used=full^sel^(1u<<(a%n));
    int cnt=0;
    for(unsigned m=used;;m=(m-1)&used){
        unsigned x=m|(1u<<countr_zero(sel));
        bool ok=true;
        for(int i=0;i<n;++i)if(i!=b%n){
            unsigned y=adj[i+v];
            if(endpoints>>i&1){
                y&=~(1u<<(a%n));
                if(x&y&&(x&y)!=y){ok=false;break;}
            }
            else if(!(x&y)||(x&y)==y){ok=false;break;}
        }
        if(ok)return 1;
        if(!m)break;
    }
    return 0;
 }
 bool brace(){
    for(unsigned m=1;m<(1u<<n);m++){
        if(popcount(m)>n-2)continue;
        unsigned r=0;
        for(unsigned b=m;b;b&=b-1)r|=adj[countr_zero(b)];
        if(popcount(r)<popcount(m)+2)return false;
    }
    return true;
 }
 int test(int a,int b){
    Graph h(2*n-2);
    auto id=[&](int i){return i-(i>a)-(i>b);};
    for(auto [i,j]:g.edges())if(i!=a&&j!=b)h.edge(id(i),id(j));
    for(int i:{a,b}){
        int p[3],k=0;
        for(int u:g.a[i])if(u!=a&&u!=b)p[k++]=u;
        h.edge(id(p[0]),id(p[1]));
    }
    Solver s(h);return s.run(3)?3:(s.run(4)?4:5);
 }
 int girth(int a,int b){
    Graph h(2*n);
    for(auto [i,j]:g.edges())if(i!=a&&j!=b)h.edge(i,j);
    for(int i:{a,b}){
        int p[3],k=0;
        for(int u:g.a[i])if(u!=a&&u!=b)p[k++]=u;
        h.edge(p[0],p[1]);
    }
    int best=2*n+1;
    for(int s=0;s<2*n;s++)if(s!=a&&s!=b){
        int d[64],p[64],q[64]={s};fill_n(d,2*n,-1);d[s]=0;p[s]=-1;int end=1;
        for(int j=0;j<end;j++){
            int v=q[j];if(2*d[v]>=best)continue;
            for(int w:h.a[v]){
                if(d[w]<0){d[w]=d[v]+1;p[w]=v;q[end++]=w;}
                else if(p[v]!=w)best=min(best,1+d[v]+d[w]);
            }
        }
    }
    return best;
 }
};
int main(){
    Graph g;string line;
    unsigned long all=0,total=0,bad=0;
    map<int,int>stats,fail;
    while(getline(cin,line)){
        g.read6(line);Tw s(g);++all;if(!s.brace())continue;
        for(auto [u,v]:g.edges()){
            ++total;int h=s.girth(u,v);
            ++stats[h];
            int e=s.binary(u,v,false)+s.binary(v,u,false);
            if(e!=2){
                int kval=s.test(u,v);if(kval==3)continue;
                if(++fail[10*h+e]<=2)cout<<line<<" "<<u<<" "<<v<<" girth="<<h<<" bin="<<e<<" k="<<kval<<endl;++bad;
            }
        }
    }
    cerr<<"n="<<g.n<<" graphs="<<all<<" marks="<<total<<" fail="<<bad<<endl;
    for(auto [h,c]:stats)cerr<<"g="<<h<<" both fail="<<fail[10*h]<<" one="<<fail[10*h+1]<<" total="<<c<<endl;
}
