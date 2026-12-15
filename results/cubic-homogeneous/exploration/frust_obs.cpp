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
 int obs(int a,int b){
    int u=a/n*n,v=b/n*n;
    unsigned sel=adj[b]^(1u<<(a%n));
    unsigned endpoints=adj[a]^(1u<<(b%n));
    unsigned avail=full^(1u<<(a%n));
    unsigned row[64],neg[64];
    for(int i=0;i<n;++i){
        row[i]=i==b%n?sel:adj[v+i]&avail;
        neg[i]=endpoints>>i&1?(row[i]&-row[i]):0;
    }
    int t=0;
    for(int j=0;j<n;++j){
          int signatures=0;
          auto dfs=[&](auto&&self, int i,unsigned left,int sg)->void{
             if(signatures==3)return;
             if(i==n){signatures|=1<<sg;return;}
             if(i==j){self(self,i+1,left,sg);return;}
             for(unsigned m=left&row[i];m;m&=m-1){
                 auto b=m&-m;
                 self(self,i+1,left^b,sg^(popcount(left&(b-1))&1)^(b==neg[i]));
             }
          };
          dfs(dfs,0,avail,0);
          if(signatures==0) throw runtime_error("hall");
          if(signatures!=3)t+= (j==b%n?1000:((endpoints>>j&1)?100:1));
    }
    return t;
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
            for(int t=0;t<2;t++){
                ++total;
                if(!s.binary(u,v,false)){
                   ++bad;int idx=s.obs(u,v);++stats[idx];
                   if(stats[idx]<=2&&idx==0)cout<<line<<" "<<u<<" "<<v<<" girth="<<s.girth(min(u,v),max(u,v))<<endl;
                }
                swap(u,v);
            }
        }
    }
    cerr<<"n="<<g.n<<" graphs="<<all<<" marks="<<total<<" fail="<<bad<<endl;
    for(auto [h,c]:stats)cerr<<"obs="<<h<<" count="<<c<<endl;
}
