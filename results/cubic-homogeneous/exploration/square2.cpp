#include "solve.hpp"
#include <iostream>
using namespace std;
struct Pairs{
 const Graph&g;int n,partner[64],c[64],port[64][64],x[64],y[64];Bits seen=0;uint64_t tests=0,bad=0;
 Pairs(const Graph&h):g(h),n(g.n){fill_n(c,n,0);}
 bool solve(){
    int k=0;
    for(int i=0;i<n;i++)for(int j:g.a[i])if(j!=partner[i]&&j>i){
        port[i][j]=port[j][i]=k;
        x[k]=i;y[k++]=j;
    }
    int I[64][4],nodes=0,s[64];unsigned q[64];
    for(int i=0;i<n;i++)if(i<partner[i]){
        int u=0;
        for(int v:{i,partner[i]})for(int j:g.a[v])if(j!=partner[v])I[nodes][u++]=port[v][j];
        q[nodes]=0;for(int e:I[nodes])q[nodes]|=1u<<e;
        nodes++;
    }
    for(unsigned m=1;m<(1u<<n);m+=2){
        if(popcount(m)!=n/2)continue;
        bool ok=true;
        for(int i=0;i<nodes;i++)if(popcount(q[i]&m)!=2){ok=false;break;}
        if(!ok)continue;
        int a[64][2],f[64][2],deg[64]={};
        for(int i=0;i<nodes;i++){
            int t[2]={-1,-1};
            for(int j=0;j<4;j++){
                int e=I[i][j],b=m>>e&1;
                if(t[b]==-1)t[b]=j;
                else{
                    int r=I[i][t[b]];
                    a[e][deg[e]]=r;a[r][deg[r]]=e;
                    f[e][deg[e]++]=f[r][deg[r]++]=int(j/2==t[b]/2);
                }
            }
        }
        fill_n(s,n,-1);
        for(int i=0;i<n;i++)if(s[i]<0){
            s[i]=0;int q1[64]={i},l=1;
            for(int j=0;j<l;j++){
                int h=q1[j];
                for(int u=0;u<2;u++){
                    int t=a[h][u],b=s[h]^f[h][u];
                    if(s[t]==-1){s[t]=b;q1[l++]=t;}
                    else if(s[t]!=b)ok=false;
                }
            }
        }
        if(ok)return true;
    }
    return false;
 }
 void rec(Bits free){
    if(!free){
        ++tests;if(!solve()){if(!bad++) {cout<<g.g6()<<" ";for(int i=0;i<g.n;i++)cout<<char('a'+partner[i]);cout<<endl;}}
        return;
    }
    int v=first(free);
    for(int u:g.a[v])if(free&bit(u)){
        partner[u]=v;partner[v]=u;
        rec(free^bit(v)^bit(u));
    }
 }
};
int main(){
    Graph g;string line;
    unsigned long all=0,total=0,bad=0;
    while(getline(cin,line)){
        g.read6(line);Pairs s(g);s.rec(s.seen=bit(g.n)-1);all++;total+=s.tests;bad+=s.bad;
    }
    cerr<<"n="<<g.n<<" graphs="<<all<<" matchings="<<total<<" fail="<<bad<<endl;
}
