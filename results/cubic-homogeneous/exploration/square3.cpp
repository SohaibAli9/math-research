#include "solve.hpp"
#include <iostream>
using namespace std;
struct Par{
 int p[128],x[128];
 Par(){for(int i=0;i<128;i++){p[i]=i;x[i]=0;}}
 pair<int,int> find(int u){int y=0;while(p[u]!=u){y^=x[u];u=p[u];}return {u,y};}
 bool merge(int u,int v,int z){
    auto [a,b]=find(u);auto [c,d]=find(v);
    if(a==c)return (b^d)==z;
    p[a]=c;x[a]=b^d^z;return true;
 }
};
struct Pattern{
 int n,partner[64],other[128],side[128],special[64];vector<vector<int>> comps;
 int selected[64],count=0;
 bool verify(){
    Par x;
    for(int v=0;v<n;v++)if(v<partner[v]){
        int u=v,w=partner[v];
        if(special[w])swap(u,w);
        if(special[u]){
            if(special[w])return false;
            int a=2*u+(side[2*u]!=side[2*w]),b=a^1;
            for(int i:{2*w,2*w+1})if(!x.merge(i,a,1)||!x.merge(other[i],b,0))return false;
            if(!x.merge(other[b],a,0))return false;
        }
        else if(side[2*u]==side[2*w]){
            if(!x.merge(2*u,2*u+1,0)||!x.merge(2*w,2*w+1,0)||!x.merge(2*u,2*w,1))return false;
        }
        else{
            if(!x.merge(2*u,2*u+1,1)||!x.merge(2*w,2*w+1,1))return false;
        }
    }
    return true;
 }
 bool rec(int k){
    if(k==(int)comps.size())return verify();
    auto&c=comps[k];int m=c.size();
    for(int b=0;b<(m%2?m:1);b++){
        if(m%2&&special[partner[c[b]]])continue;
        if(m%2)special[c[b]]=1;
        for(int s=0;s<(k?2:1);s++){
            int y=s;
            for(int j=0;j<m;j++){
                int v=c[(j+b)%m];
                side[2*v]=y;
                if(j==0&&m%2)y^=1;
                side[2*v+1]=y;
                y^=1;
            }
            if(rec(k+1))return true;
        }
        if(m%2)special[c[b]]=0;
    }
    return false;
 }
 bool solve(){
    fill_n(special,n,0);
    for(auto&c:comps){
        int m=c.size();
        for(int j=0;j<m;j++){
            int v=c[j],w=c[(j+1)%m];
            other[2*v+1]=2*w;other[2*w]=2*v+1;
        }
    }
    return rec(0);
 }
};
struct Pairs{
 const Graph&g;int n,partner[64];uint64_t tests=0,bad=0;
 Pairs(const Graph&h):g(h),n(g.n){}
 bool solve(){
    Pattern p;p.n=n;copy_n(partner,n,p.partner);
    Bits left=bit(n)-1;
    while(left){
        int v=first(left);vector<int>c;
        while(v!=-1){
            left^=bit(v);c.push_back(v);
            int next=-1;
            for(int u:g.a[v])if(partner[v]!=u&&(left&bit(u))){next=u;break;}
            v=next;
        }
        p.comps.push_back(c);
    }
    return p.solve();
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
        g.read6(line);Pairs s(g);s.rec(bit(g.n)-1);all++;total+=s.tests;bad+=s.bad;
    }
    cerr<<"n="<<g.n<<" graphs="<<all<<" matchings="<<total<<" fail="<<bad<<endl;
}
