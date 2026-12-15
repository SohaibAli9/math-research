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
 int d[64], var[64], bit[64], opt=1000, sol=1000;
 bool check(int u,Par x){if(u==n)return true;
 for(int b:{1,0})if(!b||d[partner[u]]==0){Par y=x;if(!y.merge(2*u,2*u+1,b))continue;bool good=true;if(!b)for(int i:{2*partner[u],2*partner[u]+1})if(side[i]!=side[other[i]])good&=y.merge(2*u,other[i],1);if(good&&check(u+1,y))return true;}return false;}
 bool verify(){
    Par x;
    int k=0;
    for(int u=0;u<n;u++){
        d[u]=(side[2*u]==side[other[2*u]])+(side[2*u+1]==side[other[2*u+1]]);k+=d[u];
    }
    opt=min(k,opt);if(k>=sol)return false;
    for(int u=0;u<n;u++){
        
        
        for(int i:{2*u,2*u+1}){
             if(side[i]==side[other[i]]){if(!x.merge(i,other[i],1))return false;}
             
        }
    }
    return check(0,x);
 }
 bool rec(int k){
    if(k==n)return verify();
    if(partner[k]<k)return rec(k+1);
    bool ok=false;
    for(int s=0;s<(k?2:1);s++){
        side[2*k]=side[2*k+1]=s;
        side[2*partner[k]]=side[2*partner[k]+1]=1-s;
        if(rec(k+1))return true;
    }
    return ok;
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
