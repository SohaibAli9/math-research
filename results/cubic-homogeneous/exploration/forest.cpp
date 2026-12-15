#include "solve.hpp"
#include <iostream>
using namespace std;
struct Trial {
 const Graph&g;Bits all,adj[64],bad=0;int tested=0;
 Trial(const Graph&h):g(h),all(bit(g.n)-1){
    for(int i=0;i<g.n;i++){adj[i]=0;for(auto u:g.a[i])adj[i]|=bit(u);}
 }
 bool forest(Bits s){
    while(s){
        Bits t=0;
        for(Bits o=s;o;o&=o-1)if(popcount(adj[first(o)]&s)>1)t|=o&-o;
        if(t==s)return false;
        s=t;
    }
    return true;
 }
 int c[64];
 bool rec(Bits free,Bits s){
    if(!free)return true;
    int best=-1;unsigned choices=31;
    for(Bits o=free;o;o&=o-1){
        int i=first(o);unsigned q=(s&bit(i))?15:7;
        for(auto v:g.a[i]){
            if(c[v]>=0)q&=~(1u<<c[v]);
            if(!(s&bit(v)))continue;
            auto p=g.a[v];int x=p[0]==i?p[2]:p[0],y=p[1]==i?p[2]:p[1];
            if(c[x]>=0&&c[y]>=0){
                if(c[x]==c[y])q&=~(1u<<c[x]);else q&=(1u<<c[x])|(1u<<c[y]);
            }
        }
        if(!q)return false;
        if(popcount(q)<popcount(choices)){choices=q;best=i;}
    }
    while(choices){
        c[best]=countr_zero(choices);
        choices&=choices-1;
        if(rec(free^bit(best),s))return true;
        c[best]=-1;
    }
    return false;
 }
 int run(){
    int count=0;
    for(Bits s=0;s<all;s++){
        if(!forest(s))continue;
        ++tested;
        int v=first(all^s);
        fill_n(c,g.n,-1); c[v]=0;
        if(!rec(all^bit(v),s)){
            if(++count<5)cout<<g.g6()<<" s="<<s<<endl;
        }
    }
    return count;
 }
};
int main(){
    Graph g;string line;
    int all=0,total=0;
    long long t=0,b=0;
    while(getline(cin,line)){
        g.read6(line);if(!g.bridgeless())continue;
        bool c3=true;
        for(auto [v,w]:g.edges()){Graph h=g;h.cut(v,w);if(!h.bridgeless()){c3=false;break;}}
        if(!c3)continue;
        ++all;Solver q(g);
        if(q.run(3))continue;
        ++total;Trial x(g);b+=x.run();t+=x.tested;
    }
    cerr<<"n="<<g.n<<" total="<<all<<" tested="<<total<<" attempted="<<t<<" fail="<<b<<endl;
}
