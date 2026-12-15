#include "solve.hpp"
#include <iostream>
using namespace std;
struct Edge3{
 const Graph&g;unsigned free[64],colors[64];Bits used[64];int n; long long nodes=0;
 Edge3(const Graph&h):g(h),n(g.n){
  for(int v=0;v<n;v++){
   used[v]=0;colors[v]=0;
   for(int u:g.a[v])used[v]|=bit(u);
  }
  for(int i=0;i<3;i++){int u=g.a[0][i];used[u]^=bit(0);colors[u]|=1u<<i;}
  used[0]=0;
 }
 bool rec(){
    ++nodes;int v=-1,u=-1;unsigned choices=15;
    for(int i=0;i<n;i++)if(used[i]){
        for(Bits o=used[i];o;o&=o-1){
            int j=first(o);if(j<i)continue;
            unsigned q=7&~(colors[i]|colors[j]);
            if(!q)return false;
            if(popcount(q)<popcount(choices)){choices=q;v=i;u=j;}
        }
    }
    if(v==-1)return true;
    used[v]^=bit(u);used[u]^=bit(v);
    while(choices){
        unsigned x=choices&-choices;choices^=x;
        colors[v]|=x;colors[u]|=x;
        if(rec())return true;
        colors[v]^=x;colors[u]^=x;
    }
    used[v]^=bit(u);used[u]^=bit(v);
    return false;
 }
};
int main(int argc,char**argv){
    Graph g;string line;
    int all=0,total=0,c3=0,tf=0,g5=0,fail=0;
    while(getline(cin,line)){
        g.read6(line);if(!g.bridgeless())continue;
        ++all;Solver q(g);
        if(q.run(3))continue;
        if(Edge3(g).rec())continue;
        ++total;
        bool a=true;
        for(auto [v,t]:g.edges()){Graph h=g;h.cut(v,t);if(!h.bridgeless()){a=false;break;}}
        if(!a)continue;
        ++c3;
        bool b=true,c=true;
        for(auto [v,w]:g.edges())for(int x:g.a[v]){
            if(x==w)continue;
            if(g.adjacent(x,w))b=false;
            for(int y:g.a[w])if(y!=v&&g.adjacent(x,y))c=false;
        }
        if(!q.run(4))fail++;
        if(!b)continue;
        ++tf;if(!c)continue;
        if(++g5<4)cout<<line<<" "<<q.witness()<<endl;
    }
    cerr<<"n="<<g.n<<" total="<<all<<" class2_non3="<<total<<" 3ec="<<c3<<" girth4="<<tf<<" girth5="<<g5<<" no4="<<fail<<endl;
}
