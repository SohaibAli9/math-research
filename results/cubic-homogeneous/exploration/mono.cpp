#include "solve.hpp"
#include <iostream>
using namespace std;
struct Cell{
 int n;
 unsigned N[64];
 Cell(const Graph&g):n(g.n/2){
    for(int v=0;v<2*n;v++){
        N[v]=0;for(int u:g.a[v])N[v]|=1u<<(u%n);
    }
 }
 bool mono(int v){
    unsigned allowed=(1u<<n)-1-N[v];
    int row=v<n?0:n;
    for(unsigned m=allowed;m;m=(m-1)&allowed){
        bool ok=true;
        for(int i=row;i<row+n;i++)if(i!=v&&(!(m&N[i])||(m&N[i])==N[i])){ok=false;break;}
        if(ok)return true;
    }
    return false;
 }
 bool brace(){
    for(unsigned m=1;m<(1u<<n);m++){
        if(popcount(m)>n-2)continue;
        unsigned r=0;
        for(unsigned b=m;b;b&=b-1)r|=N[countr_zero(b)];
        if(popcount(r)<popcount(m)+2)return false;
    }
    return true;
 }
};
int main(){
    Graph g;string line;
    unsigned long all=0,total=0,brace=0,b0=0,b=0;
    while(getline(cin,line)){
        g.read6(line);Cell h(g);
        bool c3=true;
        for(auto [v,t]:g.edges()){Graph p=g;p.cut(v,t);if(!p.bridgeless()){c3=false;break;}}
        if(!c3)continue;
        ++all;int cnt=0;
        for(int i=0;i<g.n;i++){
            ++total;
            if(!h.mono(i))++cnt;
        }
        if(cnt){
            b+=cnt;
            if(h.brace()){
                ++brace;
                b0+=cnt;
                if(brace<=5)cout<<line<<" "<<cnt<<endl;
            }
        }
    }
    cerr<<"n="<<g.n<<" graphs="<<all<<" poles="<<total<<" fail="<<b<<" brace="<<brace<<" failed_roots_in_braces="<<b0<<endl;
}
