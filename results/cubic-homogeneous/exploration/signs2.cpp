#include "solve.hpp"
#include <iostream>
#include <map>
#include <sstream>
using namespace std;
struct Binary{
 const Graph&g; int n;
 unsigned N[64];
 int port[64][64];
 Binary(const Graph&h):g(h),n(g.n/2){
    for(int v=0;v<2*n;v++){
        N[v]=0;for(int u:g.a[v])N[v]|=1u<<(u%n);
    }
 }
 unsigned states(int v){
    // Colour the part containing v, omitting that vertex, with binary bits
    int j=v%n;
    unsigned allowed=(1u<<n)-1-(1u<<j), exposed=N[v], block=(v<n?n:0);
    vector<unsigned> rows;
    for(int t=block;t<block+n;t++)if(!(exposed>>(t%n)&1))rows.push_back(N[t]);
    unsigned ans=0;
    for(unsigned m=allowed^bit(countr_zero(allowed));;m=(m-1)&(allowed^bit(countr_zero(allowed)))){
        bool ok=true;
        for(unsigned r:rows)if(!(r&m)||(r&m)==r){ok=false;break;}
        if(ok){
            unsigned y=0;
            for(int j=0;j<3;j++){
                unsigned r=N[g.a[v][j]]&allowed;
                if(!(r&m)||(r&m)==r)y|=1u<<j;
            }
            ans|=1u<<y;
            if(ans==255)break;
        }
        if(!m)break;
    }
    for(int j=0;j<3;j++)port[v][g.a[v][j]]=(ans>>(7-(1<<j)))&1;
    return ans;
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
unsigned signs(const Graph&g,int v,int e){
    int n=g.n/2,block=v<n?n:0;
    unsigned rows[64],neg[64];
    for(int i=0;i<n;i++){
        unsigned r=0;
        for(int p:g.a[i+block])if(p!=v)r|=1u<<(p%n);
        rows[i]=r;
        neg[i]=popcount(r)==2&&i+block!=e?(r&-r):0;
    }
    unsigned good=0;
    for(int d=0;d<n;d++){
        unsigned signs=0;
        auto rec=[&](auto&&self, int i,unsigned left,int sg)->void{
            if(signs==3)return;
            if(i==n){signs|=1<<sg;return;}
            if(i==d){self(self,i+1,left,sg);return;}
            for(unsigned m=left&rows[i];m;m&=m-1){
                auto b=m&-m;
                self(self,i+1,left^b,sg^(popcount(left&(b-1))&1)^(b==neg[i]));
            }
        };
        rec(rec,0,(1u<<n)-1-(1u<<(v%n)),0);
        if(signs==0)throw runtime_error("hall");
        if(signs!=3)good|=1u<<d;
    }
    return good;
}
int main(){
    Graph g;string line;
    int all=0,total=0;
    map<unsigned,int> masks;map<unsigned,string> examples;
    long long edges=0,bad=0;
    while(getline(cin,line)){
        g.read6(line);Binary x(g);
        ++all;if(!x.brace())continue;++total;
        for(int v=0;v<g.n;v++){
           auto a=x.states(v);
           for(int t:g.a[v])if(!x.port[v][t]){
              ++bad;auto idx=signs(g,v,t);
              unsigned kind=popcount(idx & x.N[v])*100+popcount(idx&~x.N[v]);
              ++masks[kind];if(!examples.count(kind))examples[kind]=line+" "+to_string(v)+" "+to_string(t);
           }
        }
        edges+=3*g.n;
    }
    for(auto [a,count]:masks)cout<<"n="<<g.n<<" mask="<<a<<" count="<<count<<" "<<examples[a]<<endl;
    cerr<<"n="<<g.n<<" total="<<all<<" brace="<<total<<" edges="<<edges<<" bad="<<bad<<endl;
}
