#include "solve.hpp"
#include <iostream>
using namespace std;
struct Pairs{
 const Graph&g;int n,partner[64],c[64];Bits seen=0;uint64_t tests=0,bad=0;
 Pairs(const Graph&h):g(h),n(g.n){fill_n(c,n,0);}
 bool solve(Bits free){
    if(!free)return true;
    int best=-1;unsigned choices=65535;
    for(Bits o=free;o;o&=o-1){
        int u=first(o),v=partner[u];
        if(v<u)continue;
        unsigned can=0;
        for(int p:{3,5,6,9,10,12}){
            if(free==seen&&p!=3)continue;
            c[u]=p;c[v]=15^p;
            bool ok=true;
            for(int t:{u,v}){
                int z=c[t];
                for(int w:g.a[t])if(w!=partner[t]&&c[w]){
                    if(c[w]==c[t])ok=false;
                    z&=c[w];
                    for(int i:g.a[w])if(i!=partner[w]&&i!=t&&c[i]&&(c[i]&c[w]&c[t]))ok=false;
                }
                if(z){
                    int q=0;for(int w:g.a[t])if(w!=partner[t])q+=!!c[w];
                    if(q==2)ok=false;
                }
            }
            c[u]=c[v]=0;
            if(ok)can|=1u<<p;
        }
        if(!can)return false;
        if(popcount(can)<popcount(choices)){best=u;choices=can;}
    }
    int w=partner[best];
    while(choices){
        c[best]=countr_zero(choices);c[w]=15^c[best];choices&=choices-1;
        bool good=solve(free^bit(best)^bit(w));
        c[best]=c[w]=0;
        if(good)return true;
    }
    return false;
 }
 void rec(Bits free){
    if(!free){
        ++tests;if(!solve(seen)){if(!bad++) {cout<<g.g6()<<" ";for(int i=0;i<g.n;i++)cout<<char('a'+partner[i]);cout<<endl;}}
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
