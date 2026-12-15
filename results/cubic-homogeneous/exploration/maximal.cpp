// Check every independent set on bridgeless connected cubic catalogues.
// A three-colouring satisfactory at one set works for all its subsets.
#include "exc.hpp"
#include <iostream>
using namespace std;
struct Trial {
    const Graph &g;
    int n;
    uint32_t all;
    int c[32];
    uint32_t adj[32];
    vector<uint32_t> pending;
    Trial(const Graph &graph) : g(graph), n(graph.n), all((1u << n) - 1) {
        for (int v = 0; v < n; v++) {
            c[v] = -1;
            adj[v] = 0;
            for (int w : g.a[v])
                adj[v] |= 1u << w;
        }
    }
    void independent(uint32_t s, uint32_t free) {
        if (!free) {
            pending.push_back(s);
            return;
        }
        uint32_t b = free & -free;
        free ^= b;
        independent(s, free);
        independent(s | b, free & ~adj[countr_zero(b)]);
    }
    int tested=0,bad=0;
    int maskrun(){
        independent(0,all);
        int types=0;
        for(auto s:pending){
            bool maximal=true;
            int deg[4]={};unsigned t=all^s;
            for(unsigned x=t;x;x&=x-1){
                int z=popcount(adj[countr_zero(x)]&s);
                if(!z){maximal=false;break;}
                deg[z]++;
            }
            if(!maximal)continue;
            int type=(deg[3]>0)+2*(deg[1]>0);
            types|=1<<(4+type);
            ++tested;
            Solver z(g);
            for(unsigned i=0;i<g.n;i++)z.start[i]=(s>>i&1)?15:7;
            z.start[countr_zero(t)]=1;
            if(z.dfs(z.start,all)){
                types|=1<<(8+type);
            }else{
                ++bad;
                types|=1<<type;
                if(g.n<=10)cout<<g.g6()<<" s="<<s<<" counts="<<deg[1]<<","<<deg[2]<<","<<deg[3]<<endl;
            }
        }
        return types;
    }
};
int main(){
    Graph g;
    string s;
    int all=0,bad=0;uint64_t t=0,b=0;
    int count[16]={};
    while(getline(cin,s)){
      g.read6(s);if(!g.bridgeless())continue;
      Solver p(g);
      if(p.run(3)||!p.run(4))continue;
      bool c3=true;
      for(auto [v,w]:g.edges()){Graph h=g;h.cut(v,w);if(!h.bridgeless()){c3=false;break;}}
      if(!c3)continue;
      Trial c(g);++all;int z=c.maskrun();t+=c.tested;b+=c.bad;
      for(int i=0;i<12;i++)if(z>>i&1)count[i]++;
      if((z & 0x500)==0 && ++bad<=4)cout<<"no isolated-free "<<s<<" "<<z<<endl;
    }
    cerr<<"n="<<g.n<<" total="<<all<<" fail="<<bad<<" subsets "<<t<<"/"<<b<<" triples";
    for(int i=0;i<12;i++)cerr<<" "<<count[i];
    cerr<<endl;
}
