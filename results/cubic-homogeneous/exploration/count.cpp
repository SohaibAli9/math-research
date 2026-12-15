#include "solve.hpp"
#include <iostream>
using namespace std;
struct Counting:Solver{
    using Solver::Solver;
    uint64_t count=0,t=0;
    void rec(Bits*s,Bits pending){
        if(!propagate(s,pending))return;
        int best=5,v=-1;unsigned used=0;
        for(int i=0;i<g.n;i++){
            int p=popcount(s[i]);
            if(p==1)used|=s[i];
            else if(p<best){best=p;v=i;}
        }
        if(v<0){++count;t+=popcount(used)==3;return;}
        unsigned unused=s[v]&~used;
        for(unsigned a=(s[v]&used)|(unused&-unused);a;a&=a-1){
            Bits w[64];copy_n(s,g.n,w);
            w[v]=a&-a;
            rec(w,bit(v));
        }
    }
    void run(){
        fill_n(start,g.n,15);start[0]=1;start[g.a[0][0]]=2;
        rec(start,1|bit(g.a[0][0]));
    }
};
int main(){
    Graph g;
    string s;
    while(getline(cin,s)){
      g.read6(s);if(!g.bridgeless())continue;
      bool c3=true;
      for(auto [v,w]:g.edges()){Graph h=g;h.cut(v,w);if(!h.bridgeless()){c3=false;break;}}
      if(!c3)continue;
      Counting c(g);c.run();
      cout<<s<<" "<<c.t<<" "<<c.count<<'\n';
    }
}
