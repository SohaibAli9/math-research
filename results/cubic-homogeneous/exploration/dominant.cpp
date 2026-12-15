#include "solve.hpp"
#include <iostream>
using namespace std;
struct Dom:Solver{
    using Solver::Solver;
    uint64_t count=0,t=0;
    int type,zr;
    bool rec(Bits*s,Bits pending){
        if(!propagate(s,pending))return false;
        int best=5,v=-1;unsigned used=0,cand=15;
        for(int i=0;i<g.n;i++){
            int p=popcount(s[i]);
            if(p==1)used|=s[i];
            else if(p<best){best=p;v=i;}
            unsigned w=s[i],d=s[i];
            for(int j=0;j<3;j++){
                unsigned b=s[g.a[i][j]];
                if(single(b)&&single(d))w|=b;else w=15;
            }
            cand&=w;
            if(!cand)return false;
        }
        if(v<0)return true;
        unsigned unused=s[v]&~used;
        for(unsigned a=(s[v]&used)|(unused&-unused);a;a&=a-1){
            Bits w[64];copy_n(s,g.n,w);
            w[v]=a&-a;
            if(rec(w,bit(v)))return true;
        }
        return false;
    }
    bool go(){
        fill_n(start,g.n,15);start[0]=1;start[g.a[0][0]]=2;
        return rec(start,1|bit(g.a[0][0]));
    }
};
int main(){
    Graph g;
    string s;
    int all=0,bad=0;
    while(getline(cin,s)){
      g.read6(s);if(!g.bridgeless())continue;
      Solver p(g);
      if(p.run(3)||!p.run(4))continue;
      bool c3=true;
      for(auto [v,w]:g.edges()){Graph h=g;h.cut(v,w);if(!h.bridgeless()){c3=false;break;}}
      if(!c3)continue;
      Dom c(g);++all;if(!c.go()){if(++bad<=25)cout<<s<<endl;}
    }
    cerr<<"n="<<g.n<<" total="<<all<<" fail="<<bad<<endl;
}
