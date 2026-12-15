#include "solve.hpp"
#include <iostream>
using namespace std;
struct Trial:Solver{
    using Solver::Solver;
    int mode;
    Bits adj[64];
    bool good(Bits*s){
        unsigned unused=0;
        for(int v=0;v<g.n;v++)unused|=s[v];
        for(unsigned b=1;b<16;b*=2){
            unsigned allowed=15&~b;
            bool ok=true;
            Bits x=0;
            for(int v=0;v<g.n;v++)if(s[v]==b)x|=bit(v);
            Bits y=0;
            for(Bits m=x;m;m&=m-1)y|=adj[first(m)];
            Bits t=(bit(g.n)-1)&~(x|y);
            for(Bits m=t;m;m&=m-1){
               if(adj[first(m)]&t)ok=false;
               for(Bits o=adj[first(m)]&y;o;o&=o-1){
                 unsigned inn=popcount(adj[first(o)]&y);
                 unsigned two=popcount(adj[first(o)]&t);
                 if(mode<2 && inn)ok=false;
                 if(mode==0 && two>1)ok=false;
               }
            }
            if(ok)return true;
        }
        return false;
    }
    bool rec(Bits*s,Bits pending){
        if(!propagate(s,pending))return false;
        int best=5,v=-1;unsigned used=0,cand=15;
        for(int i=0;i<g.n;i++){
            int p=popcount(s[i]);
            if(p==1)used|=s[i];
            else if(p<best){best=p;v=i;}
        }
        if(v<0)return good(s);
        unsigned unused=s[v]&~used;
        for(unsigned a=(s[v]&used)|(unused&-unused);a;a&=a-1){
            Bits w[64];copy_n(s,g.n,w);
            w[v]=a&-a;
            if(rec(w,bit(v)))return true;
        }
        return false;
    }
    bool go(int m){
        mode=m;
        for(int i=0;i<g.n;i++){adj[i]=0;for(auto u:g.a[i])adj[i]|=bit(u);}
        fill_n(start,g.n,15);start[0]=1;start[g.a[0][0]]=2;
        return rec(start,1|bit(g.a[0][0]));
    }
};
int main(){
    Graph g;
    string s;
    int all=0,bad=0,bad1=0,bad2=0;
    while(getline(cin,s)){
      g.read6(s);if(!g.bridgeless())continue;
      Solver p(g);
      if(p.run(3)||!p.run(4))continue;
      bool c3=true;
      for(auto [v,w]:g.edges()){Graph h=g;h.cut(v,w);if(!h.bridgeless()){c3=false;break;}}
      if(!c3)continue;
      Trial c(g);++all;if(!c.go(0)){if(++bad<=5)cout<<"bad0 "<<s<<endl;
       if(!c.go(1)){if(++bad1<=5)cout<<"bad1 "<<s<<endl;
        if(!c.go(2)){if(++bad2<=5)cout<<"bad2 "<<s<<endl;}
       }
      }
    }
    cerr<<"n="<<g.n<<" total="<<all<<" fail="<<bad<<","<<bad1<<","<<bad2<<endl;
}
