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
            for(int v=0;v<g.n;v++)if(s[v]==b){
                int y=-1,z=0;
                for(auto u:g.a[v]){
                    z|=s[u];
                    if(mode==0)continue;
                    bool d=false;
                    for(auto w:g.a[u]){
                        if(s[w]==b)continue;
                        bool same=true;
                        for(auto t:g.a[w])if(s[t]==b)same=false;
                        if(same)d=true;
                    }
                    if(d&&mode==2){ok=false;break;}
                }
                if(!ok)break;
                if(popcount(unsigned(z))>=3){ok=false;break;}
            }
            if(ok&&mode==1){
                Bits x=0;
                for(int v=0;v<g.n;v++)if(s[v]==b)x|=bit(v);
                Bits y=0;
                for(Bits m=x;m;m&=m-1)y|=adj[first(m)];
                Bits t=(bit(g.n)-1)&~(x|y);
                while(t){
                    Bits z=t;t=0;
                    for(Bits m=z;m;m&=m-1)if(popcount(adj[first(m)]&z)>1)t|=m&-m;
                    if(z==t){ok=false;break;}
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
    int all=0,bad=0;
    while(getline(cin,s)){
      g.read6(s);if(!g.bridgeless())continue;
      Solver p(g);
      if(p.run(3)||!p.run(4))continue;
      bool c3=true;
      for(auto [v,w]:g.edges()){Graph h=g;h.cut(v,w);if(!h.bridgeless()){c3=false;break;}}
      if(!c3)continue;
      Trial c(g);++all;if(!c.go(1)){if(++bad<=25)cout<<s<<endl;}
    }
    cerr<<"n="<<g.n<<" total="<<all<<" fail="<<bad<<endl;
}
