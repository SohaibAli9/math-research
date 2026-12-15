#include "solve.hpp"
#include <iostream>
using namespace std;
struct Trial {
 const Graph&g;Bits all,adj[64],high[64],low[64],bad=0;int tested=0;
 Trial(const Graph&h):g(h),all(bit(g.n)-1){
    for(int i=0;i<g.n;i++){adj[i]=0;for(auto u:g.a[i])adj[i]|=bit(u);}
 }
 int choose(Bits x,Bits r,Bits f,int depth){
    Bits rem=0,net=0;
    for(Bits o=all^x;o;o&=o-1){
        int i=first(o);
        Bits n=adj[i]&x;
        int a=popcount(n&r),b=popcount(n&x);
        if(b==3){
            if(a==3)return 0;
            if(!a){
                Bits options=n&f;
                if(!options)return 0;
                if(!rem||popcount(rem)>popcount(options))rem=options;
            }
        }else if(a==b)return 0;
    }
    if(!rem){
        int bound=0,combined=0;
        for(Bits o=r;o;o&=o-1){
            int me=first(o);
            int k=0,isol=0;
            for(int t:g.a[me]){
                k+=popcount(adj[t]&x)==2;
                isol+=popcount(adj[t]&r)==2;
            }
            bound=max(bound,k);
            combined=max(combined,k+isol);
        }
        return 32>>(2*bound+(combined>1));
    }
    int best=0;
    while(rem){
        Bits b=rem&-rem;rem^=b;f^=b;
        best=max(best,choose(x,r|b,f,depth+1));
        if(best>=32)break;
    }
    return best;
 }
 int test(Bits x){
    for(Bits o=all^x;o;o&=o-1){
        if(popcount(adj[first(o)]&x)<2)return -1;
    }
    tested++;
    return choose(x,0,x,0);
 }
 int rec(Bits x,Bits f){
    if(!f)return test(x);
    int v=first(f);f^=bit(v);
    int a=rec(x|bit(v),f&~adj[v]);
    int b=rec(x,f);
    if(a>=0&&b>=0)return min(a,b);
    return max(a,b);
 }
};
int main(){
    Graph g;
    string s;
    int all=0,c[64]={};uint64_t t=0,b=0;
    while(getline(cin,s)){
      g.read6(s);if(!g.bridgeless())continue;
      Solver p(g);
      if(p.run(3)||!p.run(4))continue;
      bool c3=true;
      for(auto [v,w]:g.edges()){Graph h=g;h.cut(v,w);if(!h.bridgeless()){c3=false;break;}}
      if(!c3)continue;
      Trial q(g);int z=q.rec(0,q.all);if(z<0)continue;
      ++all;
      if(++c[z]<3&&z<4)cout<<"low "<<s<<" "<<z<<endl;
    }
    cerr<<"n="<<g.n<<" total="<<all;
    for(int i:{0,1,2,4,8,16,32})cerr<<" "<<i<<"="<<c[i];
    cerr<<endl;
}
