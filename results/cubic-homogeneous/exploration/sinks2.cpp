#include "solve.hpp"
#include <iostream>
using namespace std;
struct Orient:Solver{
    using Solver::Solver;
    Bits adj[64],all,one;
    int count=0,t=0;
    bool ok(Bits s){
        Bits rem=all^s;
        while(rem){
            int v=first(rem),q[64]={v},l=1,d=0;
            rem^=bit(v);
            for(int j=0;j<l;j++){
                int x=q[j];
                d+=popcount(adj[x]&s);
                for(Bits o=adj[x]&rem;o;o&=o-1){int y=first(o);q[l++]=y;rem^=bit(y);}
            }
            if(d!=l)return false;
        }
        ++count;
        Bits flags=s;
        for(int i=0;i<g.n;i++)
            if(!(s&bit(i))){start[i]=7;if(adj[i]&s)flags|=bit(i);}
            else start[i]=8;
        int v=first(all^s);start[v]=1;
        return dfs(start,all);
    }
    bool rec(Bits left,Bits s){
        if(popcount(s)==g.n/4)return ok(s);
        if(popcount(left|s)<g.n/4)return false;
        int v=first(left);left^=bit(v);
        return rec(left&~adj[v],s|bit(v))||rec(left,s);
    }
    bool go(){
        for(int i=0;i<g.n;i++){adj[i]=0;for(auto u:g.a[i])adj[i]|=bit(u);}
        all=bit(g.n)-1;return rec(all,0);
    }
};
int girth(const Graph&g){
    int best=g.n+1;
    for(int s=0;s<g.n;s++){
        int d[64],p[64],q[64]={s};fill_n(d,g.n,-1);d[s]=0;p[s]=-1;int end=1;
        for(int j=0;j<end;j++){
            int v=q[j];if(2*d[v]>=best)continue;
            for(int w:g.a[v]){
                if(d[w]<0){d[w]=d[v]+1;p[w]=v;q[end++]=w;}
                else if(p[v]!=w)best=min(best,1+d[v]+d[w]);
            }
        }
    }
    return best;
}
int main(){
    Graph g;string line;
    unsigned long all=0,total=0,bad=0,also=0;
    while(getline(cin,line)){
        g.read6(line);
        if(!g.bridgeless())continue;bool c3=true;
        for(auto [v,t]:g.edges()){Graph p=g;p.cut(v,t);if(!p.bridgeless()){c3=false;break;}}
        if(!c3)continue;
        ++all;Orient s(g);
        if(s.go())continue;
        ++bad;if(bad<8)cout<<"miss "<<line<<endl;Solver p(g);if(p.run(3)||!p.run(4))continue;
        ++also;
        if(also<8||girth(g)>4&&also<100)cout<<line<<" g="<<girth(g)<<" choices="<<s.count<<endl;
    }
    cerr<<"n="<<g.n<<" graphs="<<all<<" fail="<<bad<<" no3="<<also<<endl;
}
