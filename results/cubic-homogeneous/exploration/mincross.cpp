#include "solve.hpp"
#include <iostream>
using namespace std;
struct Search:Solver{
    using Solver::Solver;
    int maxallowed,nodes=0;
    bool rec(Bits*s,Bits pending){
        nodes++;
        if(!propagate(s,pending))return false;
        int best=5,v=-1;unsigned used=0,cand=15;
        int off[3]={};int invalid=0;
        for(int i=0;i<g.n;i++){
            int p=popcount(s[i]);
            if(p==1){
                used|=s[i];
                unsigned seen=0,u=first(s[i]);
                for(int w:g.a[i])if(single(s[w])){
                    int z=(u^first(s[w]))-1;
                    if(seen>>z&1)invalid|=1u<<z;
                    seen|=1u<<z;if(w>i)++off[z];
                }
                if(invalid==7)return false;
            }
            else if(p<best){best=p;v=i;}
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
        if(best==3)return best;
    }
    return best;
}
int main(){
    Graph g;string line;
    int all[64]={},bad[64]={};
    while(getline(cin,line)){
        g.read6(line);int h=girth(g);
        ++all[h];Search x(g);if(!x.go()){
            if(++bad[h]<4&&h>=5)cout<<line<<" g="<<h<<endl;
        }
    }
    cerr<<"n="<<g.n;for(int h=3;h<=g.n;h++)if(all[h])cerr<<" "<<h<<"="<<bad[h]<<"/"<<all[h];cerr<<endl;
}
