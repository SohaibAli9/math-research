#include "solve.hpp"
#include <iostream>
#include <map>
#include <set>
#include <array>
using namespace std;
struct Pole{
 const Graph&g;
 int v,n;
 Graph h;
 int t[3];
 Pole(const Graph&H,int V):g(H),v(V),n(g.n-1){
    h.n=n+3;fill_n(h.d,h.n,0);
    for(auto [i,j]:g.edges())if(i!=v&&j!=v)h.edge(i-(i>v),j-(j>v));
    for(int k=0;k<3;k++){
        int i=g.a[v][k];t[k]=i-(i>v);h.edge(t[k],n+k);
    }
 }
 string profile(){
    Solver s(h);string ans="";
    int m[6];
    auto gen=[&](auto&&self,int i,int k)->void{
        if(i==6){
            vector<pair<int,int>> fixed;
            for(int j=0;j<3;j++){fixed.emplace_back(t[j],m[j]);fixed.emplace_back(n+j,m[3+j]);}
            ans+=s.run(4,fixed)?'1':'0';
            return;
        }
        for(int x=0;x<min(k+1,4);x++){
            if(i>=3&&x==m[i-3])continue;
            m[i]=x;
            self(self,i+1,max(k,x+1));
        }
    };
    gen(gen,0,0);
    return ans;
 }
};
int main(int argc,char**argv){
    Graph g;string line;
    unsigned long all=0,total=0;
    map<string,pair<int,string>> seen;
    while(getline(cin,line)){
        g.read6(line);if(!g.bridgeless())continue;
        bool c3=true;
        for(auto [v,t]:g.edges()){Graph h=g;h.cut(v,t);if(!h.bridgeless()){c3=false;break;}}
        if(!c3)continue;
        ++all;
        for(int i=0;i<g.n;i++){
            ++total;
            auto p=Pole(g,i).profile();
            auto&x=seen[p];
            if(!(x.first++))x.second=line+" "+to_string(i);
        }
    }
    for(auto &[key,value]:seen)cout<<key<<" "<<value.first<<" "<<value.second<<'\n';
    cerr<<"n="<<g.n<<" graphs="<<all<<" poles="<<total<<" profiles="<<seen.size()<<endl;
}
