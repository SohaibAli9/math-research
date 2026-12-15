#include "solve.hpp"
#include <iostream>
using namespace std;
int main(int argc,char**argv){
 bool onlyBip=argc==1;
 string s; Graph g;
 int total=0,bad=0;
 uint64_t labels=0;
 while(getline(cin,s)){
    g.read6(s);if(!g.bridgeless())continue;int n=g.n;
    int side[64]={1};
    vector<int> Q={0};
    bool bip=true;
    for(int i=0;i<(int)Q.size();i++){
        int v=Q[i];for(int j=0;j<g.d[v];j++){
            int u=g.a[v][j];if(side[u]==side[v])bip=false;
            if(!side[u]){side[u]=-side[v];Q.push_back(u);}
        }
    }
    if(!bip&&onlyBip)continue;
    int k=0;
    for(int v=0;v<n;v++)k+=3-g.d[v];
    if(k<2||k>7)continue;
    ++total;
    fill_n(g.d+n,k,0);g.n+=k;
    vector<int> ports,sg;
    vector<pair<int,int>> fixed;
    for(int v=0;v<n;v++)while(g.d[v]!=3){
        ports.push_back(v);sg.push_back(side[v]);
        int y=n+fixed.size();fixed.emplace_back(y,0);g.edge(v,y);
    }
    bool failed=false;
    vector<int> trials;
    for(int i=1;i<(1<<k);i+=2)if((k-2*popcount((unsigned)i))%3==0)trials.push_back(i);
    Solver sol(g);
    auto rec=[&](auto&&self,int i,int sum,int used)->void{
        if(failed)return;
        if(i==k){
            if(used<2)return;
            auto works=[&](int mask){
                int z=0;
                for(int h=0;h<k;h++)z+=(mask>>h&1?1:-1)*fixed[h].second;
                return z%3==0;
            };
            if(all_of(trials.begin(),trials.end(),works))return;
            ++labels;
            if(!sol.run(4,fixed)){
                erase_if(trials,[&](int b){return !works(b);});
                if(trials.empty()){
                ++bad;failed=true;
                if(bad<=4){
                    cout<<s<<" bip="<<bip<<" word=";
                    for(auto [v,x]:fixed)cout<<x;
                    cout<<" signs=";for(int z:sg)cout<<(z<0?'-':'+');cout<<" ports=";for(int z:ports)cout<<z<<" ";cout<<endl;
                }}
            }
            return;
        }
        for(int z=0;z<min(used+1,3);z++){
            
            fixed[i].second=z;self(self,i+1,sum+z*sg[i],max(used,z+1));
        }
    };
    rec(rec,0,0,0);
 }
 cerr<<"graphs="<<total<<" failure="<<bad<<" words="<<labels<<endl;
}
