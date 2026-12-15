#include "solve.hpp"
#include <iostream>
#include <array>
using namespace std;

using Word=array<int,6>;
struct Pole {
    Graph h;
    int ends[3],n;
    explicit Pole(const Graph&g,int z) {
        n=g.n-1;
        h.n=n+3;fill_n(h.d,h.n,0);
        for(auto [i,j]:g.edges())if(i!=z&&j!=z)h.edge(i-(i>z),j-(j>z));
        for(int k=0;k<3;k++){
            int v=g.a[z][k];
            ends[k]=v-(v>z);
            h.edge(ends[k],n+k);
        }
    }
    void mark(int a,int b) {
        h.cut(a,b);int t=h.n++;h.d[t]=0;h.edge(a,t);h.edge(t,b);
    }
    bool check(const Word&w){
        Solver s(h);fill_n(s.start,h.n,15);Bits init=0;
        for(int j=0;j<3;j++){
            s.start[n+j]=bit(w[j]);
            s.start[ends[j]]=15^bit(w[j])^bit(w[j+3]);
            init|=bit(n+j)|bit(ends[j]);
        }
        // Unused colours appearing in a menu are distinguished, so for
        // this check use only literal branching, with no colour symmetry.
        auto dfs=[&](auto&&self,Bits*v,Bits q)->bool{
            if(!s.propagate(v,q))return false;
            int k=-1,score=100;
            for(int i=0;i<h.n;i++)if(!single(v[i])){
                int c=popcount(v[i])*5;
                for(int j=0;j<h.d[i];j++)c-=single(v[h.a[i][j]]);
                if(c<score){score=c;k=i;}
            }
            if(k<0){
                for(int i=0;i<h.n;i++){
                    if(!single(v[i])||v[i]>8)throw runtime_error("unassigned");
                    Bits z=0;
                    for(int j=0;j<h.d[i];j++)z|=v[h.a[i][j]];
                    if((v[i]&z)||(h.d[i]==3&&popcount(z)!=2))throw runtime_error("bad star");
                }
                for(int j=0;j<3;j++)if(v[n+j]!=bit(w[j])||((bit(w[j])|bit(w[3+j]))&v[ends[j]]))throw runtime_error("menu");
                return true;
            }
            for(Bits o=v[k];o;o&=o-1){Bits t[64];copy_n(v,h.n,t);t[k]=o&-o;if(self(self,t,bit(k)))return true;}
            return false;
        };
        return dfs(dfs,s.start,init);
    }
};

vector<Word> alphabet(bool all) {
    Word w;
    vector<Word> a;
    auto rec=[&](auto&&self,int i,int k)->void{
        if(i==6){
            unsigned y=0;
            for(int j=0;j<3;j++)y|=1u<<w[j];
            if(all||(k<=3&&popcount(y)==2))a.push_back(w);
            return;
        }
        for(int z=0;z<min(k+1,4);z++){
            if(i>=3&&w[i-3]==z)continue;
            w[i]=z;self(self,i+1,max(k,z+1));
        }
    };
    rec(rec,0,0);
    if(a.size()!=(all?74u:24u))throw runtime_error("menus");
    return a;
}
int main(int argc,char**argv){
    bool all=false,marked=false;
    for(int i=1;i<argc;i++){
        string t=argv[i];
        if(t=="--all")all=true;else if(t=="--mark")marked=true;else throw runtime_error("option");
    }
    Graph g;string line;
    unsigned long total=0,poles=0,tries=0,fail=0;
    auto tests=alphabet(all);
    while(getline(cin,line)){
        g.read6(line);if(!g.bridgeless())continue;
        bool c3=true;
        for(auto [v,t]:g.edges()){Graph p=g;p.cut(v,t);if(!p.bridgeless()){c3=false;break;}}
        if(!c3)continue;
        ++total;
        for(int i=0;i<g.n;i++){
            Pole a(g,i);
            auto attempt=[&](Pole&holder,int x,int y){
                ++poles;
                for(auto w:tests){
                    ++tries;
                    if(!holder.check(w)){
                        ++fail;
                        if(fail<=20){cout<<line<<" "<<i<<" "<<x<<" "<<y<<" ";for(int c:w)cout<<c;cout<<endl;}
                        break;
                    }
                }
            };
            if(marked)for(auto [x,y]:a.h.edges()){
                if(y>=a.n)continue;
                Pole b=a;b.mark(x,y);
                attempt(b,x,y);
            }
            else attempt(a,-1,-1);
        }
    }
    cerr<<"n="<<g.n<<" graphs="<<total<<" poles="<<poles<<" tries="<<tries<<" fail="<<fail<<endl;
}
