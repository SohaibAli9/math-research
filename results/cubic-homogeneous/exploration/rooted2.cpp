#include "solve.hpp"
#include <iostream>
#include <map>
#include <set>
using namespace std;
int main(int argc,char**argv){
 string s; Graph g;
 map<string,int> classes;
 map<string,string> examples;
 int maxk=argc>1?atoi(argv[1]):7;
 int total=0;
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
    int k=0;
    for(int v=0;v<n;v++)k+=3-g.d[v];
    if(k<2||k>maxk)continue;
    ++total;
    fill_n(g.d+n,k,0);g.n+=k;
    vector<int> ports,sg;
    vector<pair<int,int>> fixed;
    for(int v=0;v<n;v++)while(g.d[v]!=3){
        ports.push_back(v);sg.push_back(side[v]);
        int y=n+fixed.size();fixed.emplace_back(y,0);g.edge(v,y);
    }
    Solver sol(g);
    set<string> fails;
    auto rec=[&](auto&&self,int i,int sum,int used)->void{
        if(i==k){
            labels++;
            int root=0,all=(1<<k)-1;
            for(int j=0;j<k;j++){
                unsigned colors=0;
                for(int sub=0;sub<k;sub++)if(sub!=j)colors|=1u<<fixed[sub].second;
                int b=fixed[j].second;
                if(popcount(colors)>2)continue;if((colors&~(1u<<b))==0)continue;
                int ok=0;
                fixed.emplace_back(ports[j],0);
                for(int a=0;a<4;a++)if(a!=b){
                    fixed.back().second=a;
                    if(sol.run(4,fixed))ok|=1<<a;
                    if(popcount(unsigned(ok))>=2)break;
                }
                fixed.pop_back();
                if(popcount(unsigned(ok))<2 && (colors&~((1u<<b)|ok))){
                    if(fails.empty()&&classes.size()<12) {
                    cout<<s<<" port="<<ports[j]<<" word=";for(auto p:fixed)cout<<p.second;cout<<" index="<<j<<" choices="<<ok<<endl;}
                    root++;
                }
            }
            if(root){
                string z(k,'0');
                for(auto [v,x]:fixed)z[v-n]+=x;
                
                sort(z.begin(),z.end());
                vector<int> lengths;
                for(int l=0;l<used;l++)lengths.push_back(count(z.begin(),z.end(),'0'+l));
                sort(lengths.begin(),lengths.end());
                string name;
                for(auto l:lengths)name+='0'+l;
                fails.insert(name);
            }
            return;
        }
        for(int z=0;z<min(used+1,argc>2?4:3);z++){
            fixed[i].second=z;self(self,i+1,sum+z*sg[i],max(used,z+1));
        }
    };
    rec(rec,0,0,0);
    if(!fails.empty()){
        string name=to_string(k)+(bip?"B":"G");
        for(auto f:fails)name+=" "+f;
        ++classes[name];if(!examples.count(name))examples[name]=s;
    }
 }
 for(auto [nm,k]:classes)cout<<nm<<" : "<<k<<" sample "<<examples[nm]<<'\n';
 cerr<<"graphs="<<total<<" words="<<labels<<endl;
}
