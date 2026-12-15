#include "solve.hpp"
#include <iostream>
using namespace std;
struct Twists{
 const Graph&g;
 int edge[64][64],n,m,slot[64],rem[64],sum[64];
 int flip[64];
 vector<pair<int,int>> links;
 vector<int> counts;
 int cnt=0;
 Twists(const Graph&h):g(h),n(g.n),m(g.n*3/2){
    vector<int>q={0};int ind[64]={1};
    for(int i=0;i<q.size();i++){
        auto v=q[i];for(int j:g.a[v])if(!ind[j]){
            ind[j]=q.size()+1;q.push_back(j);links.emplace_back(v,j);
        }
    }
    for(auto [v,t]:g.edges()){
        bool has=false;for(auto [i,j]:links)if((v==i&&t==j)||(t==i&&v==j)){has=true;break;}
        if(!has)links.emplace_back(v,t);
    }
    reverse(links.begin(),links.end());fill_n(flip,m,0);
    for(int i=0;i<m;i++){
        auto [a,b]=links[i];edge[a][b]=edge[b][a]=i;
    }
    int r=m-n+1;
    for(int i=0;i<r;i++){
        int flag=1<<(2*i);flip[i]|=flag;
        auto [a,b]=links[i];while(a!=b){
            if(ind[b]>ind[a])swap(a,b);
            int k=m-ind[a]+1;flip[k]|=flag;a=links[k].first;
        }
    }
    fill_n(rem,n,3);fill_n(sum,n,0);counts.resize(1<<(2*r));
 }
 void run(int i,int cur){
    if(i==m){counts[cur]++;cnt++;return;}
    auto [a,b]=links[i];--rem[a];--rem[b];
    for(int j=0;j<3;j++){
        if((!rem[a]&&(sum[a]+j)%3==0)||(!rem[b]&&(sum[b]+j)%3==0))continue;
        sum[a]+=j;sum[b]+=j;
        run(i+1,cur^(flip[i]*(j+1)));
        sum[a]-=j;sum[b]-=j;
    }
    ++rem[a];++rem[b];
 }
};
int main(){
    Graph g;string line;
    while(getline(cin,line)){
        g.read6(line);if(!g.bridgeless())continue;
        bool c3=true;
        for(auto [v,t]:g.edges()){Graph p=g;p.cut(v,t);if(!p.bridgeless()){c3=false;break;}}
        if(!c3)continue;
        Twists x(g);x.run(0,0);
        auto &f=x.counts;
        cout<<line<<" n="<<g.n<<" total="<<x.cnt<<" base="<<f[0]<<" min="<<*min_element(f.begin(),f.end())<<" bad="<<count(f.begin(),f.end(),0)<<" max="<<*max_element(f.begin(),f.end())<<endl;
    }
}
