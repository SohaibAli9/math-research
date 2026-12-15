#include "solve.hpp"
#include <iostream>
#include <map>
#include <set>
using namespace std;
struct Multi{
 static constexpr int cap=128;
 int n,m;int nei[cap][16],deg[cap],count[cap],ind[cap][64],jnd[cap][64];int val[cap];int mask[cap];
 int nodes=0;
 void add(int v,int a,int b,int c){
    int u[3]={a,b,c};
    for(int i=0;i<3;i++){
        int x=u[i];
        if(find(nei[v],nei[v]+deg[v],x)==nei[v]+deg[v])nei[v][deg[v]++]=x;
        int j=count[x]++;if(j>=64)throw runtime_error("deg");
        ind[x][j]=u[(i+1)%3];jnd[x][j]=u[(i+2)%3];
    }
 }
 vector<pair<int,int>>edges{{0,1},{0,2},{1,2},{0,3},{1,4},{2,5},{3,5},{4,5}};
 void init(int mm,vector<int>lo,int denom){
    m=mm;n=6*m+1;
    fill_n(deg,n,0);fill_n(count,n,0);fill_n(mask,n,15);
    mask[n-1]=1;for(int i=3*m;i<5*m;++i)mask[i]=6;mask[3*m]=2;
    for(int a=0;a<6;a++)for(int i=0;i<m;i++){
        set<array<int,3>> done;
        vector<int>deltas={0};
        for(int e=0;e<edges.size();++e){
            auto [u,v]=edges[e];if(u!=a&&v!=a)continue;
            int k=u==a?v:u,s=u==a?1:-1;deltas.push_back((-lo[e]*s%denom+denom)%denom);
        }
        for(int delta:deltas){
            array<int,3>t;int d=0;
            for(int e=0;e<edges.size();++e){
                auto [u,v]=edges[e];if(u!=a&&v!=a)continue;
                int k=u==a?v:u,s=u==a?1:-1;
                t[d++]=k*m+(i*denom+delta+s*lo[e]+denom*m*10)%(denom*m)/denom;
            }
            if(d==2)t[2]=n-1;
            if(done.insert(t).second)add(a*m+i,t[0],t[1],t[2]);
        }
    }
 }
 vector<int> gauge(int mask,int x,int y,int z){
    vector<int>q={0},k(6),w={z,0,0,0,0,0,x,y};int a=1;
    for(int i=0;i<q.size();i++)for(int e=0;e<edges.size();e++)if(!(mask>>e&1)){
        auto [u,v]=edges[e];
        if(u==q[i]&&!(a>>v&1)){k[v]=k[u]+w[e];a|=1<<v;q.push_back(v);}
        if(v==q[i]&&!(a>>u&1)){k[u]=k[v]-w[e];a|=1<<u;q.push_back(u);}
    }
    if(a!=63)return {};
    for(int i=0;i<edges.size();i++)w[i]+=k[edges[i].first]-k[edges[i].second];
    return w;
 }
 bool dfs(int*s,vector<int>q){
    ++nodes;
    auto restrict=[&](int i,int ma){
        int x=s[i]&ma;if(!x)return false;
        if(x!=s[i]){s[i]=x;q.push_back(i);}return true;
    };
    for(int h=0;h<q.size();h++){
        int v=q[h];
        if(single(s[v]))for(int j=0;j<deg[v];j++)if(!restrict(nei[v][j],~s[v]))return false;
        for(int j=0;j<count[v];j++){
            int a=ind[v][j],b=jnd[v][j];
            if(!restrict(a,Solver::support(s[v],s[b]))||!restrict(b,Solver::support(s[v],s[a])))return false;
        }
    }
    int pos=-1,best=5;
    for(int i=0;i<n;++i){
        if(!single(s[i])&&__builtin_popcount(s[i])<best){best=__builtin_popcount(s[i]);pos=i;}
    }
    if(pos<0){for(int i=0;i<n;i++)val[i]=__builtin_ctz(s[i]);return true;}
    for(int a=s[pos];a;a&=a-1){
        int t[cap];copy_n(s,n,t);t[pos]=a&-a;
        if(dfs(t,{pos}))return true;
    }
    return false;
 }
 bool solve(){
    int s[cap];copy_n(mask,n,s);
    vector<int>q;for(int i=0;i<n;i++)if(mask[i]!=15)q.push_back(i);
    return dfs(s,q);
 }
};
int main(int argc,char**argv){
 Multi s;int floor=atoi(argv[1]);int ceiling=atoi(argv[2]);
 for(int ty=0;ty<2;ty++)for(int m=floor;m<=ceiling;m++){
    int total=0,ok=0;s.nodes=0;
    set<vector<int>> seen;
    for(int mask=0;mask<256;mask++)if(__builtin_popcount(mask)==3){
        vector<int>d=s.gauge(mask,100,100*ty,1);
        if(d.empty()||!seen.insert(d).second)continue;
        bool found=false;
        for(int a=0;a<m;a++)for(int b=0;b<m;b++)for(int d:{1,3,7,9}){
            int x=20*a+d,z=20*b+5;
            auto w=s.gauge(mask,x,ty*x,z);
            ++total;s.init(m,w,20);if(!s.solve())continue;++ok;
            if(!found){
                cout<<ty<<" "<<m<<" "<<mask<<" "<<x<<" "<<z<<" ";
                for(int i=0;i<6*m;i++)cout<<s.val[i];cout<<endl;found=true;
            }
        }
    }
    cerr<<"type="<<ty<<" m="<<m<<" total="<<total<<" ok="<<ok<<" nodes="<<s.nodes<<endl;
 }
}
