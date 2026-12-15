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
 void init(int mm,vector<pair<int,int>>edges,vector<int>lo,vector<int>hi){
    m=mm;n=6*m+1;
    fill_n(deg,n,0);fill_n(count,n,0);fill_n(mask,n,15);
    mask[n-1]=1;for(int i=3*m;i<5*m;++i)mask[i]=6;mask[3*m]=2;
    for(int a=0;a<6;a++)for(int i=0;i<m;i++){
        int od[3],g[3][16],l=0;
        for(int e=0;e<edges.size();++e){
            auto [u,v]=edges[e];if(u!=a&&v!=a)continue;
            int k=u==a?v:u,s=u==a?1:-1;od[l]=0;
            for(int j=lo[e];j<=hi[e];++j)g[l][od[l]++]=k*m+(i+j*s+m*100)%m;
            ++l;
        }
        if(l==2){g[2][0]=n-1;od[2]=1;}
        for(int x=0;x<od[0];++x)for(int y=0;y<od[1];y++)for(int z=0;z<od[2];z++)add(a*m+i,g[0][x],g[1][y],g[2][z]);
    }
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
 Multi s;
 vector<pair<int,int>>edges{{0,1},{0,2},{1,2},{0,3},{1,4},{2,5},{3,5},{4,5}};
 for(int m=2;m<=atoi(argv[1]);m++){
    int total=0,ok=0;s.nodes=0;
    for(int mask=0;mask<256;mask++)if(__builtin_popcount(mask)==3){
        vector<int>l(8),r(8);int pos[3],k=0;
        for(int i=0;i<8;i++)if(mask>>i&1)pos[k++]=i;
        int a=1;for(int h=0;h<6;h++)for(int i=0;i<8;i++)if(!(mask>>i&1)){
            auto [u,v]=edges[i];if(a>>u&1)a|=1<<v;if(a>>v&1)a|=1<<u;
        }
        if(a!=63)continue;
        for(int x=0;x<m;x++)for(int y=0;y<m;y++)for(int z=0;z<m;z++){
            l[pos[0]]=x;l[pos[1]]=y;l[pos[2]]=z;
            for(int i=0;i<8;i++)r[i]=l[i]+(mask>>i&1);
            ++total;
            s.init(m,edges,l,r);if(!s.solve())continue;++ok;
            if(ok<=6){
                cout<<"m="<<m<<" mask="<<mask<<" angles="<<x<<","<<y<<","<<z<<" w=";
                for(int i=0;i<6*m;i++)cout<<s.val[i];cout<<endl;
            }
        }
    }
    cerr<<"m="<<m<<" total="<<total<<" ok="<<ok<<" nodes="<<s.nodes<<endl;
 }
}
