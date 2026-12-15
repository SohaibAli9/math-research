#include "solve.hpp"
#include <iostream>
using namespace std;
struct Circuits{
 int p,n,adj[2048][3],deg[2048];
 int steps;
 vector<int>c;
 int solution[2048];
 void init(int t,int x,int y,int z,int k){
    p=t;n=6*p;steps=0;
    int a[8][3]={{0,1,z},{0,2,0},{1,2,0},{0,3,0},{1,4,0},{2,5,0},{3,5,x},{4,5,y}};
    fill_n(deg,n,0);
    for(auto&row:a)for(int i=0;i<p;i++){
        int u=i*6+row[0],v=6*((i+k*row[2])%p)+row[1];
        adj[u][deg[u]++]=v;adj[v][deg[v]++]=u;
    }
    for(int i=0;i<n;++i)if(deg[i]==2)adj[i][2]=n;
 }
 bool dfs(vector<int> s,vector<int>q){
   if(++steps>2500)return false;
   auto limit=[&](int i,int mask){
      int a=s[i]&mask;if(!a)return false;
      if(a!=s[i]){s[i]=a;q.push_back(i);}return true;
   };
   for(int l=0;l<(int)q.size();l++){
      int v=q[l];
      for(int w:adj[v]){
        if(w==n)continue;
        if(single(s[v])&&!limit(w,~s[v]))return false;
        int*u=adj[w],a=u[0]==v?u[2]:u[0],b=u[1]==v?u[2]:u[1];
        if(!limit(a,Solver::support(s[v],s[b]))||!limit(b,Solver::support(s[v],s[a])))return false;
      }
   }
   int best=1024,pos=-1;
   for(int i=0;i<n;++i){
      if(single(s[i]))continue;
      int val=popcount((unsigned)s[i])*16;
      for(int j:adj[i]){if(j==n)continue;if(single(s[j]))val-=2;for(int u:adj[j])if(single(s[u]))val--;}
      if(val<best){best=val;pos=i;}
   }
   if(pos<0){c=s;return true;}
   unsigned a=s[pos];
   for(unsigned v=a;v;v&=v-1){
      s[pos]=v&-v;if(dfs(s,{pos}))return true;
   }
   return false;
 }
 bool solve(int p,int x,int y,int z,int k){
    init(p,x,y,z,k);
    vector<int>s(n+1,15);vector<int>q;
    s[n]=1;
    for(int i=0;i<n;i++){if(i%6==3||i%6==4)s[i]=6;q.push_back(i);}
    s[3]=2;
    if(!dfs(s,q))return false;
    for(int i=0;i<n;i++){
        unsigned a=0;
        for(int j:adj[i])a|=c[j];
        if(popcount(a)!=2||a&c[i])throw runtime_error("invalid");
    }
    for(int i=0;i<6;i++)for(int t=0;t<p;t++)solution[6*t+i]=c[6*(t*k%p)+i];
    return true;
 }
};
int main(){
 int p,a,b,c,all=0,maxs=0;
 Circuits s;
 while(cin>>p>>a>>b>>c){
    if(6*p>2048)throw runtime_error("large");
    ++all;vector<pair<int,int>>trials;
    for(int k=1;k<p;k++){
        int sum=0;for(int x:{a,b,c})sum+=min(x*k%p,p-x*k%p);
        trials.emplace_back(sum,k);
    }
    sort(trials.begin(),trials.end());
    bool ok=false;
    for(auto [h,k]:trials)if(s.solve(p,a,b,c,k)){
        cout<<p<<" "<<a<<" "<<b<<" "<<c<<" ";
        for(int i=0;i<6*p;i++)cout<<countr_zero((unsigned)s.solution[i]);cout<<endl;
        ok=true;maxs=max(maxs,s.steps);break;
    }
    if(!ok){cerr<<"fail "<<p<<" "<<a<<" "<<b<<" "<<c<<endl;return 1;}
 }
 cerr<<all<<" done, max nodes="<<maxs<<endl;
}
