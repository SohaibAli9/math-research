#include "solve.hpp"
#include <iostream>
using namespace std;
struct Circuits{
 int p,n,adj[1024][3];
 int steps=0;
 vector<int>c;
 int solution[1024];
 void init(int t,int x,int y,int z,int k){
    p=t;n=4*p;steps=0;
    int w[4][4]={};w[1][2]=x;w[2][3]=y;w[3][1]=z;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(w[i][j])w[j][i]=p-w[i][j];
    for(int u=0;u<4;u++)for(int i=0;i<p;i++){
        int r=0;
        for(int v=0;v<4;v++)if(v!=u)adj[4*i+u][r++]=4*((i+k*w[u][v])%p)+v;
    }
 }
 bool dfs(vector<int> s,vector<int>q){
   if(++steps>10000)return false;
   auto limit=[&](int i,int mask){
      int a=s[i]&mask;if(!a)return false;
      if(a!=s[i]){s[i]=a;q.push_back(i);}return true;
   };
   for(int l=0;l<(int)q.size();l++){
      int v=q[l];
      for(int w:adj[v]){
        if(single(s[v])&&!limit(w,~s[v]))return false;
        int*u=adj[w],a=u[0]==v?u[2]:u[0],b=u[1]==v?u[2]:u[1];
        if(!limit(a,Solver::support(s[v],s[b]))||!limit(b,Solver::support(s[v],s[a])))return false;
      }
   }
   int best=1024,pos=-1,used=0;
   for(int i=0;i<n;++i){
      if(single(s[i])){used|=s[i];continue;}
      int val=popcount((unsigned)s[i])*16;
      for(int j:adj[i]){if(single(s[j]))val-=2;for(int u:adj[j])if(single(s[u]))val--;}
      if(val<best){best=val;pos=i;}
   }
   if(pos<0){c=s;return true;}
   unsigned a=s[pos],rest=a&~used;
   for(unsigned v=(a&used)|(rest&-rest);v;v&=v-1){
      s[pos]=v&-v;if(dfs(s,{pos}))return true;
   }
   return false;
 }
 bool solve(int p,int x,int y,int z,int k){
    init(p,x,y,z,k);
    vector<int>s(n,15);
    s[0]=1;s[1]=2;
    if(!dfs(s,{0,1}))return false;
    for(int i=0;i<n;i++){
        unsigned a=0;
        for(int j:adj[i])a|=c[j];
        if(popcount(a)!=2||a&c[i])throw runtime_error("invalid");
        solution[(i%4)*p+(i/4*k)%p]=0;
    }
    for(int i=0;i<4;i++)for(int t=0;t<p;t++)solution[i*p+t]=c[4*(t*k%p)+i];
    return true;
 }
};
int main(){
 int p,a,b,c,d,all=0,maxs=0;
 Circuits s;
 while(cin>>p>>a>>b>>c>>d){
    if(4*p>1024)throw runtime_error("large");
    ++all;vector<pair<int,int>>trials;
    for(int k=1;k<p;k++){
        int sum=0;for(int x:{a,b,c})sum+=min(x*k%p,p-x*k%p);
        trials.emplace_back(sum,k);
    }
    sort(trials.begin(),trials.end());
    bool ok=false;
    for(auto [h,k]:trials)if(s.solve(p,a,b,c,k)){
        cout<<p<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<" ";
        for(int i=0;i<4*p;i++)cout<<countr_zero((unsigned)s.solution[i]);cout<<endl;
        ok=true;maxs=max(maxs,s.steps);break;
    }
    if(!ok){cerr<<"fail "<<p<<" "<<a<<" "<<b<<" "<<c<<" "<<d<<endl;return 1;}
 }
 cerr<<all<<" done, max nodes="<<maxs<<endl;
}
