#include "solve.hpp"
#include <iostream>
#include <map>
#include <set>
using namespace std;
struct Multi{
 int n,m;int nei[64][16],deg[64],count[64],ind[64][36],jnd[64][36];int val[64];
 int w[4][4];int nodes=0;
 void add(int v,int a,int b,int c){
    int u[3]={a,b,c};
    for(int i=0;i<3;i++){
        int x=u[i];
        if(find(nei[v],nei[v]+deg[v],x)==nei[v]+deg[v])nei[v][deg[v]++]=x;
        int j=count[x]++;ind[x][j]=u[(i+1)%3];jnd[x][j]=u[(i+2)%3];
    }
 }
 void init(int mm,int x,int y,int z,int path){
    m=mm;n=4*m;
    fill_n(deg,n,0);fill_n(count,n,0);int p=10*m;
    for(int i=0;i<4;i++)fill_n(w[i],4,0);
    if(path){w[0][1]=x;w[1][2]=y;w[2][3]=z;}
    else{w[1][2]=x;w[2][3]=y;w[3][1]=z;}
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(w[i][j])w[j][i]=p-w[i][j];
    for(int a=0;a<4;a++)for(int i=0;i<m;i++){
        set<array<int,3>> done;
        for(int k=0;k<10;k++){
            array<int,3>t;int d=0;
            for(int b=0;b<4;b++)if(a!=b)t[d++]=b*m+(i*10+k+w[a][b])%p/10;
            if(done.insert(t).second)add(a*m+i,t[0],t[1],t[2]);
        }
    }
 }
 bool dfs(unsigned*s,Bits pending){
    ++nodes;
    auto restrict=[&](int i,unsigned mask){
        unsigned x=s[i]&mask;if(!x)return false;
        if(x!=s[i]){s[i]=x;pending|=bit(i);}return true;
    };
    while(pending){
        int v=first(pending);pending&=pending-1;
        if(single(s[v]))for(int j=0;j<deg[v];j++)if(!restrict(nei[v][j],~s[v]))return false;
        for(int j=0;j<count[v];j++){
            int a=ind[v][j],b=jnd[v][j];
            if(!restrict(a,Solver::support(s[v],s[b]))||!restrict(b,Solver::support(s[v],s[a])))return false;
        }
    }
    int pos=-1,best=5;unsigned used=0;
    for(int i=0;i<n;++i){
        if(single(s[i]))used|=s[i];
        else if(popcount(s[i])<best){best=popcount(s[i]);pos=i;}
    }
    if(pos<0){for(int i=0;i<n;i++)val[i]=countr_zero(s[i]);return true;}
    unsigned rest=s[pos]&~used;
    for(unsigned a=(s[pos]&used)|(rest&-rest);a;a&=a-1){
        unsigned t[64];copy_n(s,n,t);t[pos]=a&-a;
        if(dfs(t,bit(pos)))return true;
    }
    return false;
 }
 bool solve(){
    unsigned s[64];fill_n(s,n,15);s[0]=1;s[nei[0][0]]=2;
    return dfs(s,1|bit(nei[0][0]));
 }
};
int main(int argc,char**argv){
 Multi s;
 int path=atoi(argv[1]);
 for(int m=2;m<=atoi(argv[2]);m++){
    int total=0,ok=0;s.nodes=0;
    set<array<int,3>>seen;
    for(int x=0;x<m;x++)for(int y=0;y<m;y++)for(int z=0;z<m;z++){
        for(int a:{1,9})for(int b:{2,8})for(int c:{3,7}){
            int X=10*x+a,Y=10*y+b,Z=10*z+c;
            s.init(m,X,Y,Z,path);
            ++total;
            if(!s.solve())continue;++ok;
            if(seen.insert({x,y,z}).second&&ok<=8){
                cout<<"m="<<m<<" angles="<<X<<","<<Y<<","<<Z<<" w=";
                for(int i=0;i<4*m;i++)cout<<s.val[i];cout<<endl;
            }
        }
    }
    cerr<<"path="<<path<<" m="<<m<<" total="<<total<<" ok="<<ok<<" floor="<<seen.size()<<" nodes="<<s.nodes<<endl;
 }
}
