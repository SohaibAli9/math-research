#include "solve.hpp"
#include <iostream>
using namespace std;
struct Orth{
 const Graph&g;
 int n;
 int a[64],c[64];
 long long nodes=0;
 int S[64][24];
 bool pure;
 Orth(const Graph&h,bool p):g(h),n(g.n),pure(p){
    fill_n(a,n,0);fill_n(c,n,-1);
 }
 bool go(int left){
    nodes++;
    int best=-1,nopt=13;
    for(int v=0;v<n;v++)if(c[v]<0){
        int nsol=0;
        int line=15;
        for(int i=0;i<3;i++){
            int u=g.a[v][i];auto t=g.a[u];int x=t[0]==v?t[2]:t[0],y=t[1]==v?t[2]:t[1];
            if(c[u]!=-1)line&=~(1<<c[u]);
            if(c[x]!=-1&&c[y]!=-1){
                if(c[x]==c[y])line&=~(1<<c[x]);
                else line&=(1<<c[x])|(1<<c[y]);
            }
        }
        if(!line)return false;
        for(int t=1;t<=3;t++){
            if(v==0&&t!=1)continue;
            if(v==g.a[0][0]&&t!=2)continue;
            int z=line;
            for(int i=0;i<3;i++){
                int u=g.a[v][i];
                if(a[u]){
                    if(a[u]==t)z=0;
                    else z&=~(1<<(c[u]^a[u]^t));
                }
            }
            if(pure&&z)for(int i=0;i<3;i++){
                int u=g.a[v][i];auto d=g.a[u];int x=d[0]==v?d[2]:d[0],y=d[1]==v?d[2]:d[1];
                if(a[x]&&a[y]){
                    int seen=0;
                    for(int j:{x,y}){
                        int val=c[j]^a[j];
                        seen|=1<<val;
                    }
                    for(int j=0;j<4;j++)if(popcount((unsigned)seen|(1u<<(j^t)))!=2)z&=~(1<<j);
                }
            }
            if(v==0)z&=1;
            for(int j=0;j<4;j++)if(z>>j&1)S[left][nsol++]=4*t+j;
        }
        if(!nsol)return false;
        if(nsol<nopt){nopt=nsol;best=v;copy_n(S[left],nopt,S[left]+12);}
    }
    if(!left)return true;
    for(int i=0;i<nopt;i++){
        int z=S[left][12+i];
        a[best]=z/4;c[best]=z%4;
        if(go(left-1))return true;
        a[best]=0;c[best]=-1;
    }
    return false;
 }
 bool run(){
    if(!go(n))return false;
    for(int v=0;v<n;++v){
        unsigned seen=0,r=0;
        for(int j=0;j<3;j++){
            int b=g.a[v][j];
            if(a[v]==a[b]||c[v]==c[b]||(a[v]^a[b])==(c[v]^c[b]))throw runtime_error("invalid");
            seen|=1u<<c[b];r|=1u<<(c[b]^a[b]);
        }
        if(popcount(seen)!=2||(pure&&popcount(r)!=2))throw runtime_error("invalid row");
    }
    return true;
 }
};
int main(int argc,char**argv){
 string line;Graph g;long long cnt=0,neg=0,mx=0;
 while(getline(cin,line)){
    g.read6(line);if(!g.bridgeless())continue;bool good=true;
    for(auto [u,v]:g.edges()){Graph h=g;h.cut(u,v);if(!h.bridgeless()){good=false;break;}}
    if(!good)continue;
    Solver p(g);
    if(p.run(3)||!p.run(4))continue;
    ++cnt;
    Orth z(g,argc>1);
    if(!z.run()){
        ++neg;if(neg<25)cout<<line<<endl;
    }
    mx=max(mx,z.nodes);
 }
 cerr<<g.n<<" total="<<cnt<<" neg="<<neg<<" max="<<mx<<endl;
}
