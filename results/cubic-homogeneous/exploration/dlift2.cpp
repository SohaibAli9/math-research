#include "solve.hpp"
#include <iostream>
using namespace std;
struct Test{
 const Graph&g;
 int allowed[6];bool row[6][6][6][6];
 int colors[64];
 Test(const Graph&h):g(h){
    for(int i=0;i<6;i++)allowed[i]=i<3?7|(1<<(i+3)):(63^(1<<i))&((1<<(i-3))|56);
    for(int i=0;i<6;i++)for(int x=0;x<6;x++)for(int y=0;y<6;y++)for(int z=0;z<6;z++){
        unsigned uv=0,st=0,d=0;
        for(int w:{x,y,z}){
            if(w<3)uv|=1u<<w;
            else {d++;st|=1u<<(w-3);}
        }
        bool ok=i<3?(d?(uv>>i&1||popcount(uv)>=2):((uv|1u<<i)==7)):(d<=1||popcount(st)==2);
        row[i][x][y][z]=ok&&(allowed[i]>>x&allowed[i]>>y&allowed[i]>>z&1);
    }
 }
 int cnt=0,limit;
 bool dfs(int depth,int used){
    if(depth==g.n)return true;
    int pos=-1,mask=127;
    for(int i=0;i<g.n;i++)if(colors[i]<0){
        int m=limit;
        for(int u:g.a[i]){
            int b=colors[u];if(b<0)continue;
            m&=allowed[b];
            const int*p=g.a[u];int x=colors[p[0]==i?p[2]:p[0]],y=colors[p[1]==i?p[2]:p[1]];
            if(x!=-1&&y!=-1)for(int j=0;j<6;j++)if(!row[b][x][y][j])m&=~(1u<<j);
        }
        const int*p=g.a[i];int u=colors[p[0]],v=colors[p[1]],w=colors[p[2]];
        if(min(u,min(v,w))>=0)for(int j=0;j<6;j++)if(!row[j][u][v][w])m&=~(1u<<j);
        if(!m)return false;
        if(popcount(unsigned(m))<popcount(unsigned(mask))){mask=m;pos=i;}
    }
    for(int j=0;j<6;j++)if(mask>>j&1 && j%3<=used){
        colors[pos]=j;if(dfs(depth+1,max(used,j%3+1)))return true;colors[pos]=-1;
    }
    return false;
 }
 bool solve(int lim){
    fill_n(colors,g.n,-1); limit=lim;return dfs(0,0);
 }
};
int main(){
    Graph g;string line;
    int total=0,bad=0,low=0,dom=0;
    while(getline(cin,line)){
        g.read6(line);Test x(g);++total;
        if(x.solve(9))continue;
        if(++low<12)cout<<"rare "<<line<<endl;
        if(x.solve(7))continue;
        if(++dom<12)cout<<"veryrare "<<line<<endl;
        if(x.solve(63)){if(dom<=4){for(int i=0;i<g.n;i++)cout<<x.colors[i];cout<<endl;}continue;}
        if(++bad<=4)cout<<line<<endl;
    }
    cerr<<"n="<<g.n<<" graphs="<<total<<" no12="<<low<<" nodom="<<dom<<" fail="<<bad<<endl;
}
