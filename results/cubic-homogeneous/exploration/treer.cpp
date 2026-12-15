#include "../verification/menus.hpp"
#include <numeric>
#include <unordered_map>
using namespace std;

using Index=array<int,16>;
struct Sym{
    Index image;
    int which[16][5];
};
constexpr int N=13*13*13, ANY=4095;
constexpr int LOOSE=5, MARK=6;
int loc[12],out[12],letter[4][4],flip[12],pow13[3]={1,13,169};
unsigned ok[7][N][3],other[7][N][3],response[4096];
int norm[12][12][12];
unordered_map<uint64_t,Set> cover;
int pack(int a,int b,int c){return a+1+13*(b+1)+169*(c+1);}
bool legal(int x,int a,int b,int c){
    unsigned u=(1u<<a)|(1u<<b)|(1u<<c);
    return !(u>>x&1)&&popcount(u)==2;
}
// Position 2..4 specifies the port not on the top edge of the prism.
bool actual(int type,int a,int b,int c){
    int u[3]={loc[a],loc[b],loc[c]},v[3]={out[a],out[b],out[c]};
    if(type==0)return u[0]==u[1]&&u[0]==u[2]&&legal(u[0],v[0],v[1],v[2]);
    if(type==1){
        for(int i=0;i<3;i++)if(!legal(u[i],v[i],u[(i+1)%3],u[(i+2)%3]))return false;
        return true;
    }
    int z=type-2,x=(z+1)%3,y=(z+2)%3;
    for(int p=0;p<4;p++)for(int q=0;q<4;q++){
        if(legal(u[x],u[y],p,v[x])&&legal(u[y],u[x],q,v[y])&&legal(u[z],p,q,v[z])
        &&legal(p,u[x],q,u[z])&&legal(q,u[y],p,u[z]))return true;
    }
    return false;
}
void support(int type,int a,int b,int c){
    int p[3]={a,b,c};
    for(int z=0;z<8;++z){
        int w=0;
        for(int i=0;i<3;i++)if(z>>i&1)w+=pow13[i]*(p[i]+1);
        for(int i=0;i<3;i++){
            ok[type][w][i]|=1u<<p[i];
            other[type][w][i]|=1u<<flip[p[i]];
        }
    }
}
Set serve(int a,int b,int c){
    // All boxes accepting these three fixed outgoing half-edge pairs.
    Set m;
    for(int i=0;i<4;i++)if(i!=loc[a]&&i!=out[a])
    for(int j=0;j<4;j++)if(j!=loc[b]&&j!=out[b])
    for(int k=0;k<4;k++)if(k!=loc[c]&&k!=out[c]){
        m.set(id[code({out[a],out[b],out[c],i,j,k})]);
    }
    return m;
}
void init(){
    setup();
    int n=0;
    for(int i=0;i<4;i++)for(int j=0;j<4;j++)if(i!=j){
        loc[n]=i;out[n]=j;letter[i][j]=n++;
    }
    for(int i=0;i<12;i++)flip[i]=letter[out[i]][loc[i]];
    Set admitted[6];
    for(int a=0;a<12;a++)for(int b=0;b<12;b++)for(int c=0;c<12;c++){
        norm[a][b][c]=id[code({loc[a],loc[b],loc[c],out[a],out[b],out[c]})];
        auto m=serve(a,b,c);
        for(int t=0;t<5;t++)if(actual(t,a,b,c)){
            support(t,a,b,c);admitted[t]|=m;
        }
        // The middle vertex of a marked edge can be given colour 0.
        if(loc[a]==0&&loc[b]==0)support(MARK,a,b,c);
    }
    if(admitted[0]!=trivial||admitted[1]!=triangle)throw runtime_error("primitive lists");
    Set common=admitted[1]&admitted[2]&admitted[3]&admitted[4];
    Set states;
    for(int a=0;a<12;a++)for(int b=0;b<12;b++)for(int c=0;c<12;c++){
        if((serve(a,b,c)&~common).none()){
            support(LOOSE,a,b,c);states.set(norm[a][b][c]);
        }
    }
    if(common.count()!=27||states.count()!=5)throw runtime_error("loose states");
    for(int m=0;m<4096;m++)for(int a=0;a<12;a++)if(m>>a&1)for(int f=0;f<4;f++){
        if(f!=loc[a]&&f!=out[a])response[m]|=1u<<letter[out[a]][f];
    }
}
unsigned join(int t,unsigned a,unsigned b){
 unsigned m=0;
 for(;a;a&=a-1)for(unsigned z=b;z;z&=z-1)m|=ok[t][13*(1+flip[countr_zero(a)])+169*(1+flip[countr_zero(z)])][0];
 return m;
}
bool fit(unsigned a,unsigned b){for(;a;a&=a-1)if(b>>flip[countr_zero(a)]&1)return true;return false;}
struct Cell{
 unsigned x,y;
 int i,j,t,size;
 bool alive=true;
 bool dominates(const Cell&z)const{return !(z.x&~x)&&!(y&~z.y);}
};
int main(){
 init();
 vector<Cell> pool;
 vector<int> basis;
 auto add=[&](Cell b){
  if(!b.x)return;
  for(int k:basis)if(pool[k].dominates(b))return;
  for(int k:basis)if(fit(pool[k].x,b.x)&&!fit(pool[k].y,b.y)){
    cerr<<"bad "<<pool[k].size<<" "<<b.size<<" "<<k<<" "<<b.i<<","<<b.j<<","<<b.t<<" "<<b.x<<" "<<b.y<<endl;
    exit(1);
  }
  erase_if(basis,[&](int k){if(b.dominates(pool[k])){pool[k].alive=false;return true;}return false;});
  basis.push_back(pool.size());pool.push_back(b);
 };
 for(int i=0;i<12;i++){
    unsigned p=0;for(int j=0;j<12;j++)if(loc[j]==loc[i]&&out[j]!=out[i])p|=1u<<j;
    add({p,p,-1,-1,i,0});
 }
 for(int i=0;i<(int)pool.size();i++){
    Cell a=pool[i];if(!a.alive)continue;
    for(int j:vector<int>(basis))if(i>=j&&pool[j].alive){
        auto b=pool[j];
        unsigned u=join(LOOSE,a.x,b.x);
        if(u)for(int t=1;t<=4;t++) add({u,join(t,a.y,b.y),i,j,t,a.size+b.size+1});
    }
    if(i%100==0)cerr<<"progress "<<i<<" "<<pool.size()<<" "<<basis.size()<<endl;
 }
 cerr<<"done "<<pool.size()<<" "<<basis.size()<<endl;
}
