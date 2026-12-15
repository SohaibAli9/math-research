#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using namespace std;
using Count=uint64_t;
struct Moves {
    int n;
    int a[40]{}, b[40]{};
    int number[40]{};
    int x[40][2]{}, y[40][2]{};
    Count cases=0,stuck=0,nodes=0;
    Moves(int m):n(m){}
    bool go(int d, unsigned left) {
        ++nodes;
        if(d+1==a[n-1] || d+1==b[n-1]) return true;
        for(int j=0;j<number[d];j++){
            auto bit=1u<<x[d][j];
            if((left & bit) && go(y[d][j],left ^ bit)) return true;
        }
        return false;
    }
    void edge(int u,int v,int i){
        if(!u) return;
        int j = number[u-1]++;
        x[u-1][j]=i; y[u-1][j]=v;
    }
    void check(){
        fill(number,number+n,0);
        for(int i=1;i<n-1;i++){
            edge(a[i],b[i],i);
            if(a[i]!=b[i]) edge(b[i],a[i],i);
        }
        ++cases;
        if(!go(a[0],~0u) && !go(b[0],~0u)){
            ++stuck;
            if(stuck<=2){
                cout<<"stuck n="<<n;
                for(int i=0;i<n;i++) cout<<" ("<<a[i]<<","<<b[i]<<")";
                cout<<endl;
            }
        }
    }
    // Place undirected edges in order of least unused vertex first.
    int v[40]{};
    uint64_t sums=0;
    void rec(int i,int p,int q,int hi,int lo) {
        if(i==n-1){

            check(); return;
        }
        while(p<n && v[p]==2) { p++; q=p; }
        if(p==n) throw logic_error("incomplete");
        ++v[p];
        for(int t=max(q,lo-p);t<n && t+p<=hi;t++){
            if(v[t]==2 || (sums>>(t+p)&1u)) continue;
            v[t]++;
            a[i]=p; b[i]=t;
            sums ^= uint64_t(1)<<(p+t);
            rec(i+1,p,t,hi,lo);
            sums ^= uint64_t(1)<<(p+t);
            v[t]--;
        }
        --v[p];
    }
    void all(){
        for(int u=0;u<=(n-2)/2;u++)for(int t=u+2;t<n;t++){
            if(t+u<n-1)continue;
            fill(v,v+n,0);
            v[0]++; v[u]++; v[t]++; v[n-1]++;
            a[0]=0; b[0]=u; a[n-1]=t; b[n-1]=n-1;
            rec(1,0,0,t+n-3,u+2);
        }
        cout<<"m="<<n<<" checked="<<cases<<" stuck="<<stuck<<" nodes="<<nodes<<endl;
    }
};
int main(int argc,char **argv){
    for(int m=3;m<=stoi(argv[1]);m++)Moves(m).all();
}
