// Second enumeration. Search all widths and heights at once for each affine coset.
#include <algorithm>
#include <cstdint>
#include <bit>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Bits=__uint128_t;
int size_of(Bits a){return popcount(uint64_t(a))+popcount(uint64_t(a>>64));}
int first(Bits a){return uint64_t(a)?countr_zero(uint64_t(a)):64+countr_zero(uint64_t(a>>64));}
struct Pt{int x,y;};
struct Run{
    int k,m,s,b,limit,low,high;
    vector<Pt> pts;
    Bits mask[128][128], mates[128],left,bottom;
    int selected[15];
    long long nodes=0,cosets=0,boxes=0,hits=0;
    int largest=0;
    bool dfs(Bits avail,int depth,int l,int bot){
        ++nodes;
        if(depth==15){
            int w=0,h=0;
            for(int i:selected){w=max(w,pts[i].x);h=max(h,pts[i].y);}
            if(l!=2||bot!=2||w<h||h<low||w*h>limit)return false;
            cout<<k<<" "<<m<<" "<<s<<" "<<b<<" "<<w<<" "<<h;
            for(int i:selected) cout<<" "<<pts[i].x<<" "<<pts[i].y;
            cout<<"\n";
            ++hits;
            return true;
        }
        // Points sorted left edge first, then bottom edge, then interior.
        while(depth+size_of(avail)>=15){
            int i=first(avail);
            if(l<2 && pts[i].x!=0) return false;
            if(l==2 && bot<2 && pts[i].y!=0) return false;
            avail &= avail-1;
            Bits next=avail & mates[i];
            for(int j=0;j<depth;++j) next &= mask[i][selected[j]];
            selected[depth]=i;
            dfs(next,depth+1,l+(pts[i].x==0),bot+(pts[i].y==0));
        }
        return false;
    }
    void solve(){
        ++cosets;
        pts.clear();
        for(int y=0;y<=high && y*y<=limit;++y)
            for(int x=0;x*max(low,y)<=limit;++x)
                if((x*s+b)%m==y%m)pts.push_back({x,y});
        int n=pts.size();
        largest=max(largest,n);
        if(n<15)return;
        if(n>127){
            if(high==low) abort();
            int a=low,z=high,mid=(a+z)/2;
            high=mid; solve(); high=z;
            low=mid+1; solve(); low=a;
            return;
        }
        auto priority=[](Pt p){return !p.x?0:!p.y?1:2;};
        sort(pts.begin(),pts.end(),[&](Pt a,Pt b){
            if(priority(a)!=priority(b))return priority(a)<priority(b);
            return a.x+a.y>b.x+b.y;
        });
        left=bottom=0;
        for(int i=0;i<n;++i){
            if(!pts[i].x)left|=Bits(1)<<i;
            if(!pts[i].y)bottom|=Bits(1)<<i;
        }
        if(size_of(left)<2||size_of(bottom)<2)return;
        ++boxes;
        for(int i=0;i<n;++i){
            mates[i]=0;
            auto [x,y]=pts[i];
            for(int j=0;j<i;++j){
                auto [u,v]=pts[j];
                if(max(x,u)*max(y,v)>limit) continue;
                mates[j]|=Bits(1)<<i;
                Bits allowed=0;
                for(int t=i+1;t<n;++t){
                    auto [a,c]=pts[t];
                    int twice=x*(v-c)+u*(c-y)+a*(y-v);
                    if(abs(twice)>=k*m)allowed|=Bits(1)<<t;
                }
                mask[i][j]=allowed;
            }
        }
        dfs((Bits(1)<<n)-1,0,0,0);
    }
};
int main(int argc,char** argv){
    if(argc!=4)return 1;
    Run r;
    r.k=atoi(argv[1]);
    for(r.m=atoi(argv[2]);r.m<=atoi(argv[3]);++r.m){
        r.low=max(7,r.m); r.high=24*r.k;
        r.limit=1485*r.k*r.m/62;
        if(r.low*r.low>r.limit)continue;
        for(r.s=0;r.s<r.m;++r.s) if(gcd(r.s,r.m)==1)
            for(r.b=0;r.b<r.m;++r.b)r.solve();
        cerr<<r.m<<" cosets "<<r.cosets<<" eligible "<<r.boxes<<" nodes "<<r.nodes
            <<" largest "<<r.largest<<" hits "<<r.hits<<"\n";
    }
}
