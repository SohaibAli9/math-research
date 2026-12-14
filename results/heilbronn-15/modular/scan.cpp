// Enumerate lattice rectangles with two selected points on adjacent edges.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using Mask=uint64_t;
struct Point {int x,y;};
struct Search {
    int w,h,m,s,b,k;
    int need[4]{2,1,2,1};
    vector<Point> p;
    Mask side[4]{}, bad[64][64]{};
    unsigned long long boxes=0, eligible=0, leaves=0, nodes=0;
    int hits=0;
    bool select(Mask pool,Mask chosen, int edge){
        if(popcount(pool|chosen)<15) return false;
        while(edge<4 && popcount(side[edge]&chosen)>=need[edge]) ++edge;
        if(edge==4) ++nodes;
        if(popcount(chosen)==15){
            if(edge!=4) return false;
            ++hits;
            cout<<k<<" "<<m<<" "<<s<<" "<<b<<" "<<w<<" "<<h;
            for(Mask a=chosen;a;a&=a-1){
                auto q=p[countr_zero(a)];
                cout<<" "<<q.x<<" "<<q.y;
            }
            cout<<"\n";
            return true;
        }
        Mask candidates = edge<4 ? pool&side[edge] : pool;
        if(edge<4 && popcount(candidates| (chosen&side[edge]))<need[edge]) return false;
        if(edge==4 && popcount(chosen & (side[0]|side[1]|side[2]|side[3]))==popcount(chosen))
            ++leaves;
        while(candidates && popcount(pool|chosen)>=15){
            int i=countr_zero(candidates);
            Mask bit=Mask(1)<<i;
            pool ^= bit;
            candidates ^= bit;
            Mask next=pool;
            for(Mask a=chosen;a;a&=a-1)
                next &= ~bad[i][countr_zero(a)];
            if(select(next,chosen|bit,edge)) return true;
        }
        return false;
    }
    void run(){
        ++boxes;
        p.clear();
        fill(side,side+4,0);
        for(int x=0;x<=w;++x) for(int y=(s*x+b)%m;y<=h;y+=m){
            Mask bit=Mask(1)<<p.size();
            if(x==0) side[0]|=bit;
            if(x==w) side[1]|=bit;
            if(y==0) side[2]|=bit;
            if(y==h) side[3]|=bit;
            p.push_back({x,y});
            if(p.size()>63) {cerr<<"mask overflow\n";exit(2);}
        }
        if(p.size()<15) return;
        for(int e=0;e<4;++e) if(popcount(side[e])<need[e]) return;
        ++eligible;
        int n=p.size();
        for(int i=0;i<n;++i) for(int j=0;j<i;++j){
            Mask forbidden=0;
            int dx=p[i].x-p[j].x,dy=p[i].y-p[j].y;
            for(int t=0;t<n;++t)
                if(abs(dx*(p[t].y-p[j].y)-dy*(p[t].x-p[j].x))<k*m)
                    forbidden|=Mask(1)<<t;
            bad[i][j]=bad[j][i]=forbidden;
        }
        select((Mask(1)<<n)-1,0,0);
    }
};
int main(int argc,char** argv){
    if(argc!=4) return 1;
    Search a;
    a.k=atoi(argv[1]);
    for(a.m=atoi(argv[2]);a.m<=atoi(argv[3]);++a.m){
        // Swap axes and reflect both double contacts toward the origin. The slope is a unit.
        for(a.s=0;a.s<a.m;++a.s) if(gcd(a.s,a.m)==1)
        for(a.h=max(7,a.m);62*a.h*a.h<=1485*a.k*a.m;++a.h)
        for(a.w=a.h;62*a.w*a.h<=1485*a.k*a.m;++a.w)
        for(a.b=0;a.b<a.m;++a.b) a.run();
        cerr<<a.m<<" boxes "<<a.boxes<<" eligible "<<a.eligible<<" edge sets "<<a.leaves
            <<" nodes "<<a.nodes<<" hits "<<a.hits<<"\n";
    }
}
