// Rectangle enumeration for both sizes at once. See RESULT.md for pruning rules.
#include <algorithm>
#include <bitset>
#include <cmath>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct Point {int x,y;};
long long nodes=0, pools=0, hits=0;
template<int N> struct Search {
    using Set=bitset<N>;
    Point p[N];
    Set allowed[N][N],mates[N],slabs[2][N];
    bool ready[N][N];
    int k,m,s,b,lo,hi,limit[17],n,path[16];

    // Every line in either parallel family can contain at most two points.
    bool capacity(Set avail,int depth,int need){
        for(int d=0;d<2;++d){
            Set rest=avail;
            int cap=depth;
            for(int j=0;j<depth;++j){
                Set used=rest & slabs[d][path[j]];
                cap+=used.any(); // already selected twice implies used is empty
                rest ^= used;
            }
            while(rest.any() && cap<need){
                auto i=rest._Find_first();
                if(i>=N)abort();
                Set group=rest & slabs[d][i];
                cap+=1+(group.count()>1);
                rest ^= group;
            }
            if(cap<need)return false;
        }
        return true;
    }
    const Set& compatible(int i,int j){
        if(!ready[i][j]){
            Set z;
            auto [x,y]=p[i]; auto [u,v]=p[j];
            for(int l=i+1;l<n;++l){
                auto [a,c]=p[l];
                if(abs((x-u)*(c-v)-(y-v)*(a-u))>=k*m)z.set(l);
            }
            allowed[i][j]=z;
            ready[i][j]=true;
        }
        return allowed[i][j];
    }
    void dfs(Set avail,int depth,int left,int bottom,int w,int h){
        ++nodes;
        if(depth>=15){
            if(w>=h && h>=lo && w*h<=limit[depth] && left==2 && bottom==2){
                cout<<depth<<' '<<k<<' '<<m<<' '<<s<<' '<<b<<' '<<w<<' '<<h;
                for(int j=0;j<depth;++j)cout<<' '<<p[path[j]].x<<' '<<p[path[j]].y;
                cout<<'\n'; ++hits;
            }
            if(depth==16)return;
        }
        int need=(depth==15 || max(w,h)*max(h,lo)>limit[15])?16:15;
        if(depth+int(avail.count())<need)return;
        if(depth>=4 && depth<=10 && avail.count()<24 && !capacity(avail,depth,need))return;
        while(depth+int(avail.count())>=need){
            int i=avail._Find_first();
            if(i>=N)abort();
            auto [x,y]=p[i];
            if(left<2 && x)return;
            if(left==2 && bottom<2 && y)return;
            avail.reset(i);
            Set next=avail & mates[i];
            for(int j=0;j<depth;++j){
                next &= compatible(i,path[j]);
                if(depth+1+int(next.count())<need)break;
            }
            if(depth+1+int(next.count())<need)continue;
            path[depth]=i;
            dfs(next,depth+1,left+(x==0),bottom+(y==0),max(w,x),max(h,y));
        }
    }
    void run(const vector<Point>& pts,int level,int mod,int slope,int offset,int low,int high){
        ++pools;
        k=level;m=mod;s=slope;b=offset;lo=low;hi=high;
        limit[15]=1485*k*m/62;
        limit[16]=341*k*m/14;
        n=pts.size();
        copy(pts.begin(),pts.end(),p);
        Set all;
        // Two short, nonparallel lattice directions. Any distinct directions work.
        Point u{1,s},v{0,m};
        auto norm=[](Point a){return a.x*a.x+a.y*a.y;};
        for(;;){
            if(norm(v)<norm(u))swap(u,v);
            int dot=u.x*v.x+u.y*v.y;
            if(2*abs(dot)<=norm(u))break;
            int t=lround(double(dot)/norm(u));
            v={v.x-t*u.x,v.y-t*u.y};
        }
        for(int i=0;i<n;++i){
            all.set(i);
            mates[i].reset();
            for(auto& d:slabs)d[i].reset();
            for(int j=0;j<n;++j){
                ready[i][j]=false;
                int a=p[j].x-p[i].x,c=p[j].y-p[i].y;
                if(u.x*c==u.y*a)slabs[0][i].set(j);
                if(v.x*c==v.y*a)slabs[1][i].set(j);
                if(max(p[i].x,p[j].x)*max(p[i].y,p[j].y)<=limit[16])mates[i].set(j);
            }
        }
        dfs(all,0,0,0,0,0);
    }
};
static Search<128> small;
static Search<256> large_pool;

void enumerate(int k,int m,int s,int b,int lo,int hi){
    int L=341*k*m/14;
    if(b+m>hi)return;
    int x0=0;
    while((x0*s+b)%m!=0)++x0;
    if((x0+m)*lo>L)return;
    vector<Point> pts;
    for(int x=0;x*lo<=L;++x)
        for(int y=(s*x+b)%m;y<=hi && x*y<=L;y+=m)
            pts.push_back({x,y});
    if(pts.size()<15)return;
    if(pts.size()>128 && lo<hi){
        int mid=(lo+hi)/2;
        enumerate(k,m,s,b,lo,mid);
        enumerate(k,m,s,b,mid+1,hi);
        return;
    }
    if(pts.size()>256)abort();
    auto priority=[](Point p){return !p.x?0:!p.y?1:2;};
    sort(pts.begin(),pts.end(),[&](Point a,Point b){
        if(priority(a)!=priority(b))return priority(a)<priority(b);
        return a.x+a.y>b.x+b.y;
    });
    if(pts.size()<=128)small.run(pts,k,m,s,b,lo,hi);
    else large_pool.run(pts,k,m,s,b,lo,hi);
}
int main(int argc,char**argv){
    if(argc!=4)return 1;
    int k=atoi(argv[1]);
    if(k<1||k>5||atoi(argv[2])<1||atoi(argv[3])>121)return 2;
    for(int m=atoi(argv[2]);m<=atoi(argv[3]);++m){
        int L=341*k*m/14, hi=0;
        while((hi+1)*(hi+1)<=L)++hi;
        if(hi>=max(m,7))
            for(int s=0;s<m;++s)if(gcd(s,m)==1)
                for(int b=0;b<m;++b)enumerate(k,m,s,b,max(7,m),hi);
        cerr<<m<<" pools "<<pools<<" nodes "<<nodes<<" hits "<<hits<<'\n';
    }
}
