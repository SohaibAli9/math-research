// Cover the finite range of class counts specified in FIELD.md.
// field_cover.py supplies the boxes. This program emits verified integer intervals
// for each residue modulo 16. One process, C++20, exact integer operations only.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <utility>
#include <vector>

using I = std::int64_t;
struct Box {I i,j,w,z;};
struct Segment {I lo=INT64_MAX,hi=-1;};
using Bands = std::array<std::vector<Segment>,16>;
constexpr int SHIFT=24;
constexpr I WIDTH=I(1)<<SHIFT;

static void check(bool b) {
    if (!b) throw std::logic_error("failed cover invariant");
}

static std::vector<bool> primes(I high) {
    // All the queried numbers are odd, no larger than 1+high^2/36.
    I upper=1+high*high/36;
    std::vector<bool> table(upper/2+1,true);
    table[0]=false;
    for (I p=3;p*p<=upper;p+=2) if (table[p/2])
        for (I k=p*p/2;k<=upper/2;k+=p) table[k]=false;
    return table;
}

static std::vector<Box> select_boxes(const std::vector<Box>& full,int divisor) {
    check(divisor>=1);
    auto boxes=full;
    if (divisor>1) {
        // This deterministic subset only reduces the running time. Any
        // subset proving interval coverage suffices. No statistical test.
        std::mt19937 gen(127);
        for (std::size_t k=boxes.size();k>1;--k)
            std::swap(boxes[k-1],boxes[gen()%k]);
        boxes.resize((boxes.size()+divisor-1)/divisor);
        std::sort(boxes.begin(),boxes.end(),[](Box x,Box y){
            return std::pair(x.i,x.j)<std::pair(y.i,y.j);
        });
    }
    return boxes;
}

static void stage(Bands& out,int n,I A,I C,const std::vector<Box>& full,
                  I low,I high,int divisor) {
    check(4<=n && n<=9 && 1<=low && low<=high && high<=50000);
    check(A>0 && A%2 && A<3000000000000LL && C>0 && C<8000000000LL);
    auto data=select_boxes(full,divisor);
    const auto prime=primes(high);
    const bool grid=n>=6;
    const I w=data.front().w,z=data.front().z;
    I left=INT64_MAX,right=INT64_MIN;
    for (auto [i,j,a,b]:data) {
        check(-3000000000LL<i && i<3000000000LL && 0<j && j<3000000000LL);
        check(0<a && a<500000 && 0<b && b<500000);
        if (grid) check(a==w && b==z);
        left=std::min(left,i-C/8-1);
        right=std::max(right,i+j+a+b);
    }
    I tested=0;
    for (I r=low+(3-low%6+6)%6;r<=high;r+=6) {
        const I tag=r*A%16;
        check(tag%2==1);
        const I origin=r*left;
        std::vector<Segment> buckets;
        if (grid) {
            I size=((right-left)*r>>SHIFT)+2;
            check(size>0 && size<30000000);
            buckets.resize(size);
        }
        auto& bands=out[tag];
        for (I f=1;9*f<r;f+=2) {
            const I s=r-8*f, pad=(r-1)*(s-1);
            const I length=r*w+s*z-2*pad;
            if (grid && (s>w+1 || r>z+1 || length<WIDTH-1)) continue;
            const I q=1+f*(r-9*f);
            check(q%2==1 && q>1 && std::size_t(q/2)<prime.size());
            if (!prime[q/2] || std::gcd(r,f)!=1) continue;
            check(std::gcd(s,r)==1 && (q-1)%(3*f)==0);
            if (!grid) {
                for (auto [i,j,a,b]:data) {
                    if (s>a+1 || r>b+1) continue;
                    I start=r*A/16+r*i+s*j-f*C+pad;
                    I end=start+r*a+s*b-2*pad;
                    if (start<=end) {
                        bands.push_back({start,end});
                        ++tested;
                    }
                }
            } else {
                // Starts in the same bucket differ by less than WIDTH. All
                // intervals have length at least WIDTH-1, endpoints included.
                const I shift=pad-f*C-origin;
                tested+=I(data.size());
                for (const auto& box:data) {
                    const I x=shift+r*box.i+s*box.j;
                    const I b=x>>SHIFT;
                    check(0<=x && std::size_t(b)<buckets.size());
                    Segment& t=buckets[b];
                    t.lo=std::min(t.lo,x);
                    t.hi=std::max(t.hi,x+length);
                }
            }
        }
        if (!grid) continue;
        Segment current;
        auto record=[&]() {
            if (current.hi<0 || current.hi-current.lo<A/100) return;
            const I offset=r*A/16+origin;
            bands.push_back({offset+current.lo,offset+current.hi});
        };
        for (const auto& b:buckets) if (b.hi>=0) {
            if (current.hi<0 || b.lo>current.hi+1) {
                record();
                current=b;
            } else current.hi=std::max(current.hi,b.hi);
        }
        record();
    }
    std::cout<<"checked "<<n<<' '<<low<<' '<<high<<' '<<data.size()<<' '<<tested<<'\n';
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    int n,m,steps;
    I A,C;
    check(bool(std::cin>>n>>A>>C>>m>>steps) && 0<m && m<=2000000 && 0<steps && steps<=10);
    std::vector<Box> full(m);
    for (auto& b:full) check(bool(std::cin>>b.i>>b.j>>b.w>>b.z));
    Bands intervals;
    for (int j=0;j<steps;++j) {
        int divisor;
        I low,high;
        check(bool(std::cin>>low>>high>>divisor));
        stage(intervals,n,A,C,full,low,high,divisor);
    }
    for (int r=1;r<16;r+=2) {
        auto& v=intervals[r];
        check(!v.empty());
        std::sort(v.begin(),v.end(),[](Segment a,Segment b){return a.lo<b.lo;});
        Segment prev=v.front();
        auto emit=[&]() {
            check(prev.lo>0 && prev.hi>=prev.lo && prev.hi<(INT64_MAX-15)/16);
            std::cout<<"range "<<r<<' '<<prev.lo*16+r<<' '<<prev.hi*16+r<<'\n';
        };
        for (const auto& s:v) {
            if (s.lo>prev.hi+1) {
                emit();
                prev=s;
            } else prev.hi=std::max(prev.hi,s.hi);
        }
        emit();
    }
}
