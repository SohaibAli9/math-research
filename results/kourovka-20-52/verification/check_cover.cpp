// Independent interval control for FIELD.md. Complete aligned blocks only.
// Unlike field_cover.cpp it does not merge intervals sharing a left bucket.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <utility>
#include <vector>

using I = std::int64_t;
using U = std::uint64_t;
using Point = std::pair<I,I>;
constexpr I CAP=50000;
constexpr int SHIFT=22;
constexpr I K=I(1)<<SHIFT;

static void check(bool b) {
    if (!b) throw std::logic_error("secondary coverage invariant");
}

static std::vector<bool> sieve() {
    const I top=CAP*CAP/36+1;
    std::vector<bool> v(top+1,true);
    v[0]=v[1]=false;
    for (I p=2;p*p<=top;++p) if (v[p])
        for (I i=p*p;i<=top;i+=p) v[i]=false;
    return v;
}

static void small(const std::vector<bool>& prime) {
    constexpr I low=100000000000LL,high=18000000000000LL;
    std::array<std::vector<Point>,16> records;
    for (int line=0;line<4;++line) {
        I A,B,u,v,x,y;
        check(bool(std::cin>>A>>B>>u>>v>>x>>y));
        for (I f=1;9*f<CAP;f+=2) {
            // q=1+6 f k, complement size 3f and kernel class count f+6k.
            for (I k=1;9*f+6*k<=CAP;++k) {
                I q=1+6*f*k;
                if (!prime[q]) continue;
                I s=f+6*k,r=s+8*f;
                if (s>v-u+1 || r>y-x+1 || std::gcd(r,s)!=1) continue;
                I h=16*(s-1)*(r-1);
                I a=s*(A+16*(u+x))+8*f*(B+16*u)+h;
                I b=s*(A+16*(v+y))+8*f*(B+16*v)-h;
                check(a%2 && a%16==b%16);
                if (a<=b && b>=low && a<=high) records[a%16].emplace_back(a,b);
            }
        }
    }
    for (I i=1;i<16;i+=2) {
        auto& v=records[i];
        std::sort(v.begin(),v.end());
        I next=low+i;
        for (auto [a,b]:v) {
            if (a>next) break;
            next=std::max(next,b+16);
        }
        check(next>high);
    }
    std::cout<<"PASS secondary exact progression check "<<low<<' '<<high<<std::endl;
}

struct Marked {
    I left,end;
    std::vector<U> marks;
    Marked(I a, I b):left((a/16)>>SHIFT),end(((b/16)>>SHIFT)+1),
                    marks((end-left+63)/64) {}
    void mark(I a,I b) {
        // Every integer in block [x*K,(x+1)*K) must belong to [a,b].
        I s=std::max(left,(a+K-1)>>SHIFT),t=std::min(end,(b+1)>>SHIFT);
        if (s>=t) return;
        s-=left; t-=left;
        I i=s/64,j=(t-1)/64;
        const U l=~U(0)<<(s%64),r=~U(0)>>(63-(t-1)%64);
        if (i==j) marks[i]|=l&r;
        else {
            marks[i]|=l; marks[j]|=r;
            for (I p=i+1;p<j;++p) marks[p]=~U(0);
        }
    }
    I gaps(int residue) const {
        I count=0;
        for (std::size_t j=0;j<marks.size();++j) {
            U empty=~marks[j];
            if (j==marks.size()-1 && (end-left)%64)
                empty &= (U(1)<<((end-left)%64))-1;
            if (empty && !count)
                std::cerr<<"unmarked "<<residue<<" near "
                         <<16*K*(left+I(j)*64+std::countr_zero(empty))+residue<<'\n';
            count+=std::popcount(empty);
        }
        return count;
    }
};

static void high(int n,const std::vector<bool>& prime) {
    I lo,hi,A,B,m;
    check(bool(std::cin>>lo>>hi>>A>>B>>m));
    check(6<=n && n<=9 && m>0 && m<=2000000 && 0<lo && lo<hi);
    std::vector<Point> boxes(m);
    for (auto& [i,j]:boxes) {
        check(bool(std::cin>>i>>j));
        check(A+16*(i+j)>0 && B+16*i>0);
    }
    std::mt19937 rng(387);
    for (std::size_t k=boxes.size();k>1;--k)
        std::swap(boxes[k-1],boxes[rng()%k]);
    I missed=0,checked=0;
    for (int tag=1;tag<16;tag+=2) {
        Marked blocks(lo,hi);
        for (I r=(n==9?4401:3003);r<=(n==9?16900:49998);r+=6) {
            if (r*A%16!=tag) continue;
            const int divisor=n==9?(r<7000?3:8):n==8?4:n==7?2:1;
            const I number=(m+divisor-1)/divisor;
            for (I k=1;6*k<r;++k) {
                // Pick k so that (r-6*k)/9 is an odd integer.
                I z=(r-6*k)%9;
                if (z!=0) continue;
                I f=(r-6*k)/9,s=f+6*k;
                if (s>9001 || std::gcd(f,k)!=1 || f%3==0 || !prime[1+6*f*k]) continue;
                check(r==s+8*f && f%2 && std::gcd(s,r)==1);
                const I h=16*(r-1)*(s-1);
                const I delta=s*(9000+50000)+8*f*9000-2*(h/16);
                if (delta<K-1) continue;
                for (I a=0;a<number;++a) {
                    auto [i,j]=boxes[a];
                    I start=(s*(A+16*(i+j))+8*f*(B+16*i)+h)/16;
                    blocks.mark(start,start+delta);
                }
            }
        }
        checked+=blocks.end-blocks.left;
        missed+=blocks.gaps(tag);
    }
    std::cout<<"secondary length "<<n<<" complete blocks "<<checked-missed
             <<" missing "<<missed<<std::endl;
    check(missed==0);
}

int main() {
    int n;
    check(bool(std::cin>>n));
    auto prime=sieve();
    if (n==0) small(prime);
    else high(n,prime);
}
