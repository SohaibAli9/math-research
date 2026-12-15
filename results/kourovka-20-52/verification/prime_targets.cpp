// Separate exact check of the prime targets in 20.51. GCC or Clang on x86-64.
// Usage: prime_targets MAX_T [SHARD_INDEX SHARD_COUNT]
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = std::uint64_t;
using I = std::int64_t;
using P = std::uint32_t;
using std::vector;

constexpr U LIMIT = 100000000000ULL;
constexpr U DIRECT = 1ULL << 20;
constexpr P CAP = 8192;
constexpr P W = 210;
constexpr P BLOCK = 1u << 20;

static void check(bool ok) {
    if (!ok) throw std::logic_error("invariant failed");
}

static vector<P> primes(U n) {
    P bound = 1;
    while (U(bound)*bound <= n) ++bound;
    vector<bool> composite(U(bound)+1);
    vector<P> ans;
    for (P i=2;i<=bound;++i) {
        if (composite[i]) continue;
        ans.push_back(i);
        for (U j=U(i)*i;j<=bound;j+=i) composite[j]=true;
    }
    return ans;
}

static U modpow(U a, U b, U m) {
    U x=1;
    while (b) {
        if (b&1) x=U((__uint128_t(x)*a)%m);
        b>>=1;
        if (b) a=U((__uint128_t(a)*a)%m);
    }
    return x;
}

static bool trial(U q, const vector<P>& ps) {
    check(q>1);
    for (P r:ps) {
        if (U(r)*r>q) return true;
        if (q%r==0) return false;
    }
    return true; // list reaches at least sqrt(q)
}

// The Fermat screen may reject composites. The positive criterion forces the
// order of the unit group to be divisible by the entire integer q-1.
static bool prime_candidate(U t, P d, const vector<P>& ps) {
    check(t>d && d>=3 && d<CAP);
    const U q=1+d*(t-d);
    if (q<10000) return trial(q,ps);
    for (P r:ps) {
        if (r>97) break;
        if (q%r==0) return false;
    }
    if (modpow(2,q-1,q)!=1) return false;
    vector<U> factors={d};
    U left=t-d;
    for (P r:ps) {
        if (U(r)*r>left) break;
        if (left%r) continue;
        factors.push_back(r);
        do { left/=r; } while (left%r==0);
    }
    if (left>1) factors.push_back(left);
    for (U r:factors) {
        bool ok=false;
        for (U a=2;a<=32;++a) {
            if (modpow(a,(q-1)/r,q)==1) continue;
            if (a!=2 && modpow(a,q-1,q)!=1) return false;
            ok=true;
            break;
        }
        if (!ok) return trial(q,ps);
    }
    return true;
}

static P inverse(P a, P p) {
    I u=p, v=a%p, b=0, c=1;
    while (v) {
        I h=u/v;
        I w=u-h*v;
        u=v;v=w;
        w=b-h*c;b=c;c=w;
    }
    check(u==1);
    return P((b%p+p)%p);
}

struct Cursor {P prime, at;};
struct Tile {P period; vector<U> bits;};

// Intersect the live indices with exactly the composite values of q=b+s*i.
// All values are bigger than sqrt(max q), so no prime divisor can equal q.
static U remove_primes(U b, P s, U n, const vector<P>& ps, vector<U>& live) {
    check(n && n<=UINT32_MAX-BLOCK);
    const U high=b+s*(n-1);
    check(b>high/b && std::gcd(b,U(s))==1);
    vector<Cursor> strike;
    vector<Tile> tiles;
    for (P r:ps) {
        if (U(r)*r>high) break;
        if (s%r==0) continue;
        P at=P((r-b%r)*inverse(s,r)%r);
        check((b+U(s)*at)%r==0);
        if (r<80) {
            P length=r*(1+384/r);
            Tile tile{r, vector<U>(length+r)};
            for (P i=at;i<64*(length+r);i+=r)
                tile.bits[i>>6] |= U(1)<<(i&63);
            tiles.push_back(std::move(tile));
        } else {
            strike.push_back({r,at});
        }
    }
    vector<U> composite(BLOCK/64);
    U count=0;
    for (P lo=0;lo<n;lo+=BLOCK) {
        const P stop=P(std::min(U(lo)+BLOCK,n));
        const P words=(stop-lo+63)/64;
        std::fill(composite.begin(),composite.begin()+words,0);
        for (const auto& t:tiles) {
            P phase=(lo>>6)%t.period;
            P size=P(t.bits.size())-t.period;
            for (P i=0;i<words;i+=size) {
                P h=std::min(size,words-i);
                for (P k=0;k<h;++k) composite[i+k] |= t.bits[phase+k];
            }
        }
        for (auto& f:strike) {
            P i=f.at;
            check(i>=lo);
            for (;i<stop;i+=f.prime)
                composite[(i-lo)>>6] |= U(1)<<(i&63);
            f.at=i;
        }
        for (P i=0;i<words;++i) {
            U& word=live[(lo>>6)+i];
            word &= composite[i];
            count+=U(std::popcount(word));
        }
    }
    return count;
}

struct Counts {
    U requested=0, covered=0, sparse=0, max_t=0;
    P largest=0;
    void assign(P p, U t) {
        if (p>largest || (p==largest && t<max_t)) { largest=p; max_t=t; }
        ++covered;
    }
};

static void finish(U t, P after, const vector<P>& ps, Counts& stats) {
    for (P p:ps) {
        if (p<=after || p==2) continue;
        if (p>=CAP || p>=t) break;
        if (prime_candidate(t,p,ps)) {
            stats.assign(p,t);
            return;
        }
    }
    throw std::runtime_error("uncovered target "+std::to_string(t));
}

static Counts run(U limit, P residue, const vector<P>& ps) {
    Counts stats;
    U first=DIRECT+1+(residue+W-(DIRECT+1)%W)%W;
    if (first>limit) return stats;
    U n=(limit-first)/W+1;
    vector<U> live((n+63)/64,~U(0));
    if (n%64) live.back()=(U(1)<<(n%64))-1;
    // Invert the sieve once, to retain the prime targets themselves.
    U count=n-remove_primes(first,W,n,ps,live);
    for (auto& v:live) v=~v;
    if (n%64) live.back()&=(U(1)<<(n%64))-1;
    stats.requested=count;
    P last=1;
    U threshold=std::max<U>(100, n/2400);
    for (P d:ps) {
        if (d==2) continue;
        if (count<=threshold || d>=CAP) break;
        last=d;
        U b=1+d*(first-d);
        if (std::gcd(b,U(W))!=1) continue;
        U remain=remove_primes(b,W*d,n,ps,live);
        check(remain<=count);
        if (remain<count) stats.largest=d;
        stats.covered+=count-remain;
        count=remain;
    }
    stats.sparse=count;
    U total=0;
    for (U i=0;i<live.size();++i) {
        for (U v=live[i];v;v&=v-1) {
            U t=first+W*(i*64+U(std::countr_zero(v)));
            check(t<=limit);
            finish(t,last,ps,stats);
            ++total;
        }
    }
    check(total==count && stats.requested==stats.covered);
    return stats;
}

static void show(P r, const Counts& c) {
    std::cout<<"class "<<r<<" targets "<<c.requested<<" covered "<<c.covered
             <<" sparse "<<c.sparse<<" max "<<c.largest<<" example "<<c.max_t<<std::endl;
}

int main(int argc, char** argv) {
    if (argc!=2 && argc!=4) return 2;
    U limit=std::stoull(argv[1]);
    U shard=argc==4?std::stoull(argv[2]):0;
    U shards=argc==4?std::stoull(argv[3]):1;
    check(5<=limit && limit<=LIMIT && shard<shards && shards<=48);
    auto ps=primes(std::max<U>(U(CAP)*limit+1,DIRECT*DIRECT));
    U total=0;
    if (shard==0) {
        Counts small;
        for (P t:ps) {
            if (t>std::min(limit,DIRECT)) break;
            if (t<=3) continue;
            ++small.requested;
            finish(t,1,ps,small);
        }
        check(small.covered==small.requested);
        total+=small.covered;
        show(0,small);
    }
    U index=0;
    for (P r=1;r<W;r+=2) {
        if (std::gcd(r,W)!=1) continue;
        if (index++%shards!=shard) continue;
        auto c=run(limit,r,ps);
        show(r,c);
        total+=c.covered;
    }
    check(index==48);
    std::cout<<"PASS prime targets through "<<limit<<" shard "<<shard<<" of "<<shards
             <<" total "<<total<<std::endl;
}
