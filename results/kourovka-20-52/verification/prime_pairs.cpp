// Exact finite search for Buckley and MacHale's stronger prime-pair problem.
// Every odd t >= 5 prime to 3 through the inclusive input bound is tested.
// Build with g++ -O3 -std=c++20 prime_pairs.cpp -o prime_pairs
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>

#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using u64 = std::uint64_t;
using u32 = std::uint32_t;
using std::vector;

constexpr u32 cap = 8192;
constexpr u64 block_bits = 1u << 20;
constexpr u64 sparse_limit = 2000;
constexpr u64 limit = 10000000001ULL;

static vector<u32> primes_to_root(u64 n) {
    u32 root = 1;
    while (u64(root+1)*(root+1) <= n) ++root;
    vector<bool> prime(root+1, true);
    vector<u32> primes;
    for (u32 p=3; p<=root; p+=2) {
        if (!prime[p]) continue;
        primes.push_back(p);
        for (u64 x=u64(p)*p; x<=root; x+=2*p) prime[x]=false;
    }
    return primes; // odd primes only
}

static bool trial(u64 q, const vector<u32>& primes) {
    if (q < 3 || !(q&1)) throw std::logic_error("unexpected q");
    for (u32 r : primes) {
        if (u64(r)*r > q) break;
        if (q%r == 0) return false;
    }
    return true;
}

struct Strike { u32 r; u64 next; };

// Array index i represents t=2i+1. Put b=(p-1)/2. Then q=1+2p(i-b).
// q divisible by r != p iff q=r*c where c is inverse to r modulo 2p.
// Start where c>=r to leave the prime q=r unmarked.
static vector<Strike> progressions(u32 p, u64 n, const vector<u32>& primes) {
    vector<u32> inverse(2*p);
    for (u32 a=1; a<2*p; a+=2)
        if (a!=p)
            for (u32 b=1; b<2*p; b+=2)
                if (a*b % (2*p) == 1) { inverse[a]=b; break; }
    vector<Strike> out;
    for (u32 r : primes) {
        if (u64(r)*r > 1+u64(p)*(n-p)) break;
        if (r==p) continue;
        u64 c = inverse[r%(2*p)];
        if (!c) throw std::logic_error("missing inverse");
        if (c<r) c += ((r-c+2*p-1)/(2*p))*(2*p);
        u64 q = c*r;
        if (q < u64(r)*r || (q-1)%(2*p)) throw std::logic_error("bad start");
        out.push_back({r, (p-1)/2+(q-1)/(2*p)});
    }
    return out;
}

static u64 serve(u32 p, u64 n, const vector<u32>& primes, vector<u64>& pending) {
    vector<Strike> strikes=progressions(p,n,primes);
    vector<u64> marks(block_bits/64);
    // After the first block, small primes have purely periodic masks.
    // The period in 64-bit words is r. Repeat to fill a cache-sized tile.
    constexpr u32 cutoff=61;
    struct Tile { u32 r; vector<u64> bits; };
    vector<Tile> tiles;
    for (auto s : strikes) {
        if (s.r>cutoff) break;
        if (s.next>=block_bits) throw std::logic_error("late small-prime cursor");
        const auto period=s.r * (1+256/s.r);
        Tile tile{s.r, vector<u64>(period+s.r,0)};
        for (u64 b=s.next%s.r;b<64*tile.bits.size();b+=s.r)
            tile.bits[b/64] |= u64(1) << (b%64);
        tiles.push_back(std::move(tile));
    }
    u64 left=0;
    for (u64 lo=0; lo< pending.size()*64; lo+=block_bits) {
        const u64 width=std::min(block_bits, pending.size()*64-lo);
        const u64 end=lo+width;
        std::fill(marks.begin(),marks.end(),0);
        if (lo) {
            for (const auto& tile : tiles) {
                const auto phase=(lo/64)%tile.r;
                const auto count=tile.bits.size()-tile.r;
                for (u64 j=0; j<width/64; j+=count) {
                    const auto len=std::min(count, width/64-j);
                    for (u64 i=0; i<len; ++i) marks[j+i] |= tile.bits[phase+i];
                }
            }
        }
        for (Strike &s : strikes) {
            if (lo && s.r<=cutoff) continue;
            if (u64(s.r)*s.r > 1+u64(p)*(2*end-1-p)) break;
            u64 i=s.next;
            if (i<lo) throw std::logic_error("cursor fell behind");
            for (;i<end;i+=s.r) marks[(i-lo)/64] |= u64(1) << ((i-lo)%64);
            s.next=i;
        }
        // Indices below or at (p-1)/2 do not define nontrivial actions.
        if (lo==0) for (u64 i=0;i<=(p-1)/2;++i) marks[i/64] |= u64(1)<<(i%64);
        for (u64 w=0;w<width/64;++w) {
            auto &x=pending[lo/64+w];
            x &= marks[w];
            left += std::popcount(x);
        }
    }
    return left;
}

int main(int argc, char **argv) {
    if (argc!=2) {std::cerr<<"usage: prime_pairs MAX_T\n"; return 2;}
    const u64 requested=std::stoull(argv[1]);
    if (requested<5 || requested>limit) throw std::invalid_argument("out of range");
    const u64 n=requested-(requested%2==0);
    const auto primes=primes_to_root(std::max(u64(cap)*n,u64(cap)*cap));
    const u64 slots=(n+1)/2;
    vector<u64> pending((slots+63)/64,~u64(0));
    if (slots%64) pending.back()=(u64(1)<<(slots%64))-1;
    pending.front() &= ~u64(3); // exclude t=1,3
    // t divisible by 3 forces p=3 and can fail. The group problem
    // recovers these t by taking direct products, starting also with t=9.
    for (u64 i=4; i<slots; i+=3) pending[i/64] &= ~(u64(1)<<(i%64));
    const u64 targets=slots-2-((n/3+1)/2-1);
    u64 left=0;
    for (u64 word : pending) left+=std::popcount(word);
    if (left!=targets) throw std::logic_error("population mismatch");
    u32 last=0;
    for (u32 p : primes) {
        if (p>=cap || p>=n || left<=(n>1000000001ULL ? 20000 : sparse_limit)) break;
        const u64 before=left;
        left=serve(p,n,primes,pending);
        last=p;
        std::cout<<"p "<<p<<" new "<<before-left<<" pending "<<left<<std::endl;
    }
    u64 seen=0, failed=0, max_t=0;
    u32 largest=last;
    for (u64 i=0;i<pending.size();++i) {
        for (u64 mask=pending[i];mask;mask&=mask-1) {
            ++seen;
            u64 t=2*(64*i+std::countr_zero(mask))+1;
            if (t<5 || t>n || t%3==0) throw std::logic_error("invalid target");
            bool found=false;
            for (u32 p : primes) {
                if (p>=cap || p>=t) break;
                if (p<=last) continue;
                u64 q=1+u64(p)*(t-p);
                if (trial(q,primes)) {
                    if (p>largest) {largest=p; max_t=t;}
                    found=true;
                    break;
                }
            }
            if (!found) {++failed; std::cout<<"UNRESOLVED "<<t<<'\n';}
        }
    }
    if (seen!=left) throw std::logic_error("population mismatch");
    std::cout<<"tail "<<seen<<" largest_p "<<largest<<" first_t_at_largest "<<max_t<<'\n';
    std::cout<<(failed?"FAIL":"PASS")<<" odd t prime to 3 from 5 through "<<n
             <<" targets "<<targets<<" unresolved "<<failed<<'\n';
    return failed?1:0;
}
