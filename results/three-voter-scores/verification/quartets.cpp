// Construct interval matrices with prescribed row lengths, column-height
// groups, and extra rows that may later be repeated across entire groups.
// A successful witness is checked by explicit reconstruction.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>

namespace {
using U = std::uint32_t;
using Wide = std::uint64_t;
struct Group {
    int code;
    int width;
    int h[4];
};
constexpr int maxgroups=31, maxcols=124, bins=1<<16;
// Failures are cached only for searches without an internal interchange.
// A node limit can refuse a search but cannot certify a template.
struct Failed { U mask; Wide counts; U gen; };
Failed failed[bins]{};
U generation=0;

struct Search {
    Group groups[maxgroups];
    int group_at[maxcols], col[maxcols], starts[maxcols][4];
    int initial[4], width, total, bound;
    int spent=0;
    bool reverse_order;
    int expose, helper, low, high;
    int ghost[maxcols]{}, owner[maxcols]{};
    bool special=false;
    // A sink interchange must be adjacent on one ballot. For two
    // consecutive columns this requires either no row ending on the
    // first or no row starting on the second.
    bool sink_pair() const {
        if (!low) return true;
        for(int i=0; i+1<width; ++i) {
            if (special) {
                if(!owner[i] || !owner[i+1]) continue;
            } else if (ghost[i]!=1 || ghost[i+1]!=1) continue;
            if (col[i]==low && col[i+1]==high) {
                bool empty=true;
                for(int r=0;r<4 && r<=i;++r) if(starts[i-r][r]) empty=false;
                if(empty)return true;
            }
            if (col[i]==high && col[i+1]==low) {
                bool empty=true;
                for(int r=0;r<4;++r) if(starts[i+1][r]) empty=false;
                if(empty)return true;
            }
        }
        return false;
    }
    // Exposed rows have to survive any helper substitution. When a
    // length-three row shares an endpoint with the helper, an intervening
    // double would prevent adjacent placement. A protected double also
    // counts for this test.
    bool marked() const {
        if (!sink_pair()) return false;
        if (expose && (starts[0][expose-1]==0 || (expose==2 && starts[0][0]))) return false;
        if (!helper) return true;
        for (int i=0;i<width;++i) {
            int p=starts[i][0]-int(!i && expose==1);
            if (p<=0) continue;
            if (helper==1 && p>=2) return true;
            if (helper==2 && (starts[i][1]-int(!i && expose==2)>0 ||
                    (i && starts[i-1][1]-int(i==1 && expose==2)>0))) return true;
            if (helper==3 && ((starts[i][2] && !starts[i][1] && ghost[i]!=2) ||
                    (i>=2 && starts[i-2][2] && !starts[i-1][1] && ghost[i-1]!=2))) return true;
        }
        return false;
    }

    bool assign(U mask, int pos, int a, int b, int c, int A, int B, int C, int D) {
        if (!mask) return !(a+b+c+A+B+C+D) && marked();
        if (++spent>bound) return false;
        int remaining=width-pos;
        int cap=a+b+c+A+B+C+D;
        if ((D && remaining<4) || (C && remaining<3) || (B && remaining<2)) return false;
        Wide packed = (((Wide(A)<<8 | B)<<8 | C)<<8 | D)<<24 | (a<<16 | b<<8 | c);
        auto &memo=failed[((packed*0x29f100a5836755cdULL+(mask*0x823f239ac31137d9ULL))>>48)&(bins-1)];
        if (!helper && !low && memo.gen==generation && memo.mask==mask && memo.counts==packed) return false;
        U options=mask;
        int prev=-1;
        while(options && spent<=bound) {
            U bit = reverse_order ? std::bit_floor(options) : (options & -options);
            options ^= bit;
            int id=std::countr_zero(bit);
            auto const& g=groups[id];
            if (g.code==prev) continue;
            prev=g.code;
            if (g.h[g.width-1]<a+b+c || (g.width==2 && c)) continue;
            if (g.h[g.width-1]>cap) return false;
            group_at[pos]=id;
            if (place(g, (1<<g.width)-1,mask^bit,pos,0,a,b,c,A,B,C,D)) return true;
        }
        memo={mask,packed,generation};
        return false;
    }

    bool place(const Group& g, U heights, U mask, int pos, int j,
               int a,int b,int c, int A,int B,int C,int D) {
        if (!heights) return assign(mask,pos,a,b,c,A,B,C,D);
        if (++spent>bound) return false;
        int prev=-1;
        U remaining_mask=heights;
        unsigned minlen=std::max(c?3:b?2:1, j ? g.width-j : 1);
        while(heights && spent<=bound) {
            U choice=heights & -heights;
            heights ^= choice;
            int idx=std::countr_zero(choice);
            int h=g.h[idx];
            if (h==prev) continue;
            prev=h;
            int need=h-a-b-c;
            if (need<0 || need>A+B+C+D) continue;
            // Each unplaced old row will finish no later than any new row.
            col[pos]=h;
            ghost[pos]=j ? 0 : g.width;
            owner[pos]=g.code>>24;
            int pm=(minlen>1 || (pos==0 && expose==2)) ? 0 : std::min(A,need);
            for (int p=std::max({0,need-B-C-D,int(!pos && expose==1)}); p<=pm && spent<=bound; ++p) {
                int qm=minlen>2 ? 0 : std::min(B,need-p);
                for (int q=std::max({0,need-p-C-D,int(!pos && expose==2)}); q<=qm && spent<=bound; ++q) {
                    int rm=std::min(C,need-p-q);
                    for (int r=std::max(0,need-p-q-D); r<=rm && spent<=bound; ++r) {
                        int s=need-p-q-r;
                        starts[pos][0]=p; starts[pos][1]=q;
                        starts[pos][2]=r; starts[pos][3]=s;
                        if (place(g,remaining_mask^choice,mask,pos+1,j+1,
                                  b+q,c+r,s,A-p,B-q,C-r,D-s)) return true;
                    }
                }
            }
        }
        return false;
    }

    // Verify every group, literal row and column sums and monotonicity.
    // Include a hypothetical copy of each protected group as a row.
    bool verify(int* out) const {
        int totals[4]={},matrix[maxcols]={},pos=0,ending=0;
        U seen=0;
        while (pos<width) {
            int id=group_at[pos];
            if (id<0 || id>=total || ((seen>>id)&1)) return false;
            seen|=1U<<id;
            const auto& g=groups[id];
            if (pos+g.width>width) return false;
            std::array<int,4> y{};
            for(int j=0;j<g.width;++j) y[j]=col[pos+j];
            std::sort(y.begin(),y.end());
            for(int j=0;j<g.width;++j) if(y[4-g.width+j]!=g.h[j]) return false;
            for(int j=0;j<g.width;++j) {
                int i=pos+j;
                for(int r=1;r<=4;++r) {
                    int n=starts[i][r-1];
                    if(n<0 || (n && i+r>width)) return false;
                    if(n || (j==0 && g.width==r && r>1)) {
                        if (i+r<ending) return false;
                        ending=i+r;
                    }
                    totals[r-1]+=n;
                    for(int t=i;t<i+r && n;++t) matrix[t]+=n;
                }
                if(out) {
                    out[6*i]=j==0?(owner[i]?-g.width:g.width):0;
                    out[6*i+1]=col[i];
                    for(int t=0;t<4;++t) out[6*i+2+t]=starts[i][t];
                }
            }
            pos+=g.width;
        }
        if(seen!=(1U<<total)-1) return false;
        for(int i=0;i<width;++i) if(matrix[i]!=col[i]) return false;
        return std::equal(totals,totals+4,initial) && marked();
    }
};
}

// The Python caller supplies one key per block. Five bits encode each
// height, starting at the low end. Bit 24 identifies a block containing
// a proposed pair of adjacent sinks. A negative block width in the
// returned layout records that choice. Ordinary single columns are free.
extern "C" int diagram4(const int* keys, int n, int A,int B,int C,
                        int limit, int mode, int* out) {
    if(n<=0 || n>maxgroups || std::min({A,B,C})<0) return -1;
    Search f;
    f.total=n; f.width=0; f.bound=limit; f.reverse_order=mode&1; f.expose=(mode>>1)&3; f.helper=(mode>>3)&3;
    f.low=(mode>>5)&31; f.high=(mode>>10)&31;
    if(f.expose>2) return -1;
    int area=0;
    for (int i=0;i<n;++i) {
        int code=keys[i];
        auto& g=f.groups[i];
        g.code=code; g.width=0;
        if(code>>24) f.special=true;
        code&=0xffffff;
        while(code && g.width<4) {
            int val=code & 31;
            if(!val) return -1;
            g.h[g.width++]=val;
            area+=val;
            code>>=5;
        }
        if(!g.width || code || !std::is_sorted(g.h,g.h+g.width)) return -1;
        f.width+=g.width;
    }
    int rest=area-A-2*B-3*C;
    if(rest<0 || rest%4 || std::max({A,B,C,rest/4})>250) return -1;
    f.initial[0]=A; f.initial[1]=B; f.initial[2]=C; f.initial[3]=rest/4;
    if (++generation==0) {
        for(auto& slot:failed) slot.gen=0;
        ++generation;
    }
    if(!f.assign((1U<<n)-1,0,0,0,0,A,B,C,rest/4)) return 0;
    if(!f.verify(out)) return -2;
    return f.spent;
}
