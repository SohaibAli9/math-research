// Independent rank enumeration on explicit F_3 matrices, for the cutoff example.
// Build with g++ -std=c++20 -O3 recount.cpp -o recount
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>
using U = std::uint64_t;
struct Row {
    U pos = 0, neg = 0;
    Row flip() const { return {neg,pos}; }
    Row operator+(Row t) const {
        U a = ~(pos|neg), b = ~(t.pos|t.neg);
        return {(pos&b)|(a&t.pos)|(neg&t.neg), (neg&b)|(a&t.neg)|(pos&t.pos)};
    }
};
using Matrix = std::array<Row,64>;

int rank3(Matrix m, int n) {
    int rank=0;
    for (int j=0;j<n;++j) {
        U bit=U(1)<<j;
        int i=rank;
        while (i<n && !((m[i].pos|m[i].neg)&bit)) ++i;
        if (i==n) continue;
        std::swap(m[i],m[rank]);
        Row basis=(m[rank].pos&bit) ? m[rank] : m[rank].flip();
        ++rank;
        for (i=rank;i<n;++i) {
            if (m[i].pos&bit) m[i]=m[i]+basis.flip();
            else if (m[i].neg&bit) m[i]=m[i]+basis;
        }
    }
    return rank;
}

int main() {
    int n, b, vars;
    // With no separate diagonal, enumerate a raw linear matrix with the
    // distinguished variable first. Otherwise use the LARGE.md layout.
    if (!(std::cin>>n>>b>>vars) || n<1 || n>64 || b<0 || b>9 ||
        (b==0 ? (vars<1 || vars>16) : vars!=b+5))
        throw std::invalid_argument("invalid matrix dimensions");
    std::vector<int> sizes(b), radices(b), values(vars);
    int span=0;
    for (int i=0;i<b;++i) {
        if (!(std::cin>>radices[i]>>sizes[i]) || sizes[i]<1 || sizes[i]>512 ||
            (radices[i]!=2 && radices[i]!=3)) throw std::invalid_argument("diagonal");
        span+=(radices[i]==2 ? 1:3)*sizes[i];
    }
    std::vector<Matrix> coeff(vars);
    for (auto &m:coeff)
        for (int r=0;r<n;++r)
            for (int c=0;c<n;++c) {
                int v;
                if (!(std::cin>>v) || v<0 || v>2) throw std::invalid_argument("coefficient");
                if (v==1) m[r].pos|=U(1)<<c;
                if (v==2) m[r].neg|=U(1)<<c;
            }
    std::vector<std::vector<U>> bins(2,std::vector<U>(span+n+1));
    auto visit=[&](auto &self, int i, Matrix m)->void {
        if (i==vars) {
            int deficit=0;
            for (int j=0;j<b;++j) {
                if (values[j]==0) deficit+=sizes[j];
                if (radices[j]==3 && values[j]==values[vars-1]) deficit+=2*sizes[j];
            }
            ++bins[values[b]!=0][deficit+n-rank3(m,n)];
            return;
        }
        for (int v=0;v<3;++v) {
            values[i]=v;
            self(self,i+1,m);
            if (v!=2) for (int j=0;j<n;++j) m[j]=m[j]+coeff[i][j];
        }
    };
    visit(visit,0,Matrix{});
    for (const auto& bin:bins) {
        for (auto v:bin) std::cout<<v<<' ';
        std::cout<<'\n';
    }
}
