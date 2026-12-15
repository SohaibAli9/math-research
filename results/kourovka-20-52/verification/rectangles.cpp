// Finite four- and five-position rectangles for FIELD.md. Use field.py as driver.
// Standard C++20. No probabilistic inference. The seeded order chooses which
// valid assignments to enumerate first. A single uncovered entry fails the run.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using std::array;
using std::vector;
using Pair = std::pair<int,int>;
using B = array<int,4>;
using J = array<int,9>;
using U = std::uint32_t;
constexpr int MAX_N = 5, GROUPS = 81, RADIX = 27;

static void check(bool b) {
    if (!b) throw std::logic_error("failed rectangle invariant");
}

static int power(int base,int e) {
    int t=1;
    while (e-- > 0) t*=base;
    return t;
}

template<class T> static void read(T& x) {
    check(bool(std::cin >> x));
}

struct Vector {
    int id, projection;
    J ordinary;
};

struct Input {
    int index,n,zeros,first,last,left,right,d;
    int radix,constant;
    vector<Vector> all[GROUPS],guard[GROUPS];
    U equal[GROUPS][GROUPS]{};
    int sum[GROUPS][GROUPS]{},neg[GROUPS]{};
    int value[243]{};
    int cost[13][81]{};

    Input() {
        read(index); read(n); read(zeros); read(first); read(last);
        read(left); read(right); read(d);
        check(0<=index && index<=4 && (n==4 || n==5));
        check(index!=4 || (n==5 && zeros==3));
        check(1<=zeros && zeros<=3 && first<=last && left<=right && 0<d && d<81);
        int h=0;
        radix=power(3,n);
        for (int j=0;j<n;++j) h+=power(9,j)*power(2,n-j);
        constant=power(9,n)+h;
        check(last<=4*constant && right<=9*constant);
        for (int k=0;k<2187;++k) {
            Vector v{};
            read(v.id); read(v.projection);
            check(k==v.id && 0<=v.projection && v.projection<81);
            int b=0;
            for (int j=0;j<4;++j) {
                int t; read(t); check(0<=t && t<3);
                b+=power(3,j)*t;
            }
            for (int& x:v.ordinary) {read(x); check(0<=x && x<3);}
            check(all[b].size()<27);
            equal[b][v.projection] |= 1U << all[b].size();
            all[b].push_back(v);
            if (k/729==1) guard[b].push_back(v);
        }
        for (int i=0;i<81;++i) {
            check(all[i].size()==27 && guard[i].size()==9);
            for (int& z:sum[i]) {read(z); check(0<=z && z<81);}
        }
        for (int& z:neg) {read(z); check(0<=z && z<81);}
        for (int j=0;j<radix;++j) {
            read(value[j]); check(0<=value[j] && 2*value[j]<=constant);
        }
    }

    int ray(int word,bool zero) const {
        return zero ? constant-2*value[word] : value[word];
    }
};

struct Witness {};
struct Search {
    Input& p;
    bool fixed;
    std::mt19937 rng;
    vector<Pair> options;
    vector<vector<Pair>> lefts,rights;
    vector<int> left_keys;
    vector<unsigned char> hit;
    int target=-1, top[4]{0,1,1,2};
    array<int,5> codes{},groups{};
    B zero{};
    J partial[MAX_N+1]{};
    int banned[MAX_N+1][32]{};

    explicit Search(Input& a) : p(a), fixed(a.index==4),
        lefts(2*a.constant+1),rights(2*a.constant+1),hit(9*a.constant+1) {
        const int range=fixed?81:p.radix;
        for (int i=0;i<range;++i) for (int j=0;j<range;++j) {
            lefts[term(i,0)+term(j,1)].emplace_back(i,j);
            rights[term(i,2)+term(j,3)].emplace_back(i,j);
        }
        for (int i=0;i<=2*p.constant;++i) if (!lefts[i].empty()) left_keys.push_back(i);
    }

    int term(int low,int k) const {
        return p.ray(low+(fixed?81*top[k]:0),k<p.zeros);
    }

    Pair pick(const vector<Pair>& a) {
        check(!a.empty());
        return a[rng()%a.size()];
    }

    [[noreturn]] void show(int mask) const {
        std::cout<<"WITNESS";
        for (int k=0;k<p.n;++k) std::cout<<' '<<codes[k];
        std::cout<<' ';
        for (int x:zero) std::cout<<x;
        for (int j=0;j<9;++j) std::cout<<((mask>>j)&1);
        std::cout<<'\n';
        throw Witness{};
    }

    // Here the last coordinate of every vector is 1. In particular no
    // nonempty tail has zero residual vector at the zero field parameter.
    template<bool Find> void ordinary(int pos,int scale) {
        if (pos<p.n && pos<MAX_N) {
            for (const Vector& v:p.guard[groups[pos]]) {
                if constexpr (Find) codes[pos]=v.id;
                for (int j=0;j<9;++j)
                    partial[pos+1][j]=partial[pos][j]+scale*v.ordinary[j];
                ordinary<Find>(pos+1,scale*3);
            }
            return;
        }
        int change[9],sums[512];
        int total=0;
        for (int j=0;j<9;++j) {
            const int a=p.value[partial[pos][j]];
            total+=a;
            change[j]=p.constant-3*a;
        }
        sums[0]=total;
        hit[total]=1;
        if constexpr (Find) if (total==target) show(0);
        for (int j=0;j<9;++j) {
            const int b=1<<j;
            for (int h=0;h<b;++h) sums[h+b]=sums[h]+change[j];
            // If three of the first four offsets vanish, forbid nine more
            // zeros. A support of size one cannot satisfy the relation.
            const int stop=2*b-int(j==8 && p.zeros==3);
            for (int h=b;h<stop;++h) {
                hit[sums[h]]=1;
                if constexpr (Find) if (sums[h]==target) show(h);
            }
        }
    }

    // Fixed offsets 1110 111110000. At every suffix, test all signs in
    // the four-dimensional quotient. Banned vectors occur in opposite pairs.
    template<bool Find> void lower(int pos,int scale) {
        int count=1<<(4-pos);
        U allowed=(1U<<RADIX)-1;
        for (int j=0;j<count;++j) allowed &= ~p.equal[groups[pos]][banned[pos+1][j]];
        while (allowed) {
            const auto idx=std::countr_zero(allowed);
            allowed&=allowed-1;
            const auto& v=p.all[groups[pos]][idx];
            if constexpr (Find) codes[pos]=v.id;
            if (pos==0) {
                int t=0;
                for (int j=0;j<9;++j) t+=p.cost[j+4][partial[1][j]+v.ordinary[j]];
                hit[t]=1;
                if constexpr (Find) if (t==target) show(31);
            } else {
                const int z=p.sum[v.projection][p.neg[p.d]];
                for (int j=0;j<count;++j) {
                    const int w=p.sum[banned[pos+1][j]][z];
                    banned[pos][j]=w;
                    banned[pos][j+count]=p.neg[w];
                }
                for (int j=0;j<9;++j)
                    partial[pos][j]=partial[pos+1][j]+scale*v.ordinary[j];
                lower<Find>(pos-1,scale/3);
            }
        }
    }

    template<bool Find> void try_rows() {
        const auto [x,y]=pick(options);
        const auto [i,j]=pick(lefts[x]);
        const auto [k,l]=pick(rights[y]);
        B row{i,j,k,l};
        for (int t=0;t<4;++t) zero[t]=int(t<p.zeros);
        if (!fixed) for (int t=3;t>0;--t) {
            const auto u=rng()%U(t+1);
            std::swap(row[t],row[u]);
            std::swap(zero[t],zero[u]);
        }
        for (int t=0;t<p.n;++t) {
            int g=0;
            for (int b=3;b>=0;--b) {
                g=3*g+(fixed && t==4?top[b]:row[b]%3);
                row[b]/=3;
            }
            groups[t]=g;
        }
        if (!fixed) {
            ordinary<Find>(0,1);
            return;
        }
        for (const auto& v:p.all[groups[4]]) {
            if (v.projection==0) continue;
            if constexpr (Find) codes[4]=v.id;
            int w=p.sum[v.projection][p.neg[p.d]];
            banned[4][0]=w;
            banned[4][1]=p.neg[w];
            for (int b=0;b<9;++b) for (int z=0;z<81;++z)
                p.cost[b+4][z]=p.ray(z+81*v.ordinary[b],b<5);
            lower<Find>(3,27);
        }
    }

    int run(int i) {
        rng.seed(U(i)+643U);
        std::fill(hit.begin(),hit.end(),0);
        options.clear();
        for (int x:left_keys) if (0<=i-x && i-x<=2*p.constant && !rights[i-x].empty())
            options.emplace_back(x,i-x);
        for (int t=1;t<=128;++t) {
            if (target>=0) try_rows<true>();
            else try_rows<false>();
            const auto first=hit.begin()+p.left,last=hit.begin()+p.right+1;
            if (std::find(first,last,0)==last) return t;
        }
        int j=int(std::find(hit.begin()+p.left,hit.begin()+p.right+1,0)-hit.begin());
        std::cerr<<"Uncovered pair "<<i<<' '<<j<<" in rectangle "<<p.index<<std::endl;
        throw std::logic_error("insufficient coverage");
    }
};

int main(int argc,char** argv) {
    Input p;
    Search search(p);
    if (argc==4 && std::string(argv[1])=="--find") {
        int i=std::stoi(argv[2]);
        search.target=std::stoi(argv[3]);
        check(p.first<=i && i<=p.last && p.left<=search.target && search.target<=p.right);
        try { search.run(i); } catch (Witness&) { return 0; }
        throw std::logic_error("requested pair missing");
    }
    check(argc==1 || argc==3 || argc==4);
    int l=argc==1?p.first:std::stoi(argv[1]);
    int h=argc==1?p.last:std::stoi(argv[2]);
    int step=argc==4?std::stoi(argv[3]):1;
    check(p.first<=l && l<=h && h<=p.last && step>=1 && step<=p.last);
    int attempts=0,maximal=0,count=0;
    for (int i=l;i<=h;i+=step) {
        const int t=search.run(i);
        attempts+=t;
        maximal=std::max(maximal,t);
        ++count;
        if (count%1000==0) std::cerr<<"rectangle "<<p.index<<" checked "<<count<<" rows\n";
    }
    std::cout<<"PASS "<<(l==p.first && h==p.last && step==1?"full":"partial")
             <<" rectangle "<<p.index<<" rows "<<count
             <<" pairs "<<std::int64_t(count)*(p.right-p.left+1)
             <<" trials "<<attempts<<" most "<<maximal<<std::endl;
}
