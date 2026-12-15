// An alternate construction for each rectangle in FIELD.md. No input tables.
// Use one affine hyperplane, common to all columns, to certify the tail test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using V=std::array<int,7>;
using R=std::array<int,9>;
using F=std::array<int,3>;
using Pair=std::pair<int,int>;
using std::vector;
static void check(bool b) {
    if (!b) throw std::logic_error("alternate rectangle invariant");
}
constexpr int pow3[8]={1,3,9,27,81,243,729,2187};

static V decode(int a) {
    V v{};
    for (int& x:v) {x=a%3; a/=3;}
    return v;
}

static F multiply(const F& a,const F& b) {
    int w[5]{};
    for (int j=0;j<3;++j) for (int k=0;k<3;++k) w[j+k]+=a[j]*b[k];
    for (int j=4;j>2;--j) {
        w[j-2]+=w[j];
        w[j-3]+=w[j];
    }
    return {w[0]%3,w[1]%3,w[2]%3};
}

static int scalar(const V& x,const V& y) {
    int c=0;
    for (int i=0;i<7;++i) c+=x[i]*y[i];
    return c%3;
}

struct Plane {
    vector<R> lifts[81];
};
static vector<Plane> planes() {
    vector<V> rays;
    for (int u=0;u<3;++u) for (int v=0;v<3;++v) for (int w=0;w<3;++w) {
        if ((u?u:v?v:w)!=1) continue;
        F y{u,v,w},a=multiply(y,y),b=multiply(a,a);
        b=multiply(b,b);
        rays.push_back({a[0],a[1],a[2],b[0],b[1],b[2],1});
    }
    check(rays.size()==13);
    vector<Plane> out;
    for (int i=729;i<1458;++i) {
        V u=decode(i);
        if (scalar(u,decode(1036)) || scalar(u,decode(1066)) || scalar(u,decode(1083))) continue;
        Plane p;
        for (int code=0;code<2187;++code) {
            V x=decode(code);
            if (scalar(u,x)!=1) continue;
            int k=0;
            for (int j=0;j<4;++j) k+=pow3[j]*scalar(x,rays[j]);
            R free{};
            for (int j=0;j<9;++j) free[j]=scalar(x,rays[4+j]);
            p.lifts[k].push_back(free);
        }
        bool uniform=true;
        for (const auto& a:p.lifts) if (a.size()!=9) uniform=false;
        if (uniform) out.push_back(std::move(p));
    }
    check(!out.empty());
    return out;
}

// Enumerate nonzero signs literally for both possibilities of the offset.
static int visits(int n,int word,bool zero) {
    V row=decode(word);
    int score=zero?pow3[n]*pow3[n]:0;
    for (int h=0;h<n;++h) {
        for (int mask=0;mask<(1<<(n-h));++mask) {
            int v=zero?0:1;
            for (int i=h;i<n;++i) {
                int sign=(mask>>(i-h))&1?1:-1;
                v+=sign*(row[i]-int(i!=h));
            }
            if (v%3==0) score+=pow3[h]*pow3[h];
        }
    }
    return score;
}

struct Rectangle {int n,z,first,last,left,right;};
constexpr Rectangle bounds[5]={
    {4,1,7540,9690,21500,58300},{4,2,13340,17000,21500,58300},
    {4,3,19810,24290,21500,58300},{5,3,198000,207000,175000,515000},
    {5,3,198000,207000,320000,370000}
};
struct Task {
    Rectangle spec;
    bool fixed;
    const vector<Plane>& plane;
    std::mt19937 gen;
    vector<vector<Pair>> a,b;
    vector<int> first;
    int score[2][243]{};
    vector<unsigned char> seen;
    explicit Task(int index,const vector<Plane>& p):spec(bounds[index]),fixed(index==4),
        plane(p),gen(10271U),a(200000),b(200000),seen(900000) {
        const int stop=pow3[spec.n];
        for (int k=0;k<stop;++k) for (int z=0;z<2;++z) score[z][k]=visits(spec.n,k,z);
        for (int i=0;i<stop;++i) for (int j=0;j<stop;++j) {
            int x=score[1][i]+score[spec.z>=2][j];
            int y=score[spec.z==3][i]+score[0][j];
            a.at(x).emplace_back(i,j);
            b.at(y).emplace_back(i,j);
        }
        for (int i=0;i<200000;++i) if (!a[i].empty()) first.push_back(i);
    }

    void evaluate(const Plane& p,const std::array<int,5>& row) {
        // Enumerate the left two coefficient positions and the right two
        // or three independently, then add their ternary word indices.
        std::array<R,81> l{};
        std::array<R,729> r{};
        for (int q=0;q<81;++q) for (int j=0;j<9;++j)
            l[q][j]=p.lifts[row[0]][q%9][j]+3*p.lifts[row[1]][q/9][j];
        const int right=spec.n==4?81:729;
        for (int q=0;q<right;++q) for (int j=0;j<9;++j) {
            r[q][j]=9*p.lifts[row[2]][q%9][j]+27*p.lifts[row[3]][q/9%9][j];
            if (spec.n==5) r[q][j]+=81*p.lifts[row[4]][q/81][j];
        }
        if (fixed) {
            for (const auto& u:l) for (int d=0;d<right;++d) {
                int total=0;
                for (int j=0;j<9;++j) total+=score[j<5][u[j]+r[d][j]];
                seen[total]=1;
            }
        } else {
            // Split the 512 subsets into masks of four and five bits.
            for (const auto& u:l) for (int d=0;d<right;++d) {
                int x[16]{},y[32]{};
                for (int j=0;j<9;++j) {
                    int h=u[j]+r[d][j],*v=j<4?x:y;
                    int count=1<<(j<4?j:j-4);
                    for (int i=0;i<count;++i) {
                        v[count+i]=v[i]+score[1][h];
                        v[i]+=score[0][h];
                    }
                }
                for (int i=0;i<16;++i) {
                    int stop=32-int(spec.z==3 && i==15);
                    for (int j=0;j<stop;++j) seen[x[i]+y[j]]=1;
                }
            }
        }
    }

    int test(int I) {
        std::fill(seen.begin()+spec.left,seen.begin()+spec.right+1,0);
        vector<int> choices;
        for (int t:first) if (t<=I && I-t<200000 && !b[I-t].empty()) choices.push_back(t);
        check(!choices.empty());
        auto ok=[&](){return std::find(seen.begin()+spec.left,seen.begin()+spec.right+1,0)
                              ==seen.begin()+spec.right+1;};
        int count=0;
        for (int turn=0;turn<128;++turn) {
            int s=choices[gen()%choices.size()];
            auto [i,j]=a[s][gen()%a[s].size()];
            auto [k,h]=b[I-s][gen()%b[I-s].size()];
            std::array<int,5> g{};
            for (int t=0;t<spec.n;++t) {
                g[t]=i%3+3*(j%3)+9*(k%3)+27*(h%3);
                i/=3;j/=3;k/=3;h/=3;
            }
            const auto num=fixed?plane.size():std::size_t(1);
            const auto start=gen()%plane.size();
            for (std::size_t q=0;q<num;++q) {
                evaluate(plane[(start+q)%plane.size()],g);
                ++count;
                if (ok()) return count;
            }
        }
        int j=int(std::find(seen.begin()+spec.left,seen.begin()+spec.right+1,0)-seen.begin());
        std::cerr<<"uncovered "<<I<<" "<<j<<std::endl;
        throw std::logic_error("not enough planes");
    }

    void run(int step) {
        int count=0,total=0,maximal=0;
        for (int i=spec.first;i<=spec.last;i+=step) {
            int tries=test(i);
            total+=tries;maximal=std::max(maximal,tries);
            if (++count%1000==0) std::cerr<<"replayed "<<count<<" rows" <<std::endl;
        }
        std::cout<<"PASS secondary "<<(step==1?"full":"partial")
                 <<" rectangle rows "<<count<<" plane trials "<<total
                 <<" most "<<maximal<<std::endl;
    }
};

int main(int argc,char** argv) {
    const auto p=planes();
    std::cout<<"usable planes "<<p.size()<<std::endl;
    int low=0,high=4,step=1;
    if (argc>1) low=high=std::stoi(argv[1]);
    if (argc>2) step=std::stoi(argv[2]);
    check(low>=0 && low<=high && high<=4 && step>0 && step<10000);
    for (int index=low;index<=high;++index) Task(index,p).run(step);
}
