// Separate verification of SWEEP.md. Sieve q by arithmetic progressions
// in the center. Form class endpoints for every retained f, sort, then merge.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <utility>
#include <vector>

using I=std::int64_t;
using Wide=__int128_t;
using Segment=std::pair<I,I>;

static void check(bool b) {
    if (!b) throw std::logic_error("failed alternate sweep check");
}

static I inverse(I a,I modulus) {
    I u=modulus,v=a%modulus,x=0,y=1;
    while (v>0) {
        I h=u/v;
        I t=u-h*v;
        u=v;v=t;
        t=x-h*y;
        x=y;y=t;
    }
    check(u==1);
    return (x%modulus+modulus)%modulus;
}

int main() {
    I L,n,T,z,low,high,F;
    check(bool(std::cin>>L>>n>>T>>z>>low>>high>>F));
    check((L==6 || L==7) && n>0 && n<=500 && low>=15000 && low<high && high<=500000);
    check(T>0 && T<30000000000000LL && z>0 && z<200000000000000LL && 1<=F && F<=4300);
    std::vector<Segment> forms(n);
    for (auto& [a,b]:forms) {
        check(bool(std::cin>>a>>b) && 0<b && b<=a && a<30000000000000LL);
    }
    const I start=low+(7-low%6)%6,finish=high-(high-1)%6;
    const I begin=start-48,last=finish+48,m=(last-begin)/6+1;
    const I r0=begin+8;
    const I M2=(L==6?531441:4782969)-1,M1=11*M2/8;
    std::vector<I> primes;
    for (I p=2;p*p<=1+F*(last+8);++p) {
        bool ok=true;
        for (I t:primes) {
            if (t*t>p) break;
            if (p%t==0) {ok=false;break;}
        }
        if (ok) primes.push_back(p);
    }
    std::vector<std::vector<int>> valid(m);
    for (I f=1;f<=F;f+=2) {
        if (f%3==0) continue;
        const I a=1+f*(r0-9*f),step=6*f;
        std::vector<unsigned char> composite(m);
        for (I p:primes) {
            if (step%p==0) continue;
            I residue=(((-a)%p+p)%p)*inverse(step,p)%p;
            check((a+residue*step)%p==0);
            for (I j=residue;j<m;j+=p) if (a+step*j!=p) composite[j]=1;
        }
        for (I j=0;j<m;++j) if (!composite[j] && r0+6*j>9*f &&
                                  std::gcd(f,r0+6*j)==1)
            valid[j].push_back(int(f));
    }
    I count=0,retained=0;
    std::vector<Segment> intervals;
    for (I e=start;e<=finish;e+=6) {
        intervals.clear();
        const Wide center=Wide(e)*T+z;
        const int radius=(L==6 && e<30000)?1:0;
        for (int u=-radius;u<=radius;++u) {
            const I value=e+48*u,r=value+8;
            check(r<=M2);
            for (I f:valid[(value-begin)/6]) {
                const I s=r-8*f;
                const I left=r*s,right=r*M1+s*M2-r*s;
                for (auto [A,B]:forms) {
                    const Wide base=Wide(s)*A+8*f*B;
                    const Wide x=center-base;
                    check(x%16==0 && -Wide(INT64_MAX)<x/16 && x/16<Wide(INT64_MAX));
                    const I b=I(x/16);
                    if (b>=left && b-right<3*T) intervals.emplace_back(b-right,b-left);
                }
            }
        }
        std::sort(intervals.begin(),intervals.end());
        I cursor=0;
        for (auto [a,b]:intervals) {
            if (a>cursor) break;
            cursor=std::max(cursor,b+1);
        }
        if (cursor<3*T) std::cerr<<"uncovered center "<<e<<' '<<cursor<<'\n';
        check(cursor>=3*T);
        ++count;
        retained+=I(intervals.size());
    }
    std::cout<<"PASS direct interval unions, length "<<L<<" centers "<<count
             <<" retained "<<retained<<std::endl;
}
