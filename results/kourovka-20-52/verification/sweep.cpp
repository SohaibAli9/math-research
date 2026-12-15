// Shorter intervals using the alternating pencil. Input is produced by sweep.py.
// All large target endpoints stay in Python. Here the largest quantities are
// displacements relative to the centers, all within signed 64-bit range.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
struct Row {
    I a,b,c;
    I left=0,right=0,dl=0,dr=0;
};
static void check(bool b) {
    if (!b) throw std::logic_error("failed interval invariant");
}

int main() {
    I L,count,A,B,N,anchor,low,high,F;
    check(bool(std::cin>>L>>count>>A>>B>>N>>anchor>>low>>high>>F));
    check((L==6 || L==7) && count>0 && count<=500 && 0<B && B<A && A<30000000000000LL);
    check(A-B<200000000000LL && (A-B)%2==0);
    check(N==(L==6?531441:4782969) && 0<=anchor && anchor<5000);
    check(10000<=low && low<high && high<=500000 && F>0 && F<=4300);
    const I S=anchor*N,T=A-16*S,M=11*(N-1)/8;
    check(T>0 && high+8<N-1);
    std::vector<Row> rows(count);
    for (auto& d:rows) {
        check(bool(std::cin>>d.a>>d.b));
        check(0<=d.a && d.a<30000000000LL && 0<=d.b && d.b<30000000000LL);
        d.c=(A-B)/2-8*(d.a-d.b);
    }
    const I bound=high*F+1;
    std::vector<bool> prime(bound/2+1,true);
    prime[0]=false;
    for (I p=3;p*p<=bound;p+=2) if (prime[p/2])
        for (I j=p*p/2;j<=bound/2;j+=p) prime[j]=false;
    struct Family {
        std::vector<Row> data;
        std::vector<I> prev;
    };
    std::vector<Family> choices(3,Family{rows,std::vector<I>(F+1)});
    I cells=0,steps=0,most=0;
    for (I center=low+(7-low%6)%6;center<=high;center+=6) {
        const int radius=(L==6 && center<30000)?1:0;
        for (int delta=-radius;delta<=radius;++delta) {
            I e=center+48*delta, r=e+8;
            check(e>0 && e<=high && r<N-1);
            auto& family=choices[delta+1];
            auto& prev=family.prev;
            for (I f=1;f<=F;++f) {
                prev[f]=prev[f-1];
                if (f%2==0 || 9*f>=r || std::gcd(r,f)!=1) continue;
                I q=1+f*(r-9*f);
                check(q>1 && q%2==1 && q<=bound && (q-1)%(3*f)==0);
                if (prime[q/2]) prev[f]=f;
            }
            for (auto& d:family.data) {
                I x=(d.a-S)*e+8*(d.b-S)-3*T*delta;
                d.left=x-r*M-e*(N-1)+e*r;
                d.right=x-e*r;
                d.dl=d.c+8*(N-1-r);
                d.dr=d.c+8*r;
                check(d.dl>0 && d.dr>0);
            }
        }
        I cursor=0,k=0;
        while (cursor<3*T) {
            I reach=cursor-1;
            for (int delta=-radius;delta<=radius;++delta) {
                const auto& family=choices[delta+1];
                for (const auto& d:family.data) {
                    if (d.left>cursor) continue;
                    I f=family.prev[std::min(F,1+(cursor-d.left)/d.dl)];
                    if (!f) continue;
                    check(d.left+(f-1)*d.dl<=cursor);
                    reach=std::max(reach,d.right+(f-1)*d.dr);
                }
            }
            if (reach<cursor) {
                std::cerr<<"Uncovered "<<center<<' '<<cursor<<'\n';
                return 1;
            }
            cursor=reach+1;
            ++k;
        }
        ++cells;
        steps+=k;
        most=std::max(most,k);
    }
    std::cout<<"PASS length "<<L<<" cells "<<cells<<" intervals "<<steps
             <<" most "<<most<<std::endl;
}
