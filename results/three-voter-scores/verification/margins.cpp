// Two rank permutations with disjoint inversion sets and prescribed shifts.
#include <bit>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
using namespace std;
using bits = uint32_t;
using Count = uint64_t;
constexpr int MAX_N = 31;
constexpr bits bit(int i) { return bits(1)<<i; }
constexpr bits low(int i) { return bit(i)-1; }
constexpr int first(bits m) { return countr_zero(m); }
constexpr int last(bits m) { return bit_width(m)-1; }

struct Search {
    int n, step;
    int margin[MAX_N]{}, z[MAX_N]{}, a[MAX_N]{}, b[MAX_N]{};
    bits options[MAX_N+1][MAX_N]{};
    Count cases=0, nodes=0, most=0;

    bool visit(int h,bits rows,bits cols,bits free){
        nodes++;
        if(!free)return true;
        int best=n+1, pivot=-1;
        bits choices=0, united=0, columns=0;
        for(bits S=free;S;S&=S-1){
            int i=first(S), delta=z[i]+1-n;
            bits opt=options[h][i]&rows&(delta>=0?cols<<delta:cols>>-delta);
            int k=popcount(opt);
            if(!k)return false;
            united|=opt;
            columns|=delta>=0?opt>>delta:opt<<-delta;
            if(k<best){
                best=k;
                pivot=i;
                choices=opt;
            }
        }
        if(united!=rows || columns!=cols)return false;
        int i=pivot;
        free^=bit(i);
        if(h==0)choices&=low(z[i]/2+1);
        while(choices){
            int x=first(choices), y=z[i]-x;
            choices^=bit(x);
            for(bits S=free;S;S&=S-1){
                int j=first(S);
                bits legal=options[h][j];
                if(i<j && z[i]>=z[j]+2) {
                    int start=max(0,z[j]-y+1);
                    legal &= ~low(x)|low(start);
                }
                if(i>j && z[j]>=z[i]+2){
                    int end=min(n,z[j]-y);
                    legal &= ~low(end)|low(x+1);
                }
                options[h+1][j]=legal;
            }
            if(visit(h+1,rows^bit(x),cols^bit(n-1-y),free)){
                a[i]=x;b[i]=y;return true;
            }
        }
        return false;
    }

    void evaluate(){
        for(int i=0;i<n;++i){
            if(margin[i]>-margin[n-1-i])return;
            if(margin[i]<-margin[n-1-i])break;
        }
        for(int i=0;i<n;++i){
            options[0][i]=low(n);
            z[i]=2*i+margin[i];
            if(z[i]<0 || z[i]>2*n-2)throw logic_error("sum range");
        }
        auto before=nodes;
        if(!visit(0,low(n),low(n),low(n))){
            cout<<"MISS n="<<n<<" margins";
            for(int i=0;i<n;++i)cout<<" "<<margin[i];
            cout<<" visited="<<nodes-before<<endl;
            exit(1);
        }
        most=max(most,nodes-before);
        ++cases;
        bits ra=0,rb=0;
        for(int i=0;i<n;++i){
            ra|=bit(a[i]);rb|=bit(b[i]);
            if(a[i]+b[i]!=z[i])throw logic_error("shift");
            for(int j=0;j<i;++j)
                if(a[j]>a[i]&&b[j]>b[i])throw logic_error("common inversion");
        }
        if(ra!=low(n)||rb!=low(n))throw logic_error("rank missing");
        if(step==2){
            auto pos=[&](int v){return v/2+(n+1)/2*(v%2);};
            for(int i=0;i<n;++i){
                int wins=0;
                for(int j=0;j<n;++j)if(i!=j){
                    int support=(pos(a[i])>pos(a[j]))+(pos(n-1-b[i])<pos(n-1-b[j]))+(i<j);
                    if(support!=1&&support!=2)throw logic_error("unanimity");
                    wins+=support==2;
                }
                if(2*wins!=margin[i]+n-1)throw logic_error("wrong score");
            }
        }
    }

    void generate(int i,int previous,int total){
        if(i==n){
            if(total==0)evaluate();
            return;
        }
        int hi=min(previous,(i+1)*(n-i-1)-total-(i+1<n));
        if(step==2 && (hi+n-1)%2) --hi;
        for(int value=hi;value>=1-n && total+value*(n-i)>=0;value-=step){
            margin[i]=value;
            generate(i+1,value,total+value);
        }
    }
};

#ifndef MARGIN_LIBRARY
int main(int argc,char **argv){
    if(argc!=4)return 2;
    int from=stoi(argv[1]),to=stoi(argv[2]),mode=stoi(argv[3]);
    if(from<1 || to>MAX_N || from>to || mode<1 || mode>2)return 2;
    for(int n=from;n<=to;n++){
        Search s{n,mode};
        s.generate(0,n-1,0);
        cout<<"PASS n="<<n<<" step="<<mode<<" direct="<<s.cases
            <<" nodes="<<s.nodes<<" max="<<s.most<<endl;
    }
}
#endif
