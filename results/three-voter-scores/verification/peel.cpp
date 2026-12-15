#define MARGIN_LIBRARY
#include "margins.cpp"
#include <unordered_set>
struct State {
    bits a,b,t; int j;
    bool operator==(const State&) const=default;
};
struct Hash {
    size_t operator()(const State &s)const{
        size_t z=size_t(s.t)*0x9e3779b97f4a7c15ULL ^ (size_t(s.a)<<29) ^ s.b ^ (size_t(s.j)<<57);
        z=(z^(z>>30))*0xbf58476d1ce4e5b9ULL;
        z=(z^(z>>27))*0x94d049bb133111ebULL;
        return z^(z>>31);
    }
};
struct Peel:Search{
    unordered_set<State,Hash> seen;
    int which[MAX_N]{},mode=0;
    Count fallback=0;
    bool work(int j,bits x,bits y,bits left){
        ++nodes;
        if(!left)return true;
        if(popcount(left)>=5 && !seen.empty() && seen.contains({min(x,y),max(x,y),left,j}))
            return false;
        for(bool reverse:{false,true}){
        if(mode<2 && mode!=reverse)continue;
        int previous=999;
        int pos=reverse?j+popcount(left)-1:j;
        auto side=[&](bits v){return reverse?last(v):first(v);};
        bool first_side = reverse?last(x)<=last(y):first(x)>=first(y);
        for(bits S=left;S;){
            int i=side(S), val=margin[i];
            S^=bit(i);
            if(val==previous)continue;
            previous=val;
            for(int w=0;w<1+(x!=y);++w){
                bool use_x=first_side^w;
                int u=side(use_x?x:y),v=val+2*pos-u;
                if(v<0 || v>=n || !(bit(v)&(use_x?y:x)))continue;
                int r=use_x?u:v,c=use_x?v:u;
                if(work(j+1-reverse,x^bit(r),y^bit(c),left^bit(i))){
                    a[pos]=r;b[pos]=c;which[pos]=i;
                    return true;
                }
            }
        }
        }
        if(popcount(left)>=5 && seen.size()<1000000)seen.insert({min(x,y),max(x,y),left,j});
        return false;
    }
    void test(){
        if(n>1 && margin[0]==n-1)return;
        auto before=nodes;
        for(mode=0;mode<=2;mode++){
            if(seen.bucket_count()>8192)unordered_set<State,Hash>{}.swap(seen);
            else seen.clear();
            if(work(0,low(n),low(n),low(n)))break;
        }
        if(mode)++fallback;
        if(mode==3){
            cout<<"MISS n="<<n<<" scores";
            for(int i=n-1;i>=0;--i)cout<<" "<<(margin[i]+n-1)/2;
            cout<<" nodes="<<nodes-before<<endl;
            exit(1);
        }
        ++cases;most=max(most,nodes-before);
        bits r=low(n),c=r,t=r;
        for(int i=0;i<n;++i){
            for(int j=0;j<i;++j)if(a[j]>a[i] && b[j]>b[i])throw logic_error("inversion");
            if(a[i]+b[i]!=2*i+margin[which[i]])throw logic_error("sum");
            r^=bit(a[i]);c^=bit(b[i]);t^=bit(which[i]);
        }
        if(r||c||t)throw logic_error("missing slots");
    }
    void lists(int i,int previous,int total){
        if(i==n){
            if(!total)test();
            return;
        }
        int hi=min(previous,(i+1)*(n-i-1)-total-(i+1<n));
        if((hi+n-1)%2)--hi;
        for(int value=hi;value>=1-n && total+value*(n-i)>=0;value-=2){
            margin[i]=value;
            lists(i+1,value,total+value);
        }
    }
};
int main(int argc,char **argv){
    if(argc!=3)return 2;
    for(int n=stoi(argv[1]);n<=stoi(argv[2]);++n){
        Peel c;c.n=n;c.step=2;c.lists(0,n-1,0);
        cout<<n<<" total="<<c.cases<<" nodes="<<c.nodes<<" max="<<c.most<<" fallback="<<c.fallback<<endl;
    }
}
