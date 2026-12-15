// Remove candidates in score order. Use opposite ends of two remaining ballots.
#define CHECK_PARTS
#include "exhaust.cpp"
#include <unordered_set>

struct Key {
    Mask x,y,z;
    bool operator==(const Key&) const=default;
};
struct Hash {
    size_t operator()(const Key& k)const {
        return size_t(k.x)*0x9e3779b97f4a7c15ULL ^ size_t(k.y)*0xc2b2ae3d27d4eb4fULL ^ k.z;
    }
};

struct Doors:Check{
    std::unordered_set<Key,Hash> seen;
    int voter[3][limit]{};
    explicit Doors(int n,bool strict):Check(n,strict){}
    bool rec(int i,Mask a,Mask b,Mask c) {
        ++nodes;
        if(!a)return true;
        Mask pos[3]{a,b,c};
        int ord[3]{0,1,2};
        std::sort(ord,ord+3,[&](int x,int y){return pos[x]<pos[y];});
        Key key{pos[ord[0]],pos[ord[1]],pos[ord[2]]};
        if(!seen.empty()&&seen.contains(key))return false;
        int target=m-1+Check::a[i];
        for(int u=0;u<3;u++){
            if(u&&pos[ord[u]]==pos[ord[u-1]])continue;
            int x=ord[u];
            int low=std::countr_zero(pos[x]);
            for(int v=0;v<3;v++)if(v!=u){
                if(v&&u!=v-1&&pos[ord[v]]==pos[ord[v-1]])continue;
                int y=ord[v],z=3-x-y;
                int high=std::bit_width(pos[y])-1;
                int p=target-high-low;
                if(p<0||p>=m||!(bit(p)&pos[z]))continue;
                Mask next[3]{a,b,c};
                next[x]^=bit(low);next[y]^=bit(high);next[z]^=bit(p);
                if(rec(i+1,next[0],next[1],next[2])){
                    voter[x][i]=low;voter[y][i]=high;voter[z][i]=p;
                    return true;
                }
            }
        }
        if(seen.size()<200000)seen.insert(key);
        return false;
    }
    void test(){
        if(seen.bucket_count()>8192)decltype(seen){}.swap(seen);
        else seen.clear();
        Count old=nodes;
        if(!rec(0,lower(m),lower(m),lower(m))){
            coutmiss(old);
            std::exit(1);
        }
        maxnodes=std::max(maxnodes,nodes-old);
        Mask used[3]{};
        for(int i=0;i<m;i++){
            int wins=0;
            bool bottom=false,top=false;
            for(int r=0;r<3;r++){
                auto remaining=lower(m)^used[r];
                bottom|=voter[r][i]==std::countr_zero(remaining);
                top|=voter[r][i]==int(std::bit_width(remaining))-1;
                used[r]|=bit(voter[r][i]);
            }
            if(!bottom || !top)fail("missed opposite ends");
            for(int j=0;j<m;j++)if(i!=j){
                int support=0;
                for(int r=0;r<3;++r)support+=voter[r][i]>voter[r][j];
                if(support!=1 && support!=2)fail("unanimity");
                wins+=support==2;
            }
            if(wins!=a[i])fail("wrong degree");
        }
        for(Mask v:used)if(v!=lower(m))fail("non-permutation");
        ++cases;
    }
    void coutmiss(Count old){
        std::cout<<"MISS n="<<m<<" count="<<cases<<" scores";
        for(int i=0;i<m;++i)std::cout<<" "<<a[i];
        std::cout<<" nodes="<<nodes-old<<std::endl;
    }
    void lists(int i,int sum,int lo){
        int high=std::min(m-1,(triangle(m)-sum)/(m-i));
        int low=std::max(lo,triangle(i+1)-sum+int(reduce && i+1<m));
        for(a[i]=low;a[i]<=high;++a[i]){
            if(i==m-1)test();
            else lists(i+1,sum+a[i],a[i]);
        }
    }
};
int main(int argc,char**argv){
    bool strict = argc==4 && std::string(argv[3])=="--strict";
    if((argc!=3 && !strict) || std::stoi(argv[1])<1 || std::stoi(argv[2])>limit)return 2;
    for(int n=std::stoi(argv[1]);n<=std::stoi(argv[2]);++n){
        Doors d(n,strict);
        d.lists(0,0,0);
        if(d.cases!=(strict?strict_count(n):expected[n]))throw std::runtime_error("count");
        std::cout<<"PASS n="<<n<<" checked="<<d.cases<<" nodes="<<d.nodes<<" max="<<d.maxnodes<<std::endl;
    }
}
