// Verify contiguous ranges of the strict lists with maximum prefix slack above T.
#define CHECK_PARTS
#define FAST_SEARCH
#define CREST_CHECK
#include "exhaust.cpp"
#include <vector>

struct High : Check {
    int bound;
    Count skip, remaining;
    std::vector<Count> memo;

    High(int n, int T, Count start, Count length, Count seed)
        : Check(n,true), bound(T), skip(start), remaining(length),
          memo(2*(n+1)*(n+1)*(triangle(n)+1)) {
        checksum = seed;
    }

    Count entries(int i, int sum, int lo, bool hit) {
        if(i==m)return hit && sum==triangle(m);
        size_t key=(((i*(m+1)+lo)*(triangle(m)+1)+sum)*2+int(hit));
        auto& cell=memo.at(key);
        if(cell)return cell-1;
        int high=std::min(m-1,(triangle(m)-sum)/(m-i));
        int low=std::max(lo,triangle(i+1)-sum+int(i+1<m));
        Count size=0;
        for(int x=low;x<=high;++x){
            int s=sum+x;
            size+=entries(i+1,s,x,hit || s-triangle(i+1)>bound);
        }
        cell=size+1;
        return size;
    }

    void range(int i,int sum,int lo,bool hit) {
        if(!remaining)return;
        Count size=entries(i,sum,lo,hit);
        if(skip>=size){
            skip-=size;
        }else if(hit && !skip && size<=remaining){
            if(i==m)evaluate();
            else enumerate(i,sum,lo);
            remaining-=size;
        }else{
            if(i==m)throw std::runtime_error("invalid leaf");
            int high=std::min(m-1,(triangle(m)-sum)/(m-i));
            int low=std::max(lo,triangle(i+1)-sum+int(i+1<m));
            for(a[i]=low;a[i]<=high && remaining;++a[i]){
                int s=sum+a[i];
                range(i+1,s,a[i],hit || s-triangle(i+1)>bound);
            }
        }
    }
};

int main(int argc,char **argv){
    if(argc!=6)return 2;
    int m=std::stoi(argv[1]), T=std::stoi(argv[2]);
    if(m<1 || m>limit || T<0 || T>triangle(m))return 2;
    Count start=std::stoull(argv[3]), length=std::stoull(argv[4]);
    Count seed=std::stoull(argv[5],nullptr,16);
    High part(m,T,start,length,seed);
    Count size=part.entries(0,0,0,false);
    if(start>size || length>size-start)return 2;
    part.range(0,0,0,false);
    if(part.skip || part.remaining || part.cases+part.reflected!=length)
        throw std::runtime_error("partial count");
    std::cout<<"RANGE m="<<m<<" bound="<<T<<" high="<<size
             <<" first="<<start<<" length="<<length<<" profiles="<<part.cases
             <<" reflected="<<part.reflected<<" fixed="<<part.selfdual<<" nodes="<<part.nodes
             <<" max="<<part.maxnodes<<" initial="<<std::hex<<seed
             <<" digest="<<part.checksum<<std::dec<<std::endl;
}
