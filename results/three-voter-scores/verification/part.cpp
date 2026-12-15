// Verify an interval of the lexicographically sorted strict lists.
// The caller concatenates adjacent intervals, retaining the witness digest.
#define CHECK_PARTS
#define FAST_SEARCH
#include "exhaust.cpp"

struct Interval : Check {
    Count skip, remaining;
    Count memo[limit+1][limit+1][triangle(limit)+1]{};

    Interval(int n, Count first, Count length, Count seed)
        : Check(n,true), skip(first), remaining(length) {
        checksum = seed;
    }

    Count entries(int i, int sum, int lo) {
        if (i == m) return sum==triangle(m);
        auto& cell = memo[i][lo][sum];
        if (cell) return cell-1;
        int high = std::min(m-1,(triangle(m)-sum)/(m-i));
        int low = std::max(lo,triangle(i+1)-sum+int(i+1<m));
        Count count = 0;
        for (int z=low; z<=high; ++z) count += entries(i+1,sum+z,z);
        cell = count+1;
        return count;
    }

    void range(int i, int sum, int lo) {
        if (!remaining) return;
        Count size = entries(i,sum,lo);
        if (skip >= size) {
            skip -= size;
        } else if (!skip && size <= remaining) {
            if (i==m) evaluate();
            else enumerate(i,sum,lo);
            remaining -= size;
        } else {
            if (i==m) throw std::runtime_error("invalid leaf");
            int high = std::min(m-1,(triangle(m)-sum)/(m-i));
            int low = std::max(lo,triangle(i+1)-sum+int(i+1<m));
            for (a[i]=low; a[i]<=high && remaining; ++a[i])
                range(i+1,sum+a[i],a[i]);
        }
    }
};

int main(int argc, char** argv) {
    if (argc!=5) return 2;
    int m=std::stoi(argv[1]);
    if (m<1 || m>limit) return 2;
    Count start=std::stoull(argv[2]), length=std::stoull(argv[3]);
    Count seed=std::stoull(argv[4],nullptr,16);
    if (!length || start>strict_count(m) || length>strict_count(m)-start) return 2;
    Interval part(m,start,length,seed);
    if (part.entries(0,0,0)!=strict_count(m)) throw std::runtime_error("strict count");
    part.range(0,0,0);
    if (part.skip || part.remaining || part.cases+part.reflected!=length)
        throw std::runtime_error("partial count");
    std::cout << "PART m=" << m << " first=" << start << " length=" << length
              << " profiles=" << part.cases << " reflected=" << part.reflected
              << " fixed=" << part.selfdual << " nodes=" << part.nodes
              << " max=" << part.maxnodes << " initial=" << std::hex << seed
              << " digest=" << part.checksum << std::dec << std::endl;
}
