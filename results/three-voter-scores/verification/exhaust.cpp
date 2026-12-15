// Independent fast finite check for Karpov and Karabekyan, Conjecture 1.
// Build with g++ -O3 -march=native -std=c++20 exhaust.cpp -o /path/to/exhaust
// Usage: exhaust FIRST LAST [--reduce]. No input files or parallelism.
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

#if defined(LONG_BATCH) && defined(BATCH_CHECK)
using Mask = std::uint64_t;
#else
using Mask = std::uint32_t;
#endif
using Count = std::uint64_t;
#ifdef CREST_CHECK
constexpr int limit = 31;
#elif defined(BATCH_CHECK) && defined(LONG_BATCH)
constexpr int limit = 40;
#elif defined(BATCH_CHECK)
constexpr int limit = 30;
#else
constexpr int limit = 25;
#endif
constexpr int triangle(int n) { return n*(n-1)/2; }
constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr Mask lower(int i) { return bit(i)-1; }
constexpr Mask lowbit(Mask v) { return v & -v; }

// https://oeis.org/A000571/b000571.txt from index 0
constexpr Count expected[] = {
    1,1,1,2,4,9,22,59,167,490,1486,4639,14805,48107,158808,531469,
    1799659,6157068,21258104,73996100,259451116,915695102,3251073303ULL,11605141649ULL,41631194766ULL,
    150021775417ULL
};

// Compute the number of sequences without a proper tight prefix. The first
// tight prefix is unique, and the shifted remainder is any score sequence.
constexpr Count strict_count(int n) {
    Count sizes[limit+1]{};
    for (int j=1; j<=n; ++j) {
        sizes[j]=expected[j];
        for (int k=1; k<j; ++k) sizes[j]-=sizes[k]*expected[j-k];
    }
    return sizes[n];
}

struct Check {
    int m;
    int a[limit]{}, d[limit]{}, row[limit]{}, col[limit]{};
    bool reduce;
    Count cases = 0, nodes = 0, maxnodes = 0, reflected = 0, selfdual = 0;
    Count checksum = 14695981039346656037ULL;
    Check(int n, bool reduced): m(n), reduce(reduced) {}

    // Use one free row and one free column on each requested diagonal.
    // The column mask is reversed. The choice of pivot only orders the search.
    template<bool quick>
    bool assign(Mask rows, Mask cols, Mask left, Count until, std::uint32_t seed) {
        ++nodes;
        if (!left) return true;
        int best = m+1, pivot = -1;
        Mask options = 0;
        for (Mask l=left; l; l &= l-1) {
            int k = std::countr_zero(l);
            int i = k%2 ? m-1-k/2 : k/2;
            int shift = d[i]+1-m;
            Mask opt = rows & (shift >= 0 ? cols << shift : cols >> -shift);
            int count = std::popcount(opt);
            if (count < best) {
                if (!count) return false;
                pivot = k;
                best = count;
                options = opt;
                if (best == 1) break;
                // The quick pass tries alternating ends first.
                if constexpr (quick) if (std::popcount(left)>8) break;
            }
        }
        int i = pivot%2 ? m-1-pivot/2 : pivot/2;
        if constexpr (quick) {
            seed ^= seed << 13;
            seed ^= seed >> 17;
            seed ^= seed << 5;
        }
        while (options) {
            if constexpr (quick) if (nodes >= until) return false;
            bool high = quick && (seed ? (seed & 1) : (i & 1));
            Mask choice = high ? std::bit_floor(options) : lowbit(options);
            options ^= choice;
            row[i] = std::countr_zero(choice);
            col[i] = d[i] - row[i];
            if (assign<quick>(rows ^ choice, cols ^ bit(m-1-col[i]),
                              left ^ bit(pivot), until, seed))
                return true;
        }
        return false;
    }

    bool match(Mask rows, Mask cols, Mask left) {
#ifdef FAST_SEARCH
        // Bounded deterministic attempts use different orderings of the same
        // options. Exhaustive search below handles any unresolved instance.
        if (assign<true>(rows,cols,left,nodes+m+16,0)) return true;
        for (unsigned j=0; j<15; ++j) {
            Count until = nodes+m+(36U << (j/3));
            if (assign<true>(rows,cols,left,until,(j+3)*1032045391U)) return true;
        }
#endif
        return assign<false>(rows,cols,left,0,0);
    }

    [[noreturn]] void fail(const char* why) const {
        std::cerr << why << " m=" << m << " scores";
        for (int i=0;i<m;++i) std::cerr << ' ' << a[i];
        std::cerr << '\n';
        std::exit(1);
    }

    // Do not infer the result from diagonal sums. Count the wins directly.
    // For candidate i, each bit in b[v][i] represents an opponent ranked lower.
    void check_ballots() const {
        Mask b[3][limit]{};
        for (int v=0;v<3;++v) {
            int who[limit]{};
            Mask used=0;
            for (int i=0;i<m;++i) {
                int rank = v==0 ? m-1-i : v==1 ? row[i] : col[i];
                if (rank<0 || rank>=m || (used & bit(rank))) fail("invalid ballot");
                used |= bit(rank);
                who[rank]=i;
            }
            Mask below = 0;
            for (int rank=0;rank<m;++rank) {
                int i = who[rank];
                b[v][i]=below;
                below |= bit(i);
            }
        }
        for (int i=0;i<m;++i) {
            Mask x=b[0][i], y=b[1][i], z=b[2][i];
            if ((x&y&z) || (x|y|z)!=(lower(m)^bit(i))) fail("unanimity");
            if (std::popcount((x&y) | (x&z) | (y&z)) != a[i]) fail("wrong outdegree");
        }
    }

    void evaluate() {
        if (reduce) {
            // Duality sends a to (m-1-reversed(a)); retain the smaller member.
            int i=0;
            while (i<m && a[i]+a[m-1-i]==m-1) ++i;
            if (i==m) ++selfdual;
            else if (a[i]+a[m-1-i]>m-1) {
                ++reflected;
                return;
            }
        }
        int sum=0;
        for (int i=0;i<m;++i) {
            sum += a[i];
            if (a[i]<0 || a[i]>=m || (i && a[i]<a[i-1]) || sum<triangle(i+1))
                fail("invalid sequence");
            d[i]=a[i]+i;
        }
        if (sum!=triangle(m)) fail("wrong total");
        Count before = nodes;
        if (!match(lower(m), lower(m), lower(m))) fail("unresolved by X-rays");
        maxnodes=std::max(maxnodes, nodes-before);
        check_ballots();
        ++cases;
        // Reproducible stream fingerprint, not used as evidence in place of checks.
        for (int i=0;i<m;++i) {
            constexpr int width = sizeof(Mask)==8 ? 6 : 5;
            checksum ^= Count((a[i]<<(2*width)) | (row[i]<<width) | col[i]);
            checksum *= 1099511628211ULL;
        }
    }

    void enumerate(int i, int sum, int lo) {
        int high=std::min(m-1,(triangle(m)-sum)/(m-i));
        int low=std::max(lo,triangle(i+1)-sum+int(reduce && i+1<m));
        for (a[i]=low;a[i]<=high;++a[i]) {
            if (i==m-1) evaluate();
            else enumerate(i+1,sum+a[i],a[i]);
        }
    }
};

#ifdef BATCH_CHECK
// Stream fixed-width records produced by finite.py. Each byte is one
// nonnegative outdegree and the number of records is checked at EOF.
int main(int argc, char** argv) {
    if (argc!=3) return 2;
    int m=std::stoi(argv[1]);
    if (m<1 || m>limit) return 2;
    Count wanted=std::stoull(argv[2]);
    Check check(m,false);
    std::array<char,limit> bytes{};
    while (std::cin.read(bytes.data(),m)) {
        for (int i=0;i<m;++i) check.a[i]=static_cast<unsigned char>(bytes[i]);
        check.evaluate();
    }
    if (!std::cin.eof() || std::cin.gcount()!=0 || check.cases!=wanted)
        throw std::runtime_error("incomplete or unexpected score stream");
    std::cout << "PASS batch m=" << m << " profiles=" << check.cases
              << " nodes=" << check.nodes << " max=" << check.maxnodes
              << " digest=" << std::hex << check.checksum << std::dec << std::endl;
}
#elif !defined(CHECK_PARTS)
int main(int argc, char** argv) {
    bool reduce=(argc==4 && std::string(argv[3])=="--reduce");
    if (argc!=3 && !reduce) return 2;
    int first=std::stoi(argv[1]), last=std::stoi(argv[2]);
    if (first<1 || last>limit || first>last) return 2;
    for (int m=first;m<=last;++m) {
        auto start=std::chrono::steady_clock::now();
        Check check(m,reduce);
        check.enumerate(0,0,0);
        Count wanted=reduce ? strict_count(m) : expected[m];
        if (check.cases + check.reflected != wanted ||
            (reduce && check.cases != check.reflected + check.selfdual))
            throw std::runtime_error("count mismatch");
        double seconds=std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
        std::cout << "PASS m=" << m << " profiles=" << check.cases << " reflected=" << check.reflected
                  << " tight=" << expected[m]-wanted << " nodes=" << check.nodes
                  << " max=" << check.maxnodes << " digest=" << std::hex << check.checksum
                  << std::dec << " seconds=" << seconds << std::endl;
    }
}
#endif
