# Finite checks

These are finite results. A complete census at any fixed order leaves
the two general quantifiers open. Completeness of the set of inputs is
conditional on the cited graph generators and catalogues.

## Two passes through order 24

The inputs are connected simple cubic graphs, one per isomorphism
class. The column labelled 3 counts graphs admitting a solution using
at most three colours, and 4 counts those whose minimum is four.
The prism column counts graphs containing a triangular prism with a
triangle edge subdivided. The last column counts the remaining graphs,
all seven of which are bridgeless and impossible for every palette.

| Order | Graphs | 3 | 4 | Prism | Other impossible |
|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 0 | 0 | 0 | 1 |
| 6 | 2 | 1 | 1 | 0 | 0 |
| 8 | 5 | 2 | 3 | 0 | 0 |
| 10 | 19 | 8 | 8 | 0 | 3 |
| 12 | 85 | 62 | 22 | 1 | 0 |
| 14 | 509 | 400 | 104 | 4 | 1 |
| 16 | 4,060 | 3,169 | 871 | 19 | 1 |
| 18 | 41,301 | 36,626 | 4,561 | 114 | 0 |
| 20 | 510,489 | 475,463 | 34,187 | 839 | 0 |
| 22 | 7,319,447 | 6,935,025 | 376,808 | 7,613 | 1 |
| 24 | 117,940,535 | 114,113,700 | 3,743,758 | 83,077 | 0 |
| **Total** | **125,816,453** | **121,564,456** | **4,160,323** | **91,667** | **7** |

The initial [search](exploration/census.cpp) uses
[domain propagation](exploration/solve.hpp) for three then four
colours. It tests a palette as large as the order on every failure.
Any finite colouring can be relabelled into that palette. In a triple
where two current domains are disjoint, the third colour must lie in
their union. If both are the same singleton, the third colour must
differ. The only other pruning is edge inequality, branching and
permutation symmetry.

The [independent four-colour pass](verification/census.cpp) uses only
assigned values to propagate constraints. It directly checks a witness
against every edge and neighbourhood before accepting a graph. For a
failure, it certifies the prism shape by looking for a triangle with
three distinct outside neighbours forming a two-edge path, whose ends
have an additional common neighbour outside the six vertices. This is
exactly the impossible equal-outside-colours case for P in Section 2
of [PROOF.md](PROOF.md). The seventh vertex has one outgoing edge,
necessarily a bridge. For every other failure,
[replay.py](verification/replay.py) checks bridgelessness, exhibits
an isomorphism by exhaustive bijection search to one of the seven
templates and repeats the unrestricted equality search. This pass
independently checks the combined 3 and 4 columns. It does not certify
the split between those two columns.

## Generated pass through order 26

A third pass used [snarkhunter 2.0b](https://caagt.ugent.be/cubic/)
with the four-colour checker built into its output filter. It generated
all connected simple cubic graphs, including those with bridges.
It reproduced all aggregate four-colour counts and the isomorphism
types of all seven remaining graphs through order 24. This supplies
a second source of inputs for those orders. We used the same
filter to extend the four-colour check through order 26.

| Orders | Graphs | Witness checked | Prism obstruction | Other impossible |
|---|---:|---:|---:|---:|
| 4 through 24 | 125,816,453 | 125,724,779 | 91,667 | 7 |
| 26 | 2,094,480,864 | 2,093,422,282 | 1,058,582 | 0 |
| **Total** | **2,220,297,317** | **2,219,147,061** | **1,150,249** | **7** |

The five individual orders with negative cases outside the prism
obstruction reduce to the seven templates in [PROOF.md](PROOF.md).
All input totals agree with [House of Graphs](https://houseofgraphs.org/Cubic).
There is no claim of a three-colour count at order 26. The accepted
witnesses are checked during generation rather than stored.
Since components can share labels, the finite implication in Problem
5.1 extends to arbitrary cubic graphs with all components of order
at most 26, including the empty graph.

## Reproduction

The data directory used here is
`/root/data/math-research/cubic-homogeneous/`. It holds the catalogues
and uncommitted large-run output outside the repository. Input
checksums are in [catalogue.tsv](verification/catalogue.tsv). We used
the Debian nauty 2.8.9 tools for orders through 18. The other three
orders come from [House of Graphs](https://houseofgraphs.org/Cubic).
The published totals agree at every order.

To rebuild the data in a new directory, set D to its absolute path.
The commands use nauty-geng on PATH and fetch about 900 MB.

```bash
for n in 4 6 8 10 12 14 16 18; do
    nauty-geng -cq -d3D3 "$n" > "$D/c$n.g6"
done
base=https://houseofgraphs.org/data/cubics
curl -fsSL "$base/cub20.g6" -o "$D/c20.g6"
curl -fsSL "$base/cub22.g6.gz" -o "$D/c22.g6.gz"
gzip -dc "$D/c22.g6.gz" > "$D/c22.g6"
curl -fsSL "$base/Generated_graphs.24.03.g6.gz" -o "$D/c24.g6.gz"
```

From this result directory, the independent replay requires Python
3.13, a C++20 compiler and zlib development files. The audit used
Python 3.13.5, GCC 14.2.0 and zlib 1.3.1. The Python scripts have no
third-party dependencies.

```bash
D=/root/data/math-research/cubic-homogeneous
export TMPDIR="$D"
python3 verification/replay.py "$D" --through 18
python3 verification/replay.py "$D"
```

The optional `--receipts-only` switch checks hashes, counts and the
small negative cases using saved outputs in the original data directory.
It does not rerun the witness checker. A full pass through 24 took
roughly five minutes on the machine used here. To reproduce the first
pass, which is much slower, run

```bash
g++ -O3 -march=native -std=c++20 exploration/census.cpp -lz -o "$D/census"
for n in 4 6 8 10 12 14 16 18 20 22 24; do
    f="$D/c$n.g6"
    if test "$n" = 24; then f="$f.gz"; fi
    "$D/census" 3 bridges < "$f" > "$D/ex$n.txt"
done
```


## Reproducing the generated pass

The Debian build here used GCC 14.2.0, libnauty-dev 2.8.9 and
the 32-bit nauty word size. The generator is single-threaded. Run
from this result directory, with D set to a fresh data directory.
The optional third argument of the build script is the absolute
path to an extracted Debian usr directory when nauty is installed
locally. Its default is /usr.

```bash
url=https://caagt.ugent.be/cubic/snarkhunter-2.0b.zip
curl -fsSL "$url" -o "$D/snarkhunter-2.0b.zip"
hash=c5b7911fb5a069df5dbff56037db34ded0baf0fa57d9630919676007fe8b57f2
printf '%s  %s\n' "$hash" "$D/snarkhunter-2.0b.zip" | sha256sum -c -
unzip -q "$D/snarkhunter-2.0b.zip" 'snarkhunter-2.0b/*' -d "$D"
bash verification/build-filter.sh "$D/snarkhunter-2.0b" "$D/rebuild"
mkdir -p "$D/huntbin"
for n in 4 6 8 10 12 14 16 18 20 22 24 26; do
    out="$D/rebuild"
    if test "$n" = 26; then out="$D/huntbin"; fi
    "$D/rebuild/hunt" "$n" 3 s o g > "$out/emitted$n.g6" 2> "$out/hunt$n.log"
done
python3 verification/receipts.py "$D" --generator-only
```

Here 3 is the minimum girth. The options select only the indicated
order, standard output and graph6. The generator reports its own
input count in addition to the checker totals. The order-26 run took
about 96 CPU minutes. The source compiled for the through-24
reproduction gave a byte-identical executable to the one used at
order 26. GCC issued an upstream warning about a possible negative
size in a vertex-set copy. The compiled run completed and matched
the published totals. This does not independently prove generation
without omissions or duplicates.

## Bipartite input checks for three operations

The separate [edit test](exploration/edits.cpp) checks the predictions
of [BIPARTITE.md](BIPARTITE.md), [EXPANSION.md](EXPANSION.md)
and [ADJACENT.md](ADJACENT.md) on connected cubic bipartite input
through order 26. The bipartition is distinguished in the generator,
so isomorphic graphs after forgetting the two parts can recur.
These are tests of the structural proofs and are not added to the
main census totals.

| Test | Inputs or choices | Failures |
|---|---:|---:|
| Connected bipartite inputs | 544,570 | |
| Subdivide one edge, exempt its new vertex | 21,011,838 | 0 |
| Expand one vertex to a triangle | 14,007,892 | 8 choices in the cube |
| Expand both ends of one edge | 21,011,838 | 9 choices in K3,3 |

Each positive assignment is checked against the edited graph. The
negative outputs are individually compared with B and A and checked
by the unrestricted Python search. Reproduce with

```bash
g++ -std=c++20 -O3 -march=native exploration/edits.cpp -o "$D/edits"
for m in 3 4 5 6 7 8 9 10 11 12 13; do
    nauty-genbg -cq -d3D3 "$m" "$m" > "$D/b$m.g6"
    "$D/edits" < "$D/b$m.g6" > "$D/edits$m.txt" 2> "$D/logedits$m.txt"
    "$D/edits" --adjacent < "$D/b$m.g6" > "$D/adjedits$m.txt" 2> "$D/logadjedits$m.txt"
done
```

[receipts.py](verification/receipts.py) with just the data directory
as argument checks the generator logs, edit totals, small negative
cases, and the marked-core logs described in [WIDTH.md](WIDTH.md).
It does not rerun the large searches.
