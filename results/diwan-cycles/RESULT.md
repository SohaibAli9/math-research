# Finite-host search and related observations

**Scope.** These searches look for counterexamples with arbitrary labels. Finite negative results do not prove the conjecture. The all-order arguments for $k=4,5,6$ are in [PROOF.md](PROOF.md), [SHARP5.md](SHARP5.md) and [SHARP6.md](SHARP6.md).

## Results

No counterexample was found. All advertised negative searches exhausted the specified cases.

| $k$ | Zero-free $K_{k+1}$ | $K_{k+2}$ | $K_{k+1,k+1}$ |
|---|---|---|---|
| 3 | yes | impossible | impossible |
| 4 | yes | impossible | impossible |
| 5 | yes | impossible | impossible |
| 6 | yes | impossible | impossible |
| 7 | yes | impossible | impossible |
| 8 | yes | impossible | impossible |
| 9 | yes | impossible | impossible |
| 10 | by Diwan | impossible | untested here |
| 11 | by Diwan | impossible | follows from the odd-order result below |

The first column is a control at minimum degree $k$. The other two columns have minimum degree $k+1$. The modulus-four biclique has 3,940 simple cycles. The search did not assume that any label was even.

For $k=4,5,6$ both exact labeling programs excluded every admissible simple graph on at most ten vertices. The following counts are numbers of isomorphism classes of **edge-minimal** eligible hosts. A dash indicates that no simple graph of that order can meet the degree bound.

| $k$ | $n=6$ | $n=7$ | $n=8$ | $n=9$ | $n=10$ | Total |
|---|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 1 | 7 | 32 | 483 | 524 |
| 5 | - | 1 | 1 | 9 | 71 | 82 |
| 6 | - | - | 1 | 1 | 12 | 14 |

An additional $17$ edge-minimal graphs on eight vertices for $k=3$ give 637 graphs checked by both solvers. Further tests covered the five stored 5-regular bipartite graphs of orders 12 and 14, the 19 connected degree-5 circulant step sets through order 12 for $k=4$, and the 20 connected degree-6 circulant step sets through order 11 for $k=5$. Step sets may yield isomorphic graphs. Balanced bicliques are also blow-ups of a single edge.

## Labeling algorithms

We work modulo $k$ throughout. This covers all integer labels. At $k=6$, avoiding zero means that the residues modulo two and three never vanish on the **same** cycle. At $k=4$, testing two independent binary sums instead would change the group. The implementation uses addition modulo four with carries.

The two programs use different search coordinates.

1. [search.cpp](verification/search.cpp) orders vertices so every non-root has an earlier neighbor, and fixes the edge to its earliest neighbor to zero by choosing vertex potentials successively. With the root label reduced modulo $\gcd(2,k)$, all later vertex labels remain unrestricted. In canonical mode, a uniform change $a\mapsto a-c$, $e\mapsto e+c$ first makes the root label zero, including for even $k$. For a new vertex of label $a$ and incident labels $e_i$, a forbidden pair is exactly $a+e_i+e_j\in -P_{ij}$ for $P_{ij}$ the full path-weight set in the previous graph. Every new simple cycle is obtained this way. The solver enumerates consistent label choices by finite-domain backtracking with forward checking. At larger prefixes it memoizes the set of possible negative suffix sums for a fixed target, endpoint and unused set. Identical weighted vertex rows are interchangeable as the next interior vertex when both choices remain available. A bounded run returns `UNKNOWN` at its node limit.
2. [independent.cpp](verification/independent.cpp) assigns edges one at a time and forbids precisely the negatives of path weights between the new edge's ends in the assigned subgraph. If $k$ is odd, $2$ is invertible and vertex weights can be absorbed into edges. For even $k$, make the root label zero by the uniform change, reduce each vertex weight to its parity by an integer potential, and use the remaining freedom to add $k/2$ at a vertex. The latter fixes its vertex label and shifts each incident edge by $k/2$. Working from parent to child puts each tree-edge label in $[0,k/2-1]$. All other edges range over the full group. This implementation uses no host automorphisms.

For the first program define $B_{ij}=a_i+a_j+2e_{ij}$, invariant under the potential and uniform additive changes. Multiplying everything by a unit preserves zero-freeness. One can therefore select the least representative of the unit orbit on edge 01. On a clique or the tested alternating bicliques, edge transitivity permits choosing 01 to be least over every edge and every unit. The remaining spokes from each of the two first vertices in a biclique, or the root in a clique, can be sorted by $B$.

The optional stronger symmetry test chooses a lexicographically minimal code that interleaves each new spoke $B$ with the other normalized edges to earlier vertices in order. At a clique root $r$, the normalized edge on $x,y\ne r$ is $e_{xy}-e_{rx}-e_{ry}-a_r$. At a biclique root edge $rs$, with $x$ adjacent to $r$ and $y$ to $s$, it is $e_{xy}-e_{rx}-e_{sy}+e_{rs}$. These follow from setting the tree edges to zero. A smaller prefix under a permutation extending to the full host and a unit would give a smaller full code. Swapping the two parts is used only when both the prefix and host are balanced. Omitting redundant permutations of identical rows can only weaken this pruning. For the census the stronger test was disabled.

The solver found, for example, a zero-free weighting of $K_5$ modulo four with vertex vector $(0,0,0,0,1)$, unit edges on the triangle on vertices $1,2,3$ (zero-based numbering), and all other edges zero. [verify.py](verification/verify.py) independently counts 9, 18 and 10 cycles of residues 1, 2 and 3, respectively. It rejects this graph as a counterexample because its minimum degree is four.

## Why the census is exhaustive

If a supergraph admits a zero-free assignment then so does every subgraph with the restricted labels. Delete edges while preserving minimum degree $k+1$. The complement of the resulting graph is maximal subject to maximum degree $d=n-k-2$. In that complement the vertices with degree below $d$ form a clique, since otherwise one could add another edge. Conversely this clique condition is sufficient for maximality. There are at most $d$ such vertices.

The [graph6 files](verification/census) named `minimal-k-n.g6` contain these **complements**. The bipartite files contain the hosts directly. The inputs were generated with Debian nauty 2.8.9, using the `minimal` and `bipartite-regular` modes of [campaign.py](verification/campaign.py). The regular mode uses the regular, connected, bipartite filters. The minimal mode enumerates maximum degree $d$ and $2m\ge nd-d^2$, then checks the clique condition. These bounds follow by charging at most $d$ missing degree units to each of at most $d$ unsaturated vertices. For $d=2$ the complement consists of cycles and at most one isolated vertex or isolated edge.

The separate [coverage checker](verification/coverage.py) verifies the finite lists without trusting the generator. It tests that the complement of each supplied host is maximal under the degree cap, rules out duplicate isomorphism classes by explicit bijections, and computes each orbit size $n!/|\operatorname{Aut}(H)|$. Independently it counts all labeled maximal complements. Choose the $u$ unsaturated vertices, make them a clique, and for each choose up to $d-u$ distinct neighbors among the remaining vertices with available capacity. Complete the remaining prescribed degrees by choosing a vertex and its neighbors recursively. Sorting the residual degrees shares subproblems and still counts distinct choices of labeled neighbors. The number of completions summed over $u$, weighted by $\binom{n}{u}$, must equal the sum of the orbit sizes. For $(k,n)=(4,10)$ both counts give 835,740,531.

## Two useful reductions

**Odd-order bicliques.** For odd $k$, take a perfect matching $x_i y_i$ in $K_{k+1,k+1}$. On the complete digraph on the matching indices label $i\to j$ by
\[
 a(x_i)+a(y_i)+e(x_i y_i)+e(y_i x_j).
\]
Apply [Campbell, Gollin, Hendrey and Steiner, Theorem 1.1](https://arxiv.org/pdf/2406.19855v2#page=1) to the cyclic group of order $k$. The resulting directed cycle expands to an undirected cycle whose vertices are distinct, since different matching edges have disjoint ends. Even a directed two-cycle expands to a simple four-cycle. This proves the biclique special case for every odd modulus. It cannot be applied this way to an arbitrary host of minimum degree $k+1$.

**Subdivisions.** A positive result on a particular host automatically covers every graph containing its subdivision. Keep the labels of branch vertices. For each replaced edge use the sum of its path labels excluding the branch endpoints. A simple cycle of the host lifts with exactly the same weight because the replacement paths are internally disjoint.

## Boundaries of the method

A collision of longest-path prefix sums typically leaves a backtrack term $B_{ij}$. It need not vanish. A counting argument using only distinct path weights also loses information about which paths avoid a specified terminal. [PROOF.md](PROOF.md) records the additional disjointness and avoidance data used for modulus four. The finite computations here impose no upper bound on the size of a possible counterexample for larger moduli.
