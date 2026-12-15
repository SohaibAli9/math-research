# Diwan's weighted-cycle conjecture

**PARTIAL.** I obtain two computer-assisted results for arbitrary vertex and edge labels.

* **Uniform bound.** For every finite abelian group of order $k\ge5$, minimum degree $2k-3$ suffices. This improves the sufficient bound in [Diwan’s Theorem 2](https://arxiv.org/pdf/2407.01198v1#page=10) by two. The proof combines [a symbolic argument](UNIFORM.md) with [a lemma about two missing path weights](TAIL.md). For odd orders $k\ge7$, a further [three-missing-weight argument](THREE.md) gives $2k-4$.
* **Sharp cyclic cases.** For $k=4,5,6$, minimum degree $k+1$ suffices on graphs of every finite order. The [modulo-four proof](PROOF.md) permits mixed odd and even vertex labels and also recovers the known case $k=3$. The [modulo-five proof](SHARP5.md) uses additional three-terminal arguments and a choice of which marks to keep. The [modulo-six proof](SHARP6.md) uses finite certificates checked independently of the search.

The [short order-four calculation](FOUR.md) also handles the Klein group. Together with the known order-two case, this gives sufficiency at $k+1$ for every finite abelian group of order $2\le k\le6$. The full $k+1$ question for $k\ge7$ is unresolved here. The first open case here is $k=7$ at degree eight. The work has no Lean formalization or outside review.

For modulus four and each $n\ge5$ the maximum edge count of a zero-free graph is **$4n-10$**. Joining a weight-one triangle to a weight-zero tree of order $n-3$, with every edge weight zero, attains the bound. The threshold therefore cannot be lowered to minimum degree four. For modulus five and $n\ge6$ the corresponding sharp edge bound is $5n-15$, attained with a weight-one clique of order four in the same construction.

The [proof](PROOF.md) follows the graph in reverse order of minimum-degree deletion. It records a few terminals of bounded degree, path weights between them, and possible total weights of disjoint paths. The finite calculation checks that this information can always be maintained unless a zero cycle is forced. All four residues are allowed at every new vertex. The calculation gives a result for graphs of arbitrary order because it checks the induction step.

Two independently implemented calculations close the modulo-four argument. One builds small graphs explicitly and lists paths by DFS. The other computes possible disjoint-path sums recursively by removing the last added vertex. Both reach **16,052,113** states and **49,052** distinct four-terminal records. See the [audit](AUDIT.md) for what they test and what remains unverified.

At degree six modulo five, two programs check 3,339,308 visits each and export identical tables with 17,404 four-terminal records and 20,452 three-terminal tests. The [comparison receipt](verification/receipts/sharp5.txt) gives the checksums.

At degree seven modulo six, a separate checker verified 634,284 four-terminal and 164,578 three-terminal records in the [main certificate](verification/receipts/sharp6.txt), as well as all prerequisite calculations. The checker enumerates paths directly and never trusts a rejected branch of the search. A second certificate using an extra subgroup argument also passed.

The uniform calculation uses integer linear relations in formal group elements. It avoids division in the group. A separate exact comparison shows that the 808 C++ cases and 796 Python cases represent the same labeled models, across all 279 graph shapes. A separate calculation shows that a pair at degree at most $d$ with $k-2$ different path weights in a reverse prefix suffices when the final minimum degree is $d+4$ or higher. At order five two further implementations agree on all the aggregate counts, including 17,380 visits at degree seven.

## Files

* [Screening](SCREENING.md) gives the primary statement, the Lean target, the distinction from complete digraphs, and recent work of Lucas Daniel Flowers on $k=3$ and even vertex labels at $k=4$.
* [Uniform bound](UNIFORM.md) describes the symbolic calculation in [uniform.cpp](verification/uniform.cpp), its [Python replay](verification/uniform.py), and the [branch comparison](verification/compare.py).
* [Short order-four proof](FOUR.md) covers both groups of order four. Its [generator](verification/four.cpp) and [checker](verification/check4.cpp) use 8,623 records for the cyclic group and 5,632 for the Klein group.
* [Proof](PROOF.md) gives the induction and the finite rules for [network.cpp](verification/network.cpp) and [linkages.cpp](verification/linkages.cpp).
* [Sharp modulo-five proof](SHARP5.md) gives the extra lemma and the verification rules for [sharp5_graph.cpp](verification/sharp5_graph.cpp) and [sharp5_linkages.cpp](verification/sharp5_linkages.cpp).
* [Sharp modulo-six proof](SHARP6.md) describes the [certificate generator](verification/six.cpp) and [independent checker](verification/check6.cpp).
* [Two missing residues](TAIL.md) proves the local lemma, completes the bound $2k-3$, and explains the [coefficient calculation](verification/tail.cpp), [symbolic replay](verification/tail_symbolic.cpp), and [order-five calculation](verification/five.cpp).
* [Three missing residues](THREE.md) gives the next improvement for odd groups. The [certificate checker](verification/check_missing.cpp) reports the inequalities used, and the [lattice calculation](verification/cover.py) checks coverage.
* [Restricted translations](STEPS.md) gives an analytic gain of two path weights in three degrees for one class of sets.
* [Search report](RESULT.md) gives the separate finite-host calculations, including the unrestricted $k=5,6$ cases through ten vertices, the normalization and the limitations of extrapolating from small hosts.
* [Standalone verifier](verification/verify.py) reads a candidate graph or runs exact self-tests. [Transfer tests](verification/transfer.py) compare the induction rule against explicit graphs. [Replay driver](verification/reproduce.py) builds the C++ checks with one compiler invocation at a time.

## Reproduction

From the directory containing this file, run the following commands. Python 3.11 or later and a C++20 compiler named `g++` suffice. All runtime Python dependencies are from the standard library. The proof run can take tens of minutes on a single CPU. Binaries and temporary data go outside the source tree.

```bash
python3 -B verification/verify.py
python3 -B verification/transfer.py
python3 -B verification/reproduce.py smoke
python3 -B verification/reproduce.py four
python3 -B verification/reproduce.py uniform
python3 -B verification/reproduce.py tail --extended
python3 -B verification/reproduce.py three-odd
python3 -B verification/reproduce.py proof
python3 -B verification/reproduce.py sharp5
python3 -B verification/reproduce.py sharp6
python3 -B verification/reproduce.py census
python3 -B verification/reproduce.py families
```

The short smoke test covers $k=3$ and a forced early stop. The four run checks both groups of order four in seconds. The longer proof run independently checks the cyclic case. The sharp5 and sharp6 runs check the conjectured degrees for $k=5,6$. Adding `--extended` to sharp6 also checks a second certificate using the optional subgroup rule. The uniform run checks the intermediate bound $2k-2$ for all groups of order at least three. The tail run together with the uniform run checks $2k-3$ for all groups of order at least five. Omitting `--extended` from the tail run skips the slower, second symbolic calculation. Use `families --extended` for the additional clique checks modulo ten and eleven. The census and family searches are separate evidence and are unnecessary for the theorem. To use the locked environment, run `uv run --frozen --offline python -B reproduce.py proof` from [verification](verification/pyproject.toml). The tested tools are CPython 3.13.5 and GCC 14.2.0 on Debian 13.

For a proposed counterexample, pass a JSON file to `python3 -B verification/verify.py FILE`. Its keys are `k`, `vertices` (integer weights in vertex-number order), and `edges` (one array `[u,v,w]` for each edge). Vertices are numbered from zero. A file run exits with code zero only on a valid counterexample, one for an inadmissible or refuted candidate, and two for invalid input. The default checks both enumeration and DP. The options `--method first` and `--method dp` respectively stop at a witness or count by subsets. Exact verification may be exponential.
