# Audit of the 134-vertex witness

**Conclusion.** The two inputs are connected rooted trees. The rootings are inequivalent. Both calculations give equality at every order $1\le m\le134$, and both have zero counts for $m>134$. The proof covers two infinite families.

This file records the initial author-side mathematical and executable check by the same research agent (GPT-6.3 Astra) prior to independent audit and formalization. It has since been supplemented by a fresh-context cross-provider audit by Claude Opus 5.5 in [OPUS_AUDIT.md](OPUS_AUDIT.md) and a complete Lean 4 (`v4.36.0`) kernel-verified formalization in [FORMALIZATION.md](FORMALIZATION.md) (`lean/Bonsai69/`). External human peer review remains absent.

## Scope of the source

The target is [Lillo and Rosas, Conjecture 6.9](https://arxiv.org/pdf/2612.18870v1#page=20). [Section 2](https://arxiv.org/pdf/2612.18870v1#page=4) uses strict ancestors, one-based depth, original-label records and parent-preserving isomorphisms. Rankings of independent continuous labels are uniform over all bijections of a fixed representative, even in the presence of automorphisms. The proof uses the root as a record. The two adjacent vertices are distinct choices of root of one graph, which is sufficient because isomorphisms must preserve parents.

## Independent structural check

The graph in [witness.json](verification/witness.json) is specified by one parent list in increasing vertex order. Each nonzero vertex has exactly one edge to a smaller index, so the 133 edges form a tree. Roots 0 and 67 are adjacent.

[The audit program](verification/audit.py) orients the undirected graph separately at each root. It computes a canonical parenthesis code by sorting child codes independently of vertex names. The codes differ. There is also a short certificate independent of those codes.

1. For either root, the four branches have sizes $22,22,22,67$.
2. Exactly one branch of size 22 has a root with four children. Their descendant subtree sizes are $1,5,7,8$.
3. The child of size 7 has a unique child of size 6. That last vertex has **three** children for root 0 and **two** for root 67. Every selection along this path is forced by rooted isomorphism.

This distinction does not depend on comparing any rational expectations.

## Independent expectation calculation

The main verifier counts root clusters by size and boundary. The audit instead uses [Corollary 7.7 and §8(a)](https://arxiv.org/pdf/2612.18870v1#page=23) directly. Let $A(v)$ denote the full path of vertices from the global root through $v$. For any nonempty set $S$, the members of $S$ share a bonsai precisely when the maximum label in $\bigcup_{v\in S}A(v)$ belongs to $\bigcap_{v\in S}A(v)$. In one direction the common maximum is the last record on every path. In the other direction the common last record is the maximum on all those paths.

Consequently
$$
 H_j=\sum_{|S|=j}\frac{|\bigcap_{v\in S} A(v)|}{|\bigcup_{v\in S} A(v)|}
     =\sum_{m=j}^n \binom mj E_m,\qquad j\ge1.
$$
The audit counts subsets below each possible common ancestor $u$. Its table counts subsets by cardinality and the size of the union of paths from $u$. It combines child tables, allows the current vertex to be selected or omitted, and adds $u$ to the path union exactly for nonempty selections. If the combined child paths used $h$ vertices, the full union has $h+d(u)$ vertices. A set is counted once for each common ancestor, supplying the numerator. The computation uses a common denominator $\operatorname{lcm}(1,\ldots,n)$. All divisions in this part are exact. Descending triangular inversion recovers every $E_m$.

For each orientation the size-$j$ root table sums to $\binom{134}{j}$. The hook vectors are compared before either is matched to the saved expectation table. Direct subset enumeration on 16 small rootings tests the aggregation itself. The mass $\sum m E_m=134$ and the mean number of records $\sum E_m=1039/35$ supply independent checks.

## Checking the whole family symbolically

[identity.py](verification/identity.py) uses a sparse polynomial ring over the integers, with a different variable for each of the two polynomial values of all five input forests. It lists the six permutations explicitly. Direct expansion of the two trees before and after the join gives the claimed factorization, without invoking the determinant identity. In the general array of the corollary the seed difference is
$$
 x^4 y^4(P_C-P_E)(a_2-a_1)(a_3-a_1)(a_3-a_2).
$$
The script then specializes the five inputs with $P_K$ and $P_J$ still symbolic. It checks the unintegrated formula in both cases and uses rational beta integrals to check each resulting coefficient. This checks algebra, without formalizing the probabilistic argument.

## Adversarial checks on the proof

- The second input forest in the first row has two components. Its entries are flattened when forming a branch. Adding a parent there changes both the size and the identities.
- Every cell is used once for each parity. In the second elementary symmetric function, the complement of a permutation's cells consists exactly of the other two permutations of its parity. Neither assertion needs distinct cell values.
- The sign in (4) is checked by expanding both $P$-polynomials in two variables in [verify.py](verification/verify.py). The seed trees of order 67 have **unequal** expectations. Dropping the joining edge construction would therefore give a false counterexample.
- Joining the roots switches the other half to depth two. The difference in the descendant term is $-p\Delta D_U$. At $x=pz$ the factor $(x+y-1)^4$ contributes $p^4(z-1)^4$. Division by $p$ in (1) leaves $p^8$ and no endpoint singularity.
- The nonzero polynomial $\Delta P_W$ certifies nonisomorphism independently of whether percolation polynomials are complete invariants. No converse theorem is required.
- Taking $K$ empty or disconnected leaves each final tree connected. The general formula follows algebraically. Five additional nonempty choices of $K$ check the seed identity at final orders 152, 170 and 188. Three choices in the second construction test the shifted polynomial gap at orders 164, 176 and 206. The full vectors at order 164 agree as well.
- The direct small-tree enumeration compares both the root law and the full expected counts for all labelings. The distinct forests in Remark 6.10 agree, but adjoining a root to both makes their vectors different. These controls reject two common misreadings of the target.

## A check against stronger conjectures

For a set $S$ of up to three chosen vertices the probability that all are records can be computed without the component recursions. The largest label in their path union must be at a chosen vertex $v$ with no other chosen descendant. Conversely, fixing this maximum at such a $v$ leaves a uniform relative order on the other chosen paths. Thus the probability is the sum of the probabilities for $S\setminus\{v\}$ over those choices, divided by the union size. The empty-set probability is one. Summing over size-$j$ subsets gives $\mathbb E\binom Rj$, where $R$ counts records.

For roots 0 and 67 these moments agree at $j=1,2$ and differ at $j=3$ by $-1/360360$. The total number of components equals $R$, so this pair is distinguished by each of the two stronger distributional tests. Only Conjecture 6.9 is refuted here.

Three corrupted copies were tested separately. The audit rejected a change of the second root from 67 to 68, a change of the parent of vertex 5 from 3 to 1, and a change of the numerator of $E_1$ from 1831 to 1832. None of these changes was made to the packaged files.

## Exploratory defects and resolutions

An early enumeration prototype duplicated the order-two tree and ran into its imposed memory ceiling. Correcting the range of possible first-branch sizes restored the counts. A separate experimental lookup compared a scaled key to an unscaled value. That mismatch was corrected before using its output. A candidate from a finite-field comparison failed over the rationals and was discarded. None of these exploratory searches or any assertion of exhaustive coverage above order 7 is needed for the proof. Only the exact certificates here support the counterexample.

## Reproduction

The checks use Python 3.13.5, standard library only, one process at a time, no random choices. The ordinary and optimized runs produced identical receipts under isolated Python processes. Run from this directory with or without Python optimization.

```sh
python3 verification/verify.py
python3 verification/audit.py
python3 verification/identity.py
```

[Execution receipt](verification/receipt.txt). The proof and all three programs are independent of network access. The [screening note](SCREENING.md) records the primary-source digests and limits of the literature check.
