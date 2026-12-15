# Screening, 2026-12-15 UTC

## Target and source

Baojun Li, Timur Nasybullov, Xueqi Yan, [The orbit series tree as an invariant of quandles](https://arxiv.org/abs/2612.03141v1), submitted 2026-12-02, [PDF](https://arxiv.org/pdf/2612.03141v1), pp. 2 and 19, Conjecture 1. The [v1 TeX source](https://arxiv.org/e-print/2612.03141v1) gives the following statement twice, at lines 74 and 778 of `QuandlesWithXueqi.tex`.

> A finite quandle $Q$ from $t\mathcal{OS}$ is recognizable by its orbit series tree in $t\mathcal{OS}$ if and only if $Q\simeq T_n$ or $Q\simeq T_{m,n}$ for appropriate $m,n\in \mathbb{N}$.

The [exact definition excerpts](/root/data/math-research/quandle-ost/definitions-v1.tex) were extracted directly from the [downloaded TeX](/root/data/math-research/quandle-ost/QuandlesWithXueqi.tex). The authors use left translations. The following is a mathematical digest with precise line references.

* Section 2.1, lines 81 to 86. On a finite nonempty set $Q$, let $L_a(b)=a\triangleright b$. Each $L_a$ is bijective, $L_a(a)=a$, and $L_aL_b=L_{L_a(b)}L_a$. In right notation $b*a=L_a(b)$, so $(x*y)*z=(x*z)*(y*z)$.
* Examples 1 and 2, lines 89 to 104. $T_n$ has every $L_a=1$. In $T_{m,n}$ the two parts are disjoint cyclic sets of positive sizes $m,n$. A row fixes its own part pointwise and adds one modulo the size of the other part on that part. $T_{1,1}=T_2$.
* Section 2.2, lines 120 to 126, 151 and 173 to 186. $\operatorname{Inn}(S)=\langle L_a|_S:a\in S\rangle$. Starting at $Q_0=Q$, independently take $x_i\in Q_i$ and put $Q_{i+1}=\operatorname{Inn}(Q_i)x_i$. The condition defining $t\mathcal{OS}$ is $\forall$ series $\exists k$ with $|Q_k|=1$. The subscript $n$ bounds the number of steps uniformly by $n$.
* Section 2.4, lines 239 to 255. Vertices are all subquandles reached this way, rooted at $Q$. Edges go from $S$ to each of its distinct proper inner orbits, with loops removed. Compare rooted trees up to isomorphism, disregarding labels and sibling order but retaining repetitions. A connected subquandle gives a leaf whatever its order. In $t\mathcal{OS}$ each leaf is a singleton.
* Section 6, line 646. For every $P\in t\mathcal{OS}$, $\Gamma(P)\cong\Gamma(Q)$ must imply $P\cong Q$. This quantifies even over potentially infinite $P$, but a finite tree in this class has exactly one leaf per element. The paper treats nonempty quandles throughout, as required by its leaf identification and order-one base case.

To reproduce the verbatim definitions from the v1 source archive, run the following in a data directory outside the repository.

```bash
tar -xOf source-v1.tar.gz QuandlesWithXueqi.tex | sed -n '81,86p;89,104p;120,126p;151p;173,186p;239,255p;646p;778,779p' > definitions-v1.tex
```

SHA-256 receipts for the primary source

* v1 archive `042d8ddbc8700fc87e32d93f7bb1350fa7112f1b2992060684e3db87fc2deab6`
* main TeX `9ef0afaf537acca5eda77d3177ec0339dcff328c3f83954137189eb6c934fa6c`
* definition extracts `077ffac88ce3907e1ba9f792dc7842f0d6a68596680f1badaae60ba4151017f9`
* PDF `f83a0d38eae64c70803581e5a515db77606097b3f509f7ec6318b5d3a4a8bc86`

## Bounded prior-art check

The arXiv submission history showed v1. Searches for the title, identifier, author names with recognition, "orbit series tree", "recognizability", "trivializing orbit series", and "nilpotent quandles" included arXiv, web-indexed Zenodo, aiXiv, GitHub, MathOverflow and Mathlib. These searches can miss recent and unindexed work.

* Li, Nasybullov and Yan already prove the two positive cases (Proposition 3), the converse through height two (Theorem 4), and report a census through eight. Their Theorem 1 imposes regularity and prime support constraints on each root branch. Theorem 3 uses a group action with chosen generators.
* Bonatto, Crans, Nasybullov and Whitney, [Quandles with orbit series conditions](https://arxiv.org/abs/2004.10227), supply the background on reductivity. The finite nilpotence implication is also stated as Lemma 2 in the target.
* Tomás Correia, [Orbit series tree recognition through order 15 in the trivializing quandle class](https://doi.org/10.5281/zenodo.24970558), 2026-12-08, Theorems 1 and 2. I read the [PDF](https://zenodo.org/records/24970558). It claims 275 pairs covering all realizable trees of height at least three through order 15. It also gives an infinite family with one $(r,m)$ branch and a star of size $s$, $m\mid r,s$, using a wrap-around shift, plus two obstructions. It credits an order-six pair to Alexander Stephen Donahue. The [aiXiv problem index](https://aixiv.online/problems/li-nasybullov-yan-conjecture-on-orbit-series-tree-recognition) lists partial progress. The aiXiv identifier 2612.03126 is distinct from the original arXiv identifier.
* The [Vojtěchovský and Yang catalogue](https://www.cs.du.edu/~petr/libraries_of_algebraic_structures.html) and [OEIS A181769](https://oeis.org/A181769) give data on small orders. [Mathlib's quandle module](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Algebra/Quandle.html) covers algebraic definitions. I found no general solution in this search.

## Decision and plan before solver construction

The unresolved part is whether a realizable tree of height at least three can ever determine a unique quandle in the class. Resolving this would classify every singleton fiber of the invariant without requiring the classification of every realizable tree. A disproof needs one such tree with a uniqueness proof. A proof needs two nonisomorphic realizations for each such tree, including arbitrary orders, heights and multiplicities. Extending an order bound or proving a restricted construction alone is partial.

First build a deterministic table and rooted-tree verifier with negative controls and check the paper's examples. Then replay small cases and investigate larger structured candidates, testing isomorphism independently of tree equality. On the structural side, analyze nilpotent actions, Sylow components and changes of cross-orbit actions preserving the restrictions on each orbit. Look for an intrinsic invariant that distinguishes the resulting tables or, failing that, a rigidity argument in an exceptional case.
