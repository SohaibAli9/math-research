# Screening | Lillo and Rosas, Conjectures 6.13 and 6.8

Initial check on 2026-12-14 UTC. Adrián Lillo and Mercedes Rosas,
[Record partitions determine rooted forests: a Hopf-algebraic approach](https://arxiv.org/abs/2612.18870v1),
submitted 2026-12-11. Checked the local v1 TeX, SHA-256
`3dac173d026f115c4805556ea7f41379847e6521aefcf39b514d40672ca01c97`,
lines 265 to 277, 1320 to 1511 and 1764 to 1780.

## Exact questions

Conjecture 6.13, line 1506

> The distribution of the number of records of a uniformly random labeling, that is, the polynomial $\sum_Lt^{\mathrm{rec}(L)}$, determines a rooted forest up to isomorphism.

Conjecture 6.8, line 1438

> The commutative record symmetric function is a complete invariant of rooted forests.

A forest may be empty. Roots are records and a nonroot must strictly
exceed **all** its ancestors. Each bijection of vertices to $[n]$ counts.
The components left by cutting immediately above nonroot records are the
bonsai trees. Their sizes in decreasing order give the integer partition
$\lambda(L)$. The invariant in 6.8 is $R_F=\mathbb E\,p_{\lambda(L)}$.
Its specialization $p_i=t$ gives the normalized polynomial $Q_F$.
The degree of $Q_F$ is $n$, since an increasing labeling exists. Equality
of normalized polynomials therefore forces equality of the unnormalized
ones. A collision of $Q$ alone would settle only 6.13. A proof for $Q$
would resolve both. In 6.8 alone a proof for trees suffices by Corollary
6.5. Theorem 6.4 gives irreducibility for $R_T$, which can be lost after
specialization.

## Bounded prior-art check

* The [paper, Section 8(a)](https://arxiv.org/pdf/2612.18870v1) and
  [authors' computation repository](https://github.com/adrianlillo/record_symmetric_function)
  describe two tests. The authors report checking $8\,991\,343\,381$
  trees through order 26 by cumulant hooks, hence also for 6.8. For
  6.13 they report $70\,082\,143\,979$ trees through order 28 and
  $70\,082\,143\,978$ nonempty forests through order 27 by threshold
  integration, evaluating modulo $2^{61}-1$ and comparing full polynomials
  for ties. The latter also gives a tree bound of 28 for 6.8 by
  specialization, hence a bound of 28 on each component by factorization.
  These are the authors' reported calculations. The integral idea is
  already in the paper.
* [Meir and Moon (1970)](https://doi.org/10.1017/S1446788700006698)
  study cutting down random trees. [Janson (2006)](https://doi.org/10.1002/rsa.20086)
  identifies the cutting law with records and studies its moments and
  limits. For an edge version one adjoins a common parent above the roots,
  with one edge for each vertex. Their results checked here do not give
  reconstruction from this law.
* [Lillo, Rosas and Trandafir](https://arxiv.org/abs/2510.12536) count
  records over labeled Cayley trees and forests. [Loehr and Warrington](https://arxiv.org/abs/2206.05392)
  prove a one-variable result for a rooted chromatic specialization.
  [Burghart](https://arxiv.org/abs/2302.08394), Definitions 1 to 3 and
  Remark 15, distinguishes other destruction-related generating functions.
  In particular the univariate counterexamples there concern a signed
  leaf-induced subtree enumerator.
* Searched the title, arXiv identifier, commutative record symmetric
  function, tree record polynomial, number of cuts distribution,
  reconstruction, tree isomorphism and counterexample. Site-restricted
  searches for records and rooted forests on OEIS and the Mathlib
  documentation gave no resolution. [A000081](https://oeis.org/A000081)
  is useful for enumeration checks. No independent resolution of either
  question was located in this bounded search. This is not a priority
  claim.

## Scope and initial plan

These questions ask how much of the already complete record-partition
invariant survives loss of block labels and even of block sizes. The
first test is an exact threshold recursion cross-checked against direct
permutations and the separate largest-label pruning recursion. Then
look for a rational dependence of irreducible-factor multiplicities of
tree polynomials. This tests forests with arbitrarily many components
from a bounded list. For connected trees look for identities after
grafting and integration. For 6.8 seek recoverable information about the
forest below the root, using all the block-size variables. Any restricted
family or finite search is only a partial result. A counterexample must
specify two nonisomorphic forests and verify exact coefficient equality.

## Follow-up check

A second search at the end of 2026-12-14 UTC combined the identifier,
title and conjecture numbers with counterexample, bounded branches,
height, reconstruction and random cutting. The
[public problem listing](https://isitsolved.com/posed) reproduced
the questions in its 14 December entries. I found no independent
resolution of either full conjecture or a prior treatment of the
specific height and branch results here. Indexing for a new preprint
can lag. No claim of publication priority is intended.
