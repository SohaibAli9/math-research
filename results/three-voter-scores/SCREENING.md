# Screening note, 14 December 2026 UTC

## Target and scope

Alexander Karpov and Daniel Karabekyan, [A Proof of the Kelly-Qi Conjecture on the Range of Borda's Rule](https://arxiv.org/abs/2612.15764v1), submitted 9 December 2026. Section 10, [p. 17, Conjecture 1](https://arxiv.org/pdf/2612.15764v1#page=17), verbatim primary statement

> Every tournament score sequence is the score sequence of the majority tournament of a unit profile.

The source is [arXiv TeX](https://arxiv.org/e-print/2612.15764v1), file `kq_borda_range.tex`, lines 572 to 574, label `conj:3vats`. The complete text including the equivalent formulation can be inspected with

```sh
tar -xOzf /root/data/math-research/three-voter-scores/e-print kq_borda_range.tex | sed -n '572,574p'
```

I retrieved the abstract, PDF and source via the unversioned endpoints and checked the v1 watermark. The PDF SHA-256 is `cb53f38808fddf1ee3a11e21a99b67879d7a85cd4e3c0d11c361eec0f44731ad` and the archive SHA-256 is `d4709fef630be0356ab580a7e55f3acc738fdd2aacdffda4435b9fe9d0487223`.

Section 1.2 (TeX line 53) uses a finite set of m ≥ 2 alternatives, and each ballot is a bijection from that set to {1,...,m}, with m best. Section 10 (lines 564 to 570) requires three such ballots with a 2 to 1 split on every distinct pair. Score sequences list the outdegrees in ascending order with repeats. By equation (3), a unit profile giving outdegrees d has one-based Borda totals m+2+d, entry by entry. Weak orders occur at the output. The target prescribes neither a tournament nor a particular ballot.

## Bounded prior-art check

Searched for the arXiv identifier, the quoted assertion, author names with tournament scores and three voters, binary permutation X-rays, extremal Skolem sets, and indexed Mathlib/GitHub results. [Is it solved?](https://isitsolved.com/posed) lists the conjectures from the source. I found no resolution of Conjecture 1 in these searches. Search indexing and recent or unpublished work limit this conclusion.

* [BMPS, Proposition 4 and Conjecture 5](https://arxiv.org/abs/math/0506334) concern binary antidiagonal sums. Karpov and Karabekyan, Proposition 2 and Conjecture 2, give the stronger variant with a ballot ranking low outdegrees first. With one-based indices it requires the distinct sums j + π(j) to equal the set of d_i + i + 1. A failure of this restriction alone would leave Conjecture 1 open.
* [Nordh](https://arxiv.org/abs/1707.03928) treats the extremal Skolem connection. [Davis and Schroeder](https://arxiv.org/abs/2606.21532), Section 4.3, Table 2, report evidence through order 13 including the binary case. [Li, Liu and Yao](https://arxiv.org/abs/2608.01442), Theorem 1.7, give a doubly stochastic relaxation. [xRayLean](https://reservoir.lean-lang.org/%40JD-Jones-ASES/xRayLean) lists special families. These provide useful comparisons for any partial results.
* A subsequent check of [Nordh, Perfect Skolem sets, p. 4](https://gustavnordh.com/perfskolfinal.pdf#page=4) found a more extensive already published finite check of Conjecture 8, including all sets of size at most 20. This includes the extremal sets here. Indeed the numbers \(d_i+i\) for **one-based** \(i\) are strictly increasing, total \(m^2\), and have prefix sums at least \(k^2\). They therefore satisfy the density inequalities and have an even number of even terms by the total's parity. The equivalence with binary X-rays is explicit in [Nordh, Proposition 4](https://arxiv.org/abs/1707.03928). Computations at these orders reproduce known evidence. No priority claim is made for larger orders.
* The 12 December [report about the fractional result](https://theprimary.com/science/2026-12-12/grid-shadows-match-tournament-scores-when-diagonal-counts-stay-binary) distinguishes the discrete question. [Hou, Hu and Wang](https://arxiv.org/abs/2612.18393) treat prescribed displacements modulo an integer. Their group arithmetic can wrap outside the required ballot ranks. The December search was repeated for the exact conjecture title, author names, unit profiles, arXiv identifier, GitHub and MathOverflow. It yielded no full solution of the target.
* [Chindelevitch and Harutyunyan](https://arxiv.org/abs/2607.26690) treat prescribed tournaments. Nonrepresentability of one orientation does not exclude other orientations with the same scores. [OEIS A000571](https://oeis.org/A000571) gives independent counts for the finite check.

## Stakes and plan

An affirmative result would give exact scores, and hence Copeland rankings for all odd electorates of size at least three, with three voters. A complete answer needs a proof at every size or one Landau sequence with a certified impossibility for all unit profiles. Families and finite checks are partial.

First implement a deterministic, direct pairwise verifier with negative controls. Then enumerate Landau sequences, try exact matching for the stronger X-ray witnesses, and test structured cases through 20. Explore the weaker antichain formulation, score transfers, insertion, tight cuts and constructions that leave the first ballot free. Audit all claims separately.

## Check on the transitive-partition approach

[Guiduli, Gyárfás, Thomassé and Weidl (1998)](https://www.sciencedirect.com/science/article/pii/S0095895697918062) give a score-preserving realization with the even and odd vertices separately transitive. The [later partition literature](https://onlinelibrary.wiley.com/doi/pdf/10.1002/jgt.20438) also studies these internal restrictions. A common order on all edges between the classes is an extra condition. With two classes this is exactly an acyclic dicolouring, in the terminology of [Bang-Jensen, Picasarri-Arrieta and Yeo](https://arxiv.org/abs/2511.20246). The distinction matters because the positive partition theorem alone does not provide three votes with no unanimities. Searches combining score sequences with acyclic dicolourings, Ferrers matrices, transitive partitions and acyclic bipartite tournaments found no general solution of the target.

## Additional checks on 15 December 2026 UTC

I repeated the arXiv identifier, author names, unit-profile, displacement, extremal Skolem and binary X-ray searches. These searches still produced no general resolution. [Wu, Corollary 2.4](https://aixiv.online/pdf/2612.04430#page=3), a December manuscript hosted on AIXiv, treats two row-constrained sets of displacements with a tight budget. The input sets there are nonnegative in their own rows. This need not hold for arbitrary X-ray data. Its result has a special-case application to the stronger conjecture.

For the wider central interval, the support bound on minimal zero-sum multisets uses an idea from work on common subset sums, including [Jin, Section 1](https://people.engr.tamu.edu/j-chen3/courses/669/2024/reading/CeJin.pdf#page=5). [Szemerédi and Vu, Theorem 1.1](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n1-p01.pdf#page=2) give an arithmetic progression in subset sums. The stronger homogeneous version of [Conlon, Fox and Pham, Theorem 1.9](https://arxiv.org/pdf/2104.14766#page=8) directly gives the divisibility needed here. I make no priority claim for the support lemma or integer Carathéodory bound. Searches on score sequences with short ranges, permutation displacements, and unit majority profiles did not reveal the block construction for the present question.

Searches for the bounded-slack formulation, opposite prescribed ballots, two score levels, two contiguous intervals of occupied diagonals, and inserted zero deviations returned no general solution. The [xRayLean mathematical note](https://raw.githubusercontent.com/JD-Jones-ASES/x-ray-lean/main/PROOF.md) is particularly relevant to the elementary operations on pairs of ranks. Its deviation bounds and its extension adding outer deviations of magnitude two do not directly yield the two unbounded staircases here. The simpler operation adding deviations of magnitude one in the boundary construction is proved explicitly.
