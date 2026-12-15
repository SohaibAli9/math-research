# Screening, 2026-12-14 UTC

## Target and primary source

Adrián Lillo and Mercedes Rosas, *Record partitions determine rooted forests: a Hopf-algebraic approach*, [arXiv:2612.18870v1](https://arxiv.org/abs/2612.18870v1), submitted 11 December 2026, [Conjecture 6.9, p. 20](https://arxiv.org/pdf/2612.18870v1#page=20). The authors conjecture that the sequence “whose $m$-th term is the expected number of bonsai trees of order $m$ in a uniformly random labeling is a complete invariant of rooted trees.”

For the precise original text including all definitions, see the [local v1 TeX source](/root/data/math-research/bonsai-trees/paper.tex:263) and [conjecture](/root/data/math-research/bonsai-trees/paper.tex:1449) extracted from the [arXiv archive](https://arxiv.org/e-print/2612.18870v1). Read it verbatim with

```sh
sed -n '263p;268,269p;275,276p;1330p;1448,1450p' /root/data/math-research/bonsai-trees/paper.tex
```

[Section 2, p. 4](https://arxiv.org/pdf/2612.18870v1#page=4) fixes the following conventions. A tree is finite, connected, nonempty, acyclic, and has a designated root. Children have no order. An isomorphism preserves parents. A labeling is a bijection from the vertices to $\{1,\ldots,n\}$, with each of the $n!$ choices equally likely. The strict ancestors of a vertex $v$ are the other vertices of its path to the root. The authors' depth is $d(v)=1+\#\mathrm{ancestors}(v)$. At a record the label exceeds every strict ancestor's label. Delete the parent edge of every nonroot record, using records of the original labeling. The resulting connected components are bonsai trees. $N_m$ counts the components with exactly $m$ vertices, and we write $E_m(T)=\mathbb E[N_m]$. The assertion is
$$
  (\forall m\ge1,\ E_m(T)=E_m(U))\quad\Longrightarrow\quad T\cong U
$$
for arbitrary rooted trees. The reverse implication follows by transporting labelings.

The abstract page, PDF and TeX archive were retrieved from arXiv, with only v1 listed. PDF SHA-256 `5d3f59790b400f6c49d3b3852648cdfab4b0fb474caec47430d2f430854495fa`, source archive SHA-256 `b26d80d1aa63015d41c8a6dc0f782bfd79861a7a069ee5e24e32e8ea388cbcd6`.

## Bounded prior-art check

- Searches on the title, arXiv identifier, authors, “bonsai trees”, “record symmetric function”, “record partitions”, and “conjecture” returned the preprint and mirrors. Targeted searches of MathOverflow, OEIS and Mathlib documentation did not reveal a resolution. This is a bounded search, with limited indexing time since submission.
- [Sections 6 through 8 of the source](https://arxiv.org/pdf/2612.18870v1#page=20) distinguish the conjecture from the joint law (6.8) and the law of the total record count (6.13). Remark 6.10 gives a forest collision of order 10. Section 8(a) reports verification for all 8,991,343,381 rooted tree shapes of orders 1 through 26, via hook coefficients. The [authors' repository](https://github.com/adrianlillo/record_symmetric_function) and its [hook method](https://github.com/adrianlillo/record_symmetric_function/blob/main/hooks/METHOD.md) confirm the tested range. A query of the public repository found no issues or pull requests. The large enumeration is the authors' computation.
- Related work under different terms includes [Lillo, Rosas and Trandafir on record enumeration](https://arxiv.org/abs/2510.12536), [Eisenstat, Gordon and Redlich on expected rank polynomials](https://www.davideisenstat.com/cv/EisenstatGR08.pdf#page=7), and [Burghart on random destruction and percolation](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p37/pdf/). Keeping the entire root-cluster law as a function of the retention parameter gives substantially more information than integrating and summing over vertices. The bivariate completeness results do not settle the present question.

## Significance and boundary

An affirmative result would recover branching from first moments alone and imply 6.8 by the authors' reduction. A pair of nonisomorphic connected rooted trees matching every coordinate would disprove 6.9, without settling either neighboring conjecture. Finite tests, results for restricted families, or collisions only for forests or for selected coordinates are partial.

## Initial plan

First cross-check a conditional-label calculation on all permutations of every rooted tree through order 7, including path, star, and forest controls. Then study how grafting transforms the root-cluster polynomial and the terms from descendants, seeking exact cancellations. In parallel as a mathematical approach, study the top coefficients and their arithmetic constraints to test reconstruction.
