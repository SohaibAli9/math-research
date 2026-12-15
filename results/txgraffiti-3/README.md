# TxGraffiti Conjecture 3

**DISPROVED by prior work.** Screening closed on 2026-12-14 UTC. This note records an existing resolution. No new discovery or local verification is claimed.

## Statement and definitions

Davila, Brimkov and Pepper, [arXiv:2507.17780, Section 2.3, Conjecture 3, p. 5](https://arxiv.org/pdf/2507.17780#page=5), write (math typeset here)

> If $G$ is an $r$-regular graph $G$ with $r > 0$, then $i(G) \le \mu^*(G)$, and this bound is sharp.

The [Lean statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2507.17780/3.lean#L44-L49) quantifies over finite simple graphs and natural $r \ge 1$. It still carries an open tag. [FormalConjecturesUtil](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesUtil.lean) imports the following definitions through FormalConjecturesForMathlib.

- [indepDominationNumber](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Domination.lean#L97-L108) takes the infimum of the cardinalities of independent dominating vertex sets. Independence plus domination is equivalent to maximal independence since precisely undominated vertices can be added.
- [saturationNumber](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Saturation.lean#L39-L45) takes the infimum of the cardinalities of [edge matchings that admit no additional graph edge](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean#L30-L45). Both infima are attained for finite graphs.

## Decisive prior work

The [July 2026 counterexample note, Sections 2 to 5](https://github.com/djma/TxGraffiti-conjecture3-counterexample/blob/main/counterexample_note.md) gives a connected simple cubic graph on 50 vertices with $i(G)=16$ and $\mu^*(G)=15$. Its 15 literal pairs form a maximal matching because the other 20 vertices are independent clause vertices. Each matching edge can cover at most five of the 75 edges, so 15 is optimal. The note supplies an independent dominating set of size 16 and reports an exhaustive lower bound including mixed clause and literal sets.

[Koyar Afrasyab, arXiv:2609.10783, Theorem 1 and Sections 2 to 7](https://arxiv.org/pdf/2609.10783), proves that even ordinary domination requires 16 vertices on the same graph. Thus $i(G)\ge\gamma(G)=16>15=\mu^*(G)$. One graph refutes the full universal statement. The order-minimality claim for ordinary domination does not transfer to independent domination.

[Left to Solve](https://lefttosolve.com/p/Arxiv.2507.17780.tx_graffiti_conjecture_3) also records a Lean refutation of the specified statement. Targeted searches included [Palomar](https://palomar-registry.org/) and [certXiv](https://certxiv.org/). The conclusion rests on the explicit counterexample and the arXiv theorem. No Lean build or certificate replay was run here.

The prior-art stop condition applies. The planned matching-core search and proof attempt were cancelled before implementation.
