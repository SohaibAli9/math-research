# Screening, 2026-12-14 UTC

D. MacHale, questions 20.51 and 20.52, in Khukhro and Mazurov (eds.),
[The Kourovka Notebook, no. 21, v50](https://arxiv.org/abs/1401.0300v50),
pp. 164 and 165 (original questions from issue 20). As supplied in the brief, the
questions in mathematical notation are

* 20.51. Is it true that for every odd integer $t>3$ there exists a finite non-abelian group $G$ of odd order with exactly $t$ conjugacy classes?
* 20.52. Is it true that for every integer $m>0$ there exists a finite non-abelian group $G(m)$ of odd order such that $|G(m)|-k(G(m))=16m$?

Here $k$ counts the conjugacy classes. The preceding sentence in 20.52 gives
Burnside's necessary divisibility by 16. The exact Lean targets are
[20_51.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_51.lean)
(blob 1b25dc82724c7cfe9b238fb20c1be5ee07af74c2) and
[20_52.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_52.lean)
(blob 3b372d14798747d5b5d7b949149393f11923604d).
The names are `kourovka_20_51` and `kourovka_20_52`. Both universal claims
are marked open. Each requires actual noncommuting elements.

## Bounded public search

* [Buckley and MacHale, 2013](https://archive.maths.nuim.ie/staff/sbuckley/Papers/bm_def.pdf),
  Problems 5 and 7. The powers-of-two reduction and the sufficient prime pair
  construction are old. The latter is a stronger question.
* [A. Ferudun, 27 October 2026](https://eulersolve.org/papers/kou-20-52/),
  [DOI](https://doi.org/10.5281/zenodo.23685552), unrefereed. Reports
  $v_2(m)\le120$ except 14, 34, 64. Section 5 excludes families for 14.
  Kogaion's [20.52](https://kogaion-lab.com/p/kourovka-20-52-machale-order-minus-classes/)
  and [20.51](https://kogaion-lab.com/p/kourovka-20-51-machale-odd-order-class-number/)
  pages are parked. They credit the finite deficiency search to Ferudun.
* Palomar, version 1 of [2026-11-27-000085](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000085-v1.json)
  and [2026-12-08-000062](https://data.palomar-registry.org/entries/PALOMAR-2026-12-08-000062-v1.json).
  The former covers zero and odd valuations, the latter valuations $3^r-1$.
  No 20.51 match in the registry search by Kourovka number.
* [aiXiv's 20.51 index](https://aixiv.online/problems/machales-problem-on-odd-class-numbers-of-odd-order-groups)
  reports [finite evidence through 100,000,001](https://aixiv.online/abs/2612.02283),
  an obstruction to bounded complements, and [density and prime results](https://aixiv.online/abs/2612.02666).
  These are records of authors' claims, not independently rechecked here.
* Searched arXiv, MathOverflow, OEIS and Mathlib under the question numbers,
  conjugate deficiency, odd order and class numbers. Related results include
  [Hirsch's congruence discussed on MathOverflow](https://mathoverflow.net/questions/77517/the-number-of-conjugacy-classes-and-the-order-of-the-group),
  [A003061](https://oeis.org/A003061) and [Mathlib's class equation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/ClassEquation.html).
  No full answer found in this bounded check. This does not certify priority.

## Decision and plan

20.52 tests sufficiency of Burnside divisibility. A single impossible $m$
would settle it negatively. For a positive answer one needs all powers of two
by direct products with cyclic groups of odd order. For 20.51 the analogous
sufficient and necessary list is 9 together with all primes greater than 3.
A finite sweep or a family obstruction alone does not answer either question.

First write a standalone exact verifier of small constructed groups, class
counts and arithmetic. Then examine $m=2^{14}$ using structural restrictions
on group orders and character or orbit counts, and investigate constructions
beyond cyclic Frobenius complements for both targets. Check all claims against
their full quantifiers. Stay on research and keep results local.

## Follow-up searches after the proofs

A second search for the specific difference 262144, the multiplier 16384,
a universal eventual spectrum of prime-power groups and cofinite class
counts found no matching resolution. Related work includes
[Beyer de Ryke on the different problem 21.88](https://arxiv.org/abs/2608.03003)
and [Rossmann on unipotent groups and point counts](https://arxiv.org/abs/2208.04646).
The latter concerns the complexity of counting orbits over varying fields.
The constructions here prescribe a single class count at a fixed field.
The bounds in the supplied drafts are our arguments. No conclusiveness
or priority is inferred from results missing in the searches.

A final targeted check on 15 December 2026 UTC again found the
[open project listing](https://lefttosolve.com/programs/Kourovka%20Notebook),
the [partial 20.52 preprint](https://eulersolve.org/papers/kou-20-52/)
and [partial 20.51 results](https://aixiv.online/problems/machales-problem-on-odd-class-numbers-of-odd-order-groups).
The specific 20.52 multiplier and difference were included in these
searches. This remains a bounded literature screen. The project labels
do not validate the research draft.

The later checks also consulted
[O'Brien and Voll](https://arxiv.org/abs/1203.3050) on class and
character enumeration for $p$-groups of small nilpotency class,
and the two generated [20.51](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Kourovka/%C2%AB20_51%C2%BB/)
and [20.52](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Kourovka/%C2%AB20_52%C2%BB/)
declaration pages. Both universal claims were labeled research open
in the checked sources. [Correia's 8 December record](https://zenodo.org/records/24958659)
also distinguishes a positive lower proportion of prime targets from
the universal question. The internal checks here test the new
arguments only. No fresh external review or claim of priority is implied.
