# Audit of the record-distribution results

**Status.** Partial results only. The proofs received a self-audit
and the main calculations have independent implementations or smaller
cross-checks. There was no separate human referee, independent agent
review or proof-assistant verification. The higher-order calculations
use exact arithmetic and rely on the indicated software.

## Scope and input

* The statements and finite bounds were checked against Section 6 and
  Section 8(a) of the v1 source recorded in [SCREENING.md](SCREENING.md).
  The source uses strict ancestors, maximum labels, unordered rooted
  forests, all bijections of vertices to labels, and ordinary integer
  partitions of the block sizes after commutation.
* $R_F$ is normalized by $n!$. $Q_F$ is the probability generating
  function. All bijections count even for trees with automorphisms. Its degree fixes the order.
  Its least exponent gives the number of components. The empty forest
  has polynomial 1 and cannot collide with a nonempty forest.
* A collision of the $Q$ polynomials would not by itself disprove 6.8.
  The paper's reduction to trees is used for $R$ only. The independent
  factor-matrix test handles multiplicities for $Q$.
* A branch at a vertex consists of a child and all of its descendants.
  Height counts vertices. An exterior means the same side forests and
  the same sequence of new roots on both sides. A replacement statement
  has only one differing insertion site.
* The symbol $N_i$ in these proofs counts original descendant subtrees
  of size $i$. It does not denote a random number of bonsai blocks.
* The paper's reported exhaustive check of 6.13 through 28 vertices
  for trees and 27 for forests is larger in total order than our direct
  small-order check. Our extensions concern arbitrary component
  multiplicities, placements or branch counts and have no prescribed
  bound on total order. We do not claim a new exhaustive record for
  unrestricted total order.

## Reproduction

The directory [verification](verification) contains a standard-library
checker, C++17 programs and a [locked environment](verification/uv.lock).
Runs here used CPython 3.13.5, python-flint 0.9.0 with FLINT 3.6.0 and
GCC 14.2.0 on Debian. FLINT used one thread. The larger calculations were restricted to cores 5 and 6. The binaries and generated
lists were kept outside the repository in
`/root/data/math-research/bonsai-records/`.
The large factor replay used 366,668 KiB maximum resident memory.
The finite-field tree test used 278,660 KiB. No large input database
is needed. Every list can be regenerated from the code.

From the result directory use the [manual runner](verification/run.sh).
The short replay covers small inputs. The full command rebuilds
everything from an empty replay folder. An individual large run is
substantially faster to resume using its own checkpoints, but a fresh
audit should generate new ones. The full calculations were run by
stage, and the short command was also run end to end.

```bash
bash verification/run.sh quick
bash verification/run.sh full
```

### Direct labelings

[verify.py](verification/verify.py) independently builds all canonical
forest tuples, exhausts permutations, assigns every vertex to the
maximum label on its full root path, and counts the resulting positive
block sizes. For the threshold check it groups the surviving records
by every possible threshold rank, then expands the exact binomial
mixture to recover the full polynomial in $x,t$. The comparison
calculations use integral grafting and largest-label pruning. It
also checks the order-three star and path separately and treats the
empty forest as having one empty labeling.

```
PASS n=0..8 forests=486 (trees=200) labelings=12148326
PASS direct permutations = threshold polynomial = record counts
PASS direct bonsai partitions = power-sum pruning coefficients
```

### Polynomial enumeration and factor rank

[stream.cpp](verification/stream.cpp) visits a forest once by either
grafting a single tree or adjoining its smallest component to a nonempty
forest of no smaller trees. The first component of a nonsingleton
multiset has order at most half the forest order, which bounds the
lookup table. Its binary code is an opening bit, the sorted child
codes, and a closing bit. Factorial ratios in (18) are constructed by
integer multiplication before reduction. All unsigned intermediates
use the ring modulo $2^{64}$. The final coefficients count labelings,
are bounded by $20!$, and must sum to $n!$. The leading root factor
at the other end, $[t]n!Q_T=(n-1)!$, is checked too.

[factors.py](verification/factors.py) uses a separate pruning recurrence
for the small factor check. [stream_rank.py](verification/stream_rank.py)
compares all 1,205 outputs through order ten to the threshold checker.
Every factorization is multiplied back. Irreducibility relies on
FLINT integer factorization. The high factors use an identical
deterministic ordering for every tree. Their digests are used only to
certify distinctness. Equal factors give identical digests, so a
digest collision can cause a failed run but cannot certify two equal
pivots as distinct. The small columns are eliminated with exact
rational pivots, retaining dependence witnesses in case of failure.

```
PASS 141083 independent tree columns, arbitrary multiplicities
order=20 cumulative=20247374 low_rank=11843 eliminations=1 unresolved=0
PASS 20247374 distinct pivots after elimination through order 20
PASS full column rank, arbitrary multiplicities, checked 1205 small polynomials independently
order=20 family=208 high=20235527 low=11639 eliminations=0
PASS rank=20247166 after removing 208 family types and all possible family factors
```

The last two lines come from [mixed.py](verification/mixed.py). The
test discards every factor that can occur in an allowed unbounded
family. It does not infer a mixed-family result by separately
testing the two families. Factors of order 20 or below were computed
from a clean run with 25,000-row optional checkpoints. The second pass
validated the stream and checkpoint digest for each chunk and factored
every low-degree case again.

### Common stems and arbitrary placements

[stems.cpp](verification/stems.cpp) reads the stream, independently
rebuilds the top coefficients by products and grafts, and compares
them to the streamed integers. The bounds in (10) place each of the
six stored entries below $18!\binom{18}2$. The discriminants are
computed in signed 128-bit arithmetic. A floating square root is only
an initial guess, corrected on both sides by exact comparisons.
The modular quadratic check can reject but never certify equality.
[check_stems.py](verification/check_stems.py) solves all remaining
symbolic cases over the integers and checks each possible root.

```
PASS common stems candidates=48167 symbolic=547 eliminated={'full': 1983, 'mean': 46037, 'one': 147}
```

[placements.cpp](verification/placements.cpp) additionally allows
separate side forests at every ancestor. It cancels identical
components before the search. These move into the nearest common
side forest, so smaller residual pairs are still covered. The
unequal-depth sieve uses only necessary conditions. Its largest
denominator index is at most $19+19(18)^2/4=1558$, below the table
length 1600. Inverses are checked by multiplication. For the order-19
extension, $LD=A_F(m,m-1)\le m\,m!$ and $W\le m!$ by (10), so the
sum used to recover $W$ fits in an unsigned 64-bit word. Products
in the rational bounds are widened to 128 bits.

[check_placements.py](verification/check_placements.py) checks the first
nonzero endpoint coefficients, clearing their distinct denominators.
A nonzero numerator with all coefficients of one sign cannot have a
positive root. Likewise the partial-sum test uses summation by parts
against the strictly decreasing positive sequence $1/(z+i)$. Other
numerators are factored, retaining all positive integer roots.
The upper size guards in the final expansion are assertions that abort
on an unhandled candidate. They do not silently drop one. No guard was
triggered.

| Residual order | Input rows | Reached ancestor-size test | Placements | Full pairs |
|---|---:|---:|---:|---:|
| 2 through 18 | 770,769 | 7 | 1 | 4 |
| 19 | 1,701,248 | 54 | 4 | 272 |

[Cross-checks](verification/crosscheck.py) rebuilt the small sieve using
integer harmonic sums and all admissible orders in the proven range.
For each final pair they also evaluated $[t^3]n! Q$ by choosing two
proper prunings explicitly. If the first pruning is below the second,
its size is subtracted from the second subtree. This comparison uses
neither threshold integration nor the factorization library to compute
the two-pruning count.

```
PASS placement sieve m<= 11 tied disjoint pairs=40730 retained=132
PASS two-pruning check of [t^3] for 276 order-30 pairs
```

### Branch matrices

The independent preorder generator in
[small_orders.cpp](verification/small_orders.cpp) directly evaluates
the threshold recurrence in one field, using a fixed point. The order
counts use the recurrence obtained by logarithmic differentiation of
$T(z)=z\prod_{i\ge1}(1-z^i)^{-t_i}$, where $t_i$ counts order-$i$
rooted trees. The product lists multisets of root branches. Pairwise
distinct residues prove the generated trees are pairwise nonisomorphic.
Matching the recurrence count then proves exhaustiveness. A tie would
stop the test as inconclusive. The run passed all 55,469,206 trees
through order 21.

```
PASS order=21 residues=35221832
PASS rooted trees through 21, t=982451653 modulo 2^61-1
```

The polynomial-minor certificate [patterns.py](verification/patterns.py)
covers the cap nine without lattice reduction. Its modular sample is
used for selecting a square submatrix only. The degree bound comes
from the row degrees, so the exact consecutive evaluations determine
the determinant even if its actual degree drops. An independent
uniform rank calculation in [bounded.py](verification/bounded.py)
covers ten. Fractional field reductions are used only where their
denominators are units. At pole residues the cleared row is evaluated
by its surviving coefficient. The LLL calls use fixed seeds for the
projection choices. Each output transformation, inverse bound and
dimension is checked over exact fields.

```
PASS every stage K<=9 for all n>=22
PASS every stage K<=10 for all n>=22
PASS direct integration = pruning for 1205 trees and orders [17, 20, 22]
PASS Boolean differences of full logarithms = 36 connected columns
PASS 2408 specialized Boolean differences through branch order 10
```

The Boolean tests reconstruct collapsed forests for every subset
of internal vertices, compute their logarithms directly, and take
alternating sums. The first 36 columns through order six were checked
as full polynomials. Two exact substitutions were also checked for
each of the 1,204 nontrivial types through order ten. This exercises
the pattern recursion without assuming the coefficient calculation
used to form the matrix.

### Size eleven

The [extension](verification/eleven.py) starts at total order 22.
Section 7 and the half-order argument of the four-level proof supply
the two-vertex stage. The third stage imposed exact integer bounds on
the nonzero modular kernels for orders 22 to 29. For orders 22 to 28
an additional check uses signatures of connected selections of up
to three internal vertices. Equal counts imply equal signatures.
The fixed seed only chooses how aggressively to filter. All equal
signatures are compared, and any common components are canceled
before solving the order equation. The resulting 637 candidates
all failed the exact endpoint condition. The remaining matrix stages
are needed from order 29 onward.

The uncompressed order-eleven experiment ran out of its assigned
address space. The replacement splits off small, exact integer
coefficients as residues in two fields, with the original support
preserved. It clears the recursion caches after each batch, and stores
the rows needed for one stage in a temporary binary file. The cut
on weight minus length is monotone under both product and grafting.
The storage changes are specific to this additional test. The
order-nine determinant and order-ten field tests remain separate.
The packaged order-eleven run took about 14 minutes and peaked at
705,104 KiB. Its final stage and the 22 to 28 check both passed.

```
PASS orders 22..28 bridge candidates={21: 85, 22: 551, 27: 1}
PASS K<=11 for all n>=22, using the K=10 and replacement checks
```

## Written argument checks

* **Two leaves.** The orthogonal polynomial norm includes the factor
  $a+2k$ after inversion. The first and last squares have disjoint
  real zero sets. Equal arms give an empty second list of roots.
  The independent check compared (16) at $n+1$ distinct inputs for
  each of 308 trees through order 16.
* **Three levels.** The log of the conditional generating function is
  taken before the integration. The argument compares the first
  differing coefficient, which is why integration is permitted at that
  step. There is one conjugate pair of zeros per sine interval and a
  summable uniform bound for all orders at least two. The deformed
  contour stays in the upper half-plane and the logarithm encounters
  no branch cut. Only one or two new ancestors are claimed. Exact
  coefficients vanish at $(a,r)=(7,4)$ and $(26,5)$, preventing a
  blanket extension. Direct examples with fourth and fifth differences
  still have unequal full polynomials there.
* **Four levels.** For a three-block coefficient the nested pruning has
  one order and the incomparable pair has two. When sizes agree the
  corresponding actual pair occurs once. The proof explicitly handles
  $2J=n$ and allows a deeper competing tree. The step forcing a height
  bound uses the strictly decreasing secant slope in (2) of
  [FOUR_LEVELS.md](FOUR_LEVELS.md). Repeated children are counted as
  vertex selections. The four-block check rederived the signs and
  weights by integration, then eliminated possible supports directly
  from equality of unordered monomials.
* **Eventual result.** The order becomes a transcendental parameter
  only under the assumption of unbounded exceptional orders or in a
  prime quotient avoiding every polynomial in that parameter. Fixed
  multiplicities are handled separately. Equality at the chosen
  complex point is used only via an injective embedding. Larger
  variables are chosen so their factors stay nonzero. An interior
  simple zero is avoided by a contour deformation, while the
  distinguished endpoint remains on the contour. The high derivative
  avoids a resonance exception for integer sums of exponents. The
  beta integral has both arguments in the right half-plane. Even if
  all diverging exponents coincide, the fixed remainder is still
  checked using the finite-exterior obstruction. The cutoff search
  is effective in principle and has not been run to produce a
  numerical cutoff for arbitrary $K$.

```
PASS signs a=1,2 r=2..100 and zeros (7,4),(26,5)
PASS star-forest powers m<= 16 cases=1828 pairs=13918 last first difference=3
PASS first differences r=4,5 with a shared path and both vanishing controls
PASS three-block coefficients on all 3047 trees through 11
PASS four-block identities for 640 choices through k=12
PASS direct monomial elimination for 1224 choices through k=50
```

## Defects and limits recorded during the search

* A repeated leading factor first appeared at order 16. The original
  distinct-pivot shortcut failed there. Exact low-degree elimination
  resolved the tie, and removing the infinite-family factors separately
  avoided an unjustified union of two independence claims.
* A pair of early computational jobs ended on a termination signal.
  No conclusion uses those incomplete runs. The factor test was
  restarted from scratch with checksummed chunks. The general
  placement test superseded the interrupted restricted padding search.
* The initial symbolic determinant implementation accumulated large
  polynomial intermediates. Exact integer interpolation made the order
  nine case reproducible with less memory. For larger orders, a modular
  loss of rank is treated as an unresolved case until the integer
  kernel bound or a separate check excludes it.
* A synthetic test tree had an unbalanced parenthesis in a hand-written
  path and failed parsing. It was corrected to construct the path by
  repeating its opening and closing parentheses. A sign error in an
  exploratory reversal of the top coefficient was caught on the
  order-30 candidates. The final test expands directly in $1-x$ and
  independent two-pruning counts verify all actual pairs.
* No inference of universal injectivity is made from the absence of
  small collisions. The finite computations concern the specified
  bounded component, branch and replacement problems only. A complete
  solution of either original conjecture still requires a general
  argument or a verified counterexample.

## Intermediate receipts

The deterministic lists below were generated from scratch. SHA-256
is for comparison of replays. The mathematical checks do not infer
equality of mathematical objects from equality of checksums.

| Contents | Rows | SHA-256 |
|---|---:|---|
| Common stems through 18 | 48,167 | `1819ac02ae1395f585c2a90c3a0a168ee0868c5eeb1bf2254fac18188e9e5cd9` |
| Arbitrary placements through 18 | 770,769 | `b586bbd633a3b3a8d18d3e8af44c72625c0b38c40e9313730f0413aac8eeca2c` |
| Arbitrary placements at 19 | 1,701,248 | `6844d074b6b9cb3b2d100463bf03f2250353a19a2ab75bc3d61db6555982b8df` |
| Combined placement list in increasing order of base size | 2,472,017 | `b429e2fbe79440189748b4ff2da57ec283c75f92756ff71190bddf094126e490` |

The factor pass ran for about 65 minutes here. The full placement list
was tested in the two disjoint size ranges above. The runner combines
them into a single invocation. The working lists and checkpoints can
be regenerated and are not needed to read the proofs.
