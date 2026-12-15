# Verification record and adversarial checks

Scope as of 2026-12-15 UTC. This is a self-audit plus a separate
implementation and an independent external data source. No independent
human review, fresh-agent review or formal kernel replay has been obtained.
The two proposed answers are a computer-assisted disproof of 20.52
and a computer-assisted proof of 20.51. Both are research drafts.
The verification package targets the `computational-audited` tier in the
rigorous-discovery workflow. A fresh-context review by a separate
researcher remains outstanding. Neither Lean statement has been
formally checked here.

## 20.52

### Logical audit

1. **Quantifiers.** The original universal statement is refuted by one
   positive natural input. Here $m=2^{14}$ and the excluded difference
   is $2^{18}$. Nonabelianity follows from a positive difference.
   We did not infer failure for every multiple of the same 2-adic valuation.
2. **Range.** The lower endpoint is strict, the upper endpoint inclusive.
   The first allowed order is 262149 and the last 442365. The divisibility
   by three is forced by character degrees, independently of any
   conjectured structure of $G$. No assumption of squarefreeness, trivial
   center, abelian derived subgroup or cyclic quotient is imposed on $G$.
3. **Normality.** The inequality for commuting probability has the
   direction needed for a section to rule out the parent. In the
   minimal-normal-subgroup argument the Sylow image in a quotient is Sylow.
   The elementary abelian module and the acting subgroup have distinct
   characteristics. An irreducible nontrivial constituent for a cyclic
   prime-order action has no fixed points off zero. An isolated prime is
   allowed to survive for a nonabelian Sylow when (1) permits it.
4. **Fixed points.** Quotients of cyclic order in (3) need not split.
   When extracting a fixed subgroup for a prime-index step, the program
   requires the prime to be coprime to the lower order. Else it allows
   every consistent odd fixed count. The class-function trace used in
   Section 5.1 counts characters fixed by the automorphism, without making
   an extension assumption on those characters.
5. **Module coverage.** The projective-line count uses oddness and
   coprimality. It handles scalar, two-line, irreducible and nonfaithful
   actions and cyclic Sylow subgroups of order $p^2$. The two kernels may
   agree, overlap, contain one another, or be all of the complement.
   Only equal summand sizes permit an exchange of the kernels.
6. **Recursion.** A recursive subproblem need not have
   $\gcd(k,|G|)=1$. This restriction occurs only at the outer isolated-prime
   test. The recursive spectrum overestimates possible counts. For example
   order 243 can retain 67 even though the Small Groups library does not
   realize it. The program checks only necessary conditions. It enumerates
   every divisor of the indicated gcd, including one. Quotients of
   composite index require the prime-index descent for every prime
   divisor, justified by cyclicity.
7. **Last orders.** For order 263169 the order-nine fixed counts are
   constrained by orbits of length nine as well as length three.
   For orders 263655 and 269325 both normal Sylow subgroups are used
   simultaneously. In the 31-cube case, even a nonabelian kernel is allowed
   and (5) covers noncyclic complements. In the two mixed cases,
   $O_s(G/B)=1$ uses that the preimage of a normal $s$-subgroup is an
   $s$-group. The action on a Frattini quotient is used only for a
   subgroup of coprime order. In the final order-15 quotient (3) is used
   on the full product but fixed-subgroup counting is applied only on the
   appropriate coprime factor.

### Defects challenged

* The implication $p\mid k(P)$ for $p$-groups is false, as is the claim
  that every central subgroup acts freely on classes. The Heisenberg
  group of order 27 catches both. The proof uses the weaker condition
  $Z_0\cap G'=1$.
* Eliminating an order because it is absent from a group library would
  be invalid. The proof uses no library classification, even at order 729.
* A naive independent enumeration restricted both the class number and
  the exponent of the abelianization at order 729. No group met those
  conditions, so it gave no positive test of the two-kernel calculation.
  The final GAP control removes the class-number filter for all nonabelian
  groups of this order with a cyclic quotient of order nine.
* Relying on Python `assert` for a research receipt would lose checks
  under `python -O`. Required equalities raise exceptions explicitly.

### Receipts

Debian x86-64, CPython 3.13.5, standard library only. Run these commands
from the package directory.

```text
$ python3 verification/verify.py
PASS 14 Cayley tables, conjugation orbits, commuting pairs and centers
PASS negative control, nonfree C3 action on C9 rejected
PASS 3 coprime action sums against full Cayley tables
PASS all 14 known exponents 0 through 13 survive the full sieve
PASS index-three obstructions for 14, 34, 64
PASS D=262144, 30037 orders, 1727 after action bounds, 8 residuals
PASS two-action residuals 263169, 263655, 269325
PASS residuals 266625, 268119, 299475
PASS mixed Sylow residuals 264627, 273375
PASS 20.52 finite sieve and residual arithmetic, m=16384 excluded by PROOF.md
```

The second Python program does not import the first. It computes
relations of pairs of class numbers and composes them by intermediate
class count. It counts moved classes in batches of $2r$ instead of
enumerating all fixed counts. For the arrow bound it checks only the
least dimension, since $(v+p^2-1)/(vp^2)$ decreases with $v$.

```text
$ python3 verification/replay.py
PASS independent relation calculation (30037, 1727, [263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475])
```

Additional optional check with GAP 4.14.0, SmallGrp 1.5.4. The GAP run
uses exactly the odd orders up to 1999 for which `SmallGroupsAvailable`
returns true on this installation, including all 504 groups of order 729.
A different installation can have different coverage. The packages were
extracted locally from Debian packages checked against the APT SHA-256
metadata. The JSON lines are generated locally, with no download required
by the scripts. A standard installed GAP can run the following.

```bash
gap -r -A -q -T -m 32m -o 450m -K 600m verification/crosscheck.g | python3 verification/crosscheck.py
```

```text
PASS 2230 small groups of 946 odd orders
PASS 453 nonnormal Sylow tests and 2617 normal small Sylow tests
PASS 338 coprime tests and 740 cyclic quotient triples
PASS 25137 actual pairs of kernels for order 729 after GAP prefilters
```

The Python sieve covers the necessary conditions. The separate GAP control
looks for false exclusions on actual groups. Neither code base proves the
group-theoretic lemmas merely by passing those tests.

## 20.51

### Matrix construction

The central coordinates may include redundancies. The annihilator count
only uses bilinearity. The extra scalar block $[u]$ uses an existing central
coordinate and adds exactly two noncentral coordinates. Killing one of
these really does leave the direct product with $C_3$ needed for (1).

At a nonzero homogenizing coordinate both signs are included. Prescribing
a vector for the slice $y=1$ also prescribes its negative for $y=-1$.
The deleted row is the sink row, the deleted column the source column,
and the rank loss on a vanishing determinant is exactly one. At $y=0$
the data-dependent edges disappear, so changing digits cannot disturb
the leading part. Products of 16 intervals in the proof refer to upper
and lower bounds on completions. No single-factor interval-filling claim
is used. The base-nine digits are realized by disjoint binary labels,
and the upper bounds on all three coin counts matter.

```text
$ python3 verification/check_matrices.py
PASS direct conjugation orbits, (order, classes) (729, 105) (45927, 1399)
PASS 270 high block sums, all switches for sizes 1 through 4
PASS 2880 homogeneous selector nullities and zero-slice independence
PASS interval overlap, finite prefix bounds and coin arithmetic
```

The direct checks use orbits generated by conjugation by explicit
generators. They do not iterate over any enormous groups in the theorem.
The finite tests supplement the scalable proof.

### Finite range

The stronger prime-pair claim for every odd target as printed in
Buckley and MacHale fails at 21. A first run on all odd inputs independently
encountered this obstruction. [Correia, Section 1](https://aixiv.online/abs/2612.02283)
already explains it for $t\equiv21\bmod30$. The finite proof uses the
prime-pair claim only for $t$ coprime to three, together with a separate
class count of nine and direct products. See [FINITE.md](FINITE.md).

### Large targets and cutoff arithmetic

The smaller cutoff in [LARGE.md](LARGE.md) uses a variable abelian kernel.
I checked the following possible failure modes separately.

* The symbols for binary inputs denote the interpolation grid. Actual
  parameters still range over the full field. At off-grid points and at $u=-1$, the
  polynomial has exactly one zero in $c$ independently of the table. The second nonzero slice is the negative of
  the first one.
* The coefficient edges homogenize to multiples of $y$. This is important
  because the program changes only those edges. No earlier class count
  is recomputed under an unjustified independence assumption.
* The size of an Eisenstein quotient follows from a determinant. The
  coprimality with 3 makes both nontrivial scalar differences invertible,
  even for a nonsquarefree order. The search for the norm uses a lower
  approximation for class numbers and an upper approximation for
  deficiencies. The two directions cannot be exchanged.
* I checked the intervals on either side of every change in the small
  binary tables. The tightest join of the class-count intervals is from 165 to 166.
  For the mixed-radix construction both the storage size and the range
  of diagonal nullities are counted. The cost of the ternary blocks is
  larger than their contribution to the latter range.
* An exploratory test used $9^N+15$ for a multiple of 16 at odd $N$.
  The input check rejected it, correctly. The endpoint tests now round
  to a multiple of 16. The compact construction checks $9^{199}+7$, with odd exponent.
* The stronger statement for general $p$ in CLASS_COUNTS.md uses the
  factor $p-1$ from all nonzero homogenizing slices. The numerical
  high-block tests include $p=2$ and seven odd primes. They only check
  the indicated identities, not the asymptotic quantifiers.

With `OUT` set to an outside-repository directory, run

```bash
python3 verification/check_ranges.py
g++ -std=c++20 -O3 -Wall -Wextra -Wconversion verification/recount.cpp -o "$OUT/recount"
python3 verification/selector.py "$OUT/recount"
```

The independent C++ enumeration takes as input the coefficient matrices
produced by interpolation, not the table of predicted ranks. The
interpolation block has size at most 64 here, so one 64-bit positive mask and
one negative mask suffice for each row over the three-element field.
The diagonal block is handled by counting its zero entries directly.
This replay checks each assignment, including the zero homogenizing slice.

```text
PASS size ranges, switches between regimes and norm estimates
PASS 163 constructed examples, including all odd residues and both cutoffs
PASS high-block rank sums and inequalities at eight primes
PASS literal selector check ((2, 1), (3, 1))
PASS all 177147 parameter assignments, size 91 class count target bits 457 residue 1
PASS all 177147 parameter assignments, size 91 class count target bits 457 residue 15
PASS all 177147 parameter assignments, size 103 class count target bits 524 residue 9
PASS all 59049 parameter assignments, size 105 class count target bits 527 residue 1
PASS all 177147 parameter assignments, size 120 class count target bits 587 residue 9
PASS all 531441 parameter assignments, size 175 class count target bits 790 residue 9
PASS all 531441 parameter assignments, size 180 class count target bits 974 residue 7
PASS all 177147 parameter assignments, size 120 defect target bits 631 residue 0
PASS all 177147 parameter assignments, size 120 defect target bits 632 residue 0
PASS all 531441 parameter assignments, size 169 defect target bits 819 residue 0
```

The ten full rank replays correspond respectively to $9^{144}$,
$9^{144}+14$, $9^{165}$, $9^{166}$, $9^{185}$, $9^{249}$,
$9^{307}-2$, $9^{199}+7$, $2^{631}$ and $2^{818}$.

### Finite-search controls

The initial check at 2,097,153 reached the next bitmap block but the first
target there is divisible by three. Expanded controls reach 2,097,257 and
4,200,017, and include populations 1,999, 2,000 and 2,001 around the
small-run changeover. They passed under the GCC undefined-behavior
sanitizer. The direct prime table and division implementation agreed with
the batched arithmetic progressions at every tested step. It independently
confirmed the limiting prime pair in the full run. The full-range test uses one C++ implementation.
Independent dense and trial-division controls cover selected smaller
ranges. There is no claim of an independently coded second exhaustive
run over all 3,333,333,333 inputs.

### Other exploratory searches

I initially tried three-module constructions at $2^{34}$ and $2^{64}$. For instance three modules with distinct kernels over $C_3^2$
give the necessary equation $10xyz-x-y-z=9\cdot2^{j+1}+7$. After fixing
$x$, this reduces to factoring
$(10xy-1)(10xz-1)=10x(9\cdot2^{j+1}+7+x)+1$.
Trials with this and more general three-module profiles and with
class-two 3-group rank distributions did not produce witnesses. These
were exploratory, including some bounded factorizations. The later
fiber-product approach did give positive witnesses at both exponents.
The proof of the negative answer uses only exponent 14.

### Comparing intermediate arithmetic

The separate implementation was compared on *every* order and every
class-number set, normal Sylow profile and cyclic lift visited by the main
sieve, not only on its final eight orders. A canonical decision line is
the order in decimal, a space, and one of `isolated p`, `Sylow p` or
`residual`, with the least failing prime substituted for `p`, then an
ASCII newline. Orders increase from 262149 in steps of six.

```text
$ python3 verification/compare.py
PASS 426 spectra, 2106 Sylow profiles, 8063 cyclic lifts
PASS every order, SHA256 2d50e080a23afe0074f4c8312154b2d38743faae9698f5f4bb9c60e3865164eb
```

### Environment and reading copy

The primary exclusion and its replay are deterministic. The new class-count
checks use fixed seeds to order valid choices. The Python core has no
external dependencies. The [project metadata](verification/pyproject.toml)
and [lockfile](verification/uv.lock) pin CPython 3.13.5 for reproduction
with uv 0.12.3. Optional PDF generation uses Pandoc 3.1.11.1 and the locked
Typst Python package 0.14.6. Source Markdown and executable code are
authoritative. The typeset reading copy shortens the reproduction
instructions in the finite-search and power-of-two sections. The Python
package reports Typst 0.14.2 as the PDF engine.

From the package root, with `OUT` set to an outside-repository directory,
the optional commands are

```bash
cd verification
export UV_PROJECT_ENVIRONMENT="$OUT/venv" RAYON_NUM_THREADS=1
uv run --frozen python verify.py
uv run --frozen --extra typeset python build_packet.py
```

## Further verification of 20.52

The result at exponent 14 is logically separate from the positive
classification. A certificate at a different exponent cannot affect
that exclusion. The cyclic direct product reduction only moves to odd
multiples. In particular we make no inference that $v_2(m)=14$ alone
prevents a witness. [LOW.md](LOW.md) supplies positive examples with
exactly that valuation.

### Relations and fiber products

The arithmetic search used signed matrix variants, norm representations
and data from [Ferudun](https://eulersolve.org/papers/kou-20-52/) to
suggest small complements. It included bounded and interrupted integer
factorizations. No inference of nonexistence comes from those searches.
GAP supplied power and conjugation relations and quotient vectors for the
resulting profiles. A naive search treating pairs of kernel class counts
as independent could use values from incompatible groups. The final
checker demands a single group and explicit simultaneous surjections.
It ignores the database index when building the multiplication table.
The 64 checked profiles include repeated groups with different quotients.

One can check the pivotal groups separately with
[check_fibers.py](verification/check_fibers.py). It builds the subgroup
of the direct product cut out by equality of the two quotient maps. It
finds generators and checks that their closure is exactly the desired
set. It computes the orbits of conjugation by those generators. The
group for 64 uses the literal action of the order-three matrix on
$(\mathbb Z/9)^2$ in addition to the power and conjugation data for the
complement. The group for 34 uses an index-three subgroup of a second
group of order 243. For reference, the two order-2187 groups are
SmallGroup indices 7537 and 2261 respectively.

```text
$ python3 verification/check_fibers.py
PASS j=34, literal orbits on 177147 and 59049 elements, k=779 and 873
PASS j=64, literal orbits on 177147 and 59049 elements, k=3371 and 1545
$ python3 verification/low_multipliers.py
PASS 24 odd primes below 101, plus exponents 16, 18, 20
PASS combined with PROOF.md, only m=16384 missing for 0<m<1654784
```

The group of order 27 with 11 classes is also a negative control for the
suggested universal divisibility of $p$-group class numbers by $p$.
The two large positive witnesses have 3-groups of order $3^{11}$ as
complements. Neither argument divides out the full center.

### Coverage and independent matrix ranks

```text
$ python3 verification/all_powers.py
PASS all 14 known exponents 0 through 13 survive the full sieve
PASS j=34, order=275330193309, k=452286365, deficiency=274877906944
PASS j=64, order=296008458030293579577, k=860552850940753721, deficiency=295147905179352825856
PASS 64 finite complements built and counted from relations
PASS 125 additional even-power witnesses from 16 through 278 (nonconsecutive)
PASS 29160 literal evaluations with signed rows and direct support counts
PASS signed chain certificates [184, 220, 230, 234, 244, 270, 274]
PASS 174 even-power certificates, all even j from 280 through 626
PASS 306 even exponents j=16 through 626, no gaps
```

The combined checker takes a disjoint union of three independently
described finite sets. It compares with the entire even range, so no
missing entry can be hidden by repeating another exponent. The odd
exponents and the eventual range require the written arguments. For
the separate interpolation check, compile `recount.cpp` as above and
run the following.

```text
$ python3 verification/powers.py "$OUT/recount"
PASS 174 even-power certificates, all even j from 280 through 626
PASS 30233088 assignments by literal matrix enumeration
```

For the seven shorter matrices the program checks the color calculation
by segment products and separately by a recurrence that appends a bit
of the support and remembers the set of descent colors. It does not
enumerate all field assignments to those larger matrices.

## Further verification of 20.51

The construction in CHAIN.md relies on an explicit pencil on 13 rays.
An early test passed a rectangular matrix to a routine written for square
matrices. This omitted the last column. The final test removes the known
zero columns and pads to a square where needed. At the exceptional ray
the quotient of the last nine columns by the row space has dimension
three, or six for the second pencil of BANDS.md. These two cases are
checked separately.

An early exploratory calculation of the small norm gaps split the floor
of a sum across the two summands. This can miss a carry and was rejected.
The final check marks the exact integer quotient of the complete norm
by six. An independent check reverses the order of the loops and uses
one position per odd integer. For the smaller endpoint, the extra construction matches a cyclic
quotient with a scalar Frobenius group. Its kernel is nonabelian when
$f>1$. The order of that kernel is $fq$, while its class count is
$f+(q-1)/f$. Using the class count in the group-order formula would
be invalid. At $9^{27}$ the verifier uses $f=11$ and $q=48\,595\,867$.
It checks the prime by trial division and checks both quotient indices.
The independent check of coefficient gaps sieves all odd integers
through $612\,000\,001$ instead of sieving candidate progressions.
The interval tests use exact rational
endpoints, including both formulas at a change of norm bound. Sampling
found the words, while the verified inequalities determine which
intervals they cover.

```text
$ python3 verification/chain.py
PASS all 13 projective points of the 8 by 9 pencil
PASS 38880 literal matrix evaluations, including redundant digits
PASS 50 intervals for class counts and 20 for deficiencies
PASS 1260 witnesses near endpoints and midpoints
$ python3 verification/bands.py
PASS 24 consecutive candidates in each residue contain a norm below 280000000
PASS combined coefficient gaps at most 480 in all eight progressions
PASS 34992 literal evaluations with both pencils and signed rows
PASS 37260 rows in seven overlapping intervals from 9^27 through 9^41
PASS 168 witnesses near endpoints and midpoints
PASS class count 58149737003040059690390169 (10, 4417817, 11, (48595867,), 331995158, 3485841742, 3, '6f3af08048')
```

The separate [check_bands.py](verification/check_bands.py) enumerates
annihilating linear functionals on the color vectors and counts their
common zeros by summing over supersets. It computes exact descent-set
weights by segment products and inclusion-exclusion. The main program
instead computes ranks by row reduction and enumerates binary supports.
The two agree on every pair of shifts, including the 14,276 extra rows
used for the last interval in BANDS.md.

After rebuilding `recount.cpp` as above, the following also enumerates
the entire $20$ by $20$ matrix of the $9^{27}$ witness at each of its
$3^{14}$ parameter vectors. The C++ routine receives the fourteen
coefficient matrices, with the distinguished coordinate first. This
checks the target with rank calculations directly, without using the
signed-row formulas to count it.

```text
$ python3 verification/check_bands.py "$OUT/recount"
PASS 51536 pairs of drops by independent annihilator calculation
PASS independent norm-gap bounds [1056, 1056, 960, 1008, 1056, 1008, 1056, 1152]
PASS independent combined coefficient bounds [480, 432, 432, 480, 432, 480, 480, 432]
PASS by trial division 322870 norms and 338963 auxiliary primes
PASS 4782969 literal matrix ranks for the target 58149737003040059690390169
```

The finite data files used by the witness checkers have the following
SHA-256 digests.

```text
5fd6c461bd90c572502d3acfd9efd1a3a77f6a54ef6d49d6f610b2b7b81e32b7  bands.txt
0917868fe74cb0f4365a915096f8d432fc67cf9a2b0ebf4a03033560bfe19380  skew_words.txt
a3367f8f885127d522b507d639c2a5473d13032826d9fb9a4cb35c1667802a8a  sweep_words.txt
8140b8acbd54cddef9afe9c87bd42ea9c944a3d041ecc58356df7d75bc30c7ec  prime_targets_0.txt
d7a8e2cf129320a002f53b920e702a7ba1719a5c42b7d99adbc254181b0d4d66  prime_targets_1.txt
f69a8725e8c593f8f55c98d7195ef045db9672a84d705323c92ee25d844143b1  lower_words.txt
1335b47c14f0b7999eb6ff805ea4bb501022755a4e52a65ee31e96e1d2d26793  chain_powers.txt
db982196ee321b469fad7d3d29eefe08f57e136a89ea5104b3608731164f62b7  extensions.json
640671ef7309ef6f5361155c78bc8108d8e4a15bab54dc03090496d41b49d6f3  powers.txt
11f3dcad2ec9b53468fdbb9c9ac2c9f50c3e93e11d28bee7774044fff522e913  prime_pairs.txt
```

## Closing the class-count intervals

### Prime targets and endpoints

The needed small-target assertion is the one in PRIMES.md. The two
[prime](verification/prime_targets_0.txt) [logs](verification/prime_targets_1.txt)
use distinct residues modulo 210 and total 4,118,054,811 primes above
three. The small direct range belongs only to shard zero. The initial
runs used 745.05 and 739.30 CPU seconds respectively. The checker
recomputes the total by a different prime-counting algorithm and tests
each progression's maximal example by trial division. On the smaller
range through 10,000,001 a separate dense prime table also reproduced
the full distribution with several shard counts.

```text
PASS prime targets through 100000000000 shard 0 of 2 total 2059060160
PASS prime targets through 100000000000 shard 1 of 2 total 2058994651
PASS independent prime population 4118054811 and every class maximum witness
PASS largest least prime complement 3079 first target 99173328431
```

The argument for composites includes the case of powers of three via
$k(C_{19}\rtimes C_3)=9$. Every other admissible integer has a prime
divisor greater than three. This does not rely on every composite being
attainable by a single scalar action.

### The seven-dimensional pencil and the finite rectangles

The alternating matrix in FIELD.md uses a seven-dimensional space
with rank six at every nonzero field parameter. Each appended position
has its own pair of coordinates, so eliminating it uses a nonzero scalar
exactly when the corresponding $x_i$ is nonzero. The sign of the
Schur complement matters. Its change to the $Z,R$ row is negative,
which gives $c_i-d_i$ in a nonzero tail. The zero parameter requires
a separate test, since there is no one-dimensional radical there.

I checked the following points against possible false positives.

* A pattern with just one nonzero offset cannot occur. The unrestricted
  rectangle checker drops the corresponding mask. Every other mask is
  independently solved for, and the resulting linear map is evaluated
  at all thirteen representatives.
* The four prescribed evaluations of a row have 27 lifts, of which
  nine have last coordinate 1. In the first four rectangles this last
  coordinate makes the entire residual vector nonzero. In row 4 a
  position-by-position test forbids every signed sum in a quotient
  of order 81. Allowing an extension without this stronger test could
  invalidate the zero-parameter count.
* The two uses of a fixed seed are to put candidate sequences or
  rectangles in a convenient order. No passing condition uses the
  probability of success. For each requested integer $I$ the byte
  array is reset. It is filled only with $J$ from actual assignments.
  For row 4 the four specified evaluations of the fifth vector and the fixed offset
  pattern are used throughout. The extra rows preserve the signed-sum
  exclusion since they add elements of the three-dimensional space.
* The high directions need not evaluate nontrivially at every ray.
  The corresponding upper-only descents change the rank. Omitting that
  gain, or treating mixed descents as upper-only, would give the wrong
  sums. Both rank calculations were repeated by constructing the
  bordered matrices for each of the 1,080 directions.
* The corrected lower corner can have a negative first coordinate.
  It is an offset in a class-number formula. Both class sums are
  positive and each witness uses the full integers in (4) of FIELD.md.

The exact finite checks gave the following. The five rectangles have
3,889,200,695 entries including overlaps. The two longest checks used
552.93 and 646.41 CPU seconds. The rows use rounding-free integer
arithmetic throughout. The group count and rank checks below use
[check_field.py](verification/check_field.py).

```text
PASS 27 alternating matrices, 13 radicals and the rank-12 offset map
PASS 3159 literal matrix ranks
PASS quotient sizes 2187 27
PASS full rectangle 0 rows 2151 pairs 79158951 trials 7554 most 20
PASS full rectangle 1 rows 3661 pairs 134728461 trials 12493 most 10
PASS full rectangle 2 rows 4481 pairs 164905281 trials 15728 most 13
PASS full rectangle 3 rows 9001 pairs 3060349001 trials 33875 most 12
PASS full rectangle 4 rows 9001 pairs 450059001 trials 10556 most 8
PASS matched groups by conjugation [(189, 29), (4185, 73), (101925, 293)]
PASS 972 one-ray values by enumerating signs
PASS 8179 offset supports by solving the linear system
PASS all 30240 bordered ranks at 1080 directions and all ternary support sums
PASS 41 recovered and extended rectangles with 3247695 literal matrix ranks
```

The three groups in the orbit control are matched products of the
Heisenberg group with scalar groups using $f=1,5,25$ and $q=7,31,151$.
The 41 literal rank checks use the four corners and a middle point of
each rectangle, and four extended points at each higher length. These
are sample controls on the group formulas. Every requested entry is
covered by the separate rectangle loop.

### Interval union for FIELD.md

The sieve of auxiliary primes tests exactly $q=1+f(r-9f)$. Its upper
bound follows by completing the square in $f$. Only $q$ is required
to be prime. The order $3f$ of the scalar exists by divisibility,
also when $f$ is composite. Coprimality is checked for the two weights,
and both side constraints of the bounded coin lemma are used.

For lengths 4 and 5 the program merges closed intervals inside a
single residue. For lengths 6 to 9, every interval admitted to a
bucket contains at least $2^{24}$ integers. This makes the common
bucket's minimum and maximum endpoints valid without a gap. Short
intervals can be discarded, since the final union is checked directly.
The Python driver checks each residue modulo 16 separately and takes
a union over lengths. This avoids inferring full coverage just from
the two extreme representable integers.

```text
checked 4 1300 35500 3 229573
PASS stage 4 intervals 1327
checked 5 1300 49000 1 368673
PASS stage 5 intervals 165
checked 6 3000 48500 1283 462087846
PASS stage 6 intervals 464
checked 7 3200 48500 18356 6593805608
PASS stage 7 intervals 1208
checked 8 3400 49500 37311 13533632475
PASS stage 8 intervals 167
checked 9 4550 6900 506402 9644426090
checked 9 6901 16500 126601 12980147328
PASS stage 9 intervals 58
PASS residue 1 100000000001 44999999999999985
PASS residue 3 100000000003 44999999999999987
PASS residue 5 100000000005 44999999999999989
PASS residue 7 100000000007 44999999999999991
PASS residue 9 100000000009 44999999999999993
PASS residue 11 100000000011 44999999999999995
PASS residue 13 100000000013 44999999999999997
PASS residue 15 100000000015 44999999999999999
PASS every odd target from 100000000000 through 45000000000000000
```

### Short and large alternating matrices

For the smaller length in SWEEP.md restricting the coefficient to the
first eligible residue representative left 64 gaps among the first
2,500 centers in an exploratory run starting at 15,000. The final
proof allows the two neighboring representatives at every center
below 30,000 in this length. Their displacements are exactly
$-3uT$ in units of 16. The checker uses all three choices and tests
the entire required integer interval, with the original endpoints
computed in Python integers. The length-seven upper endpoint exceeds
the signed 64-bit range.

```text
PASS length 6 words 333 range 41894489199212260 1215558722776042104
PASS length 6 cells 72416 intervals 5112041 most 491
PASS length 7 words 405 range 1050984101873432816 12217504104183567896
PASS length 7 cells 76167 intervals 2836343 most 166
PASS sweep covers 45000000000000000 through 12157665459056928801
PASS 9477 literal alternating matrix evaluations
PASS 64 intervals for class counts
PASS 32 intervals for deficiencies
PASS 1632 generated witnesses
PASS 177147 literal alternating ranks for 9^20
```

At the first large threshold the integer $9^{20}$ is odd, and
$9^{120}+15$ is the first multiple of 16 in the new deficiency
range. The exponent check $2^{380}<9^{120}<2^{381}$ gives all
powers with $j\ge377$. The independent classification in POWERS.md
has redundant coverage up to $j=626$. The norm and coefficient bounds
apply on closed subintervals, with both checks performed at each
transition.

The individual generator also counted every matrix at ten targets
from $100000000001$ through $9^{20}$, including both odd integers
either side of $45\cdot10^{15}$. For example, at $100000000001$
the output is $q=59341$, $f=215$, $I=7564$, $J=23920$,
$c=(806,740,1331,1274)$, $d=(729,729,729,729)$ and offsets
$(3,3,4,0,0,0,0)$. The group order is 10809974975185768545.
The class number follows by enumerating all 2187 matrices of size 16.
At $44999999999999999$ the control counts all 531441 matrices of
size 26, with negative first offset $I=-1382529890$.

### Second verification of the middle intervals

[check_cover.py](verification/check_cover.py) rebuilds the upper
rectangles without the reflection recurrence. For an old position
the number of new zero tails is its original count multiplied by
$(-1)^{n-5}$ plus a constant. For every new position the checker
counts assignments of signs directly. All 1,181,686 distinct
corners, counted across the four lengths, agreed with the first
construction. The counts at lengths 6 through 9 are respectively
1283, 18356, 149243 and 1012804.

The separate [check_cover.cpp](verification/check_cover.cpp)
enumerates $q=1+6fk$, $s=f+6k$ and $r=9f+6k$, with a conventional
prime sieve. At lengths four and five it sorts intervals of actual
class numbers in each residue. For the other lengths it discards
fractional blocks on each side and marks a block of $2^{22}$ consecutive
entries in a residue only if a single interval covers it in full.
A different seed and different windows are used. Every block passed.
No inference from density is used. This second check still depends
on the mathematics of the rectangle construction.

```text
PASS secondary exact progression check 100000000000 18000000000000
PASS independent upper tails and all 1283 corners for 6
secondary length 6 complete blocks 18060216 missing 0
PASS independent upper tails and all 18356 corners for 7
secondary length 7 complete blocks 170707704 missing 0
PASS independent upper tails and all 149243 corners for 8
secondary length 8 complete blocks 1575946816 missing 0
PASS independent upper tails and all 1012804 corners for 9
secondary length 9 complete blocks 3612041480 missing 0
PASS secondary FIELD interval cover from 10^11 through 45*10^15
```

### Second verification of the short sweep

The arithmetic progression checker in [check_sweep.cpp](verification/check_sweep.cpp)
interchanges the two sieves. For each fixed $f$ it removes candidates
with a proper prime divisor of $1+f(e+8-9f)$ in arithmetic progressions
of $e$, preserving equality with a sieving prime. It uses 128-bit
intermediates to compute the full target and class-count endpoints.
The list of intervals for each center is sorted and merged directly.
No affine-slope lookup or greedy jump table is used.

For each of the 738 words [check_sweep.py](verification/check_sweep.py)
also rebuilds the actual coefficient matrices. It passes those matrices
to the bit-mask Gaussian elimination code on all field assignments with
the two digit integers zero. These literal values of $A',B'$ agree
with the word calculation in every case and are the input to the
separate C++ interval calculation.

```text
PASS literal ranks at length 6 rows 333
PASS direct interval unions, length 6 centers 72416 retained 700903514
PASS literal ranks at length 7 rows 405
PASS direct interval unions, length 7 centers 76167 retained 797266918
PASS independent sweep with 91407852 literal alternating ranks
```

### Running the separate controls

Set `OUT` to a writable directory outside the checkout. The following
commands start in the verification directory. They build the extra
programs for the separate calculations. They can run sequentially.

```bash
g++ -std=c++20 -O3 -march=native recount.cpp -o "$OUT/recount"
g++ -std=c++20 -O3 -march=native rectangles.cpp -o "$OUT/rectangles"
g++ -std=c++20 -O3 -march=native check_rectangles.cpp -o "$OUT/check_rectangles"
g++ -std=c++20 -O3 -march=native check_cover.cpp -o "$OUT/check_cover"
g++ -std=c++20 -O3 -march=native check_sweep.cpp -o "$OUT/check_sweep"
python3 -u check_field.py "$OUT/rectangles" "$OUT/recount"
"$OUT/check_rectangles"
python3 -u check_cover.py "$OUT/check_cover"
python3 -u check_sweep.py "$OUT/recount" "$OUT/check_sweep"
```

The scalar kernel checks assume the group-theoretic facts in the
written proof. All three interval programs use compiled arithmetic
on ordinary hardware. The separate calculations reduce dependence
on any single implementation. They do not replace review of the
structural lemmas.
### A second proof of the five rectangles

[check_rectangles.cpp](verification/check_rectangles.cpp) is a standalone
program with no generated input. It implements the field by polynomial
multiplication followed by reduction modulo $\theta^3-\theta-1$. It
counts every tail of nonzero signs literally for both possibilities of
the offset and writes subset sums as sums of a four-bit and a five-bit
list. It uses a different way of avoiding cancellation at the zero field
parameter.

Use the same $U,V$ as in FIELD.md. Choose a linear functional $\ell$
with $\ell(U)=0$, $\ell(V)=1$. For each of the five or four positions
require $\ell(c_i)=1$ with a common functional. Then for every nonzero
tail, the value under $\ell$ of (1) of FIELD.md is 1. This also handles
the extension condition in row 4, since the residual vector is outside
$U$. There are 26 such functionals for which each four-tuple of
evaluations on the first four rays has nine lifts. The program finds
them by enumeration. In row 4 it keeps the prescribed zero pattern
and permits all possible last evaluations. The unrestricted rows may
use a functional different from the last-coordinate projection used
in the main checker. They still satisfy the same condition (1).
Thus the second program independently constructs the required rectangles
using a different set of witnesses. This check is separate from the
whole-package replay of the first algorithm.

```text
usable planes 26
PASS secondary full rectangle rows 2151 plane trials 7077 most 7
PASS secondary full rectangle rows 3661 plane trials 12106 most 8
PASS secondary full rectangle rows 4481 plane trials 14793 most 8
PASS secondary full rectangle rows 9001 plane trials 33907 most 9
PASS secondary full rectangle rows 9001 plane trials 581103 most 249
```

## Stronger structural conclusions

### Supersolvable witnesses

The structural strengthening in [SUPER.md](SUPER.md) has two safeguards.
For the small-target direct product, use the largest prime divisor
above three. Choosing the smallest works for existence but can introduce
an unwanted common divisor between the chosen cyclic kernel and the
cyclic direct factor. For example $t=171$ is divisible by 19 as well
as 9. The stronger mode of the generator uses $p=19$, $q=71$ and a
complement of order 45.

In the longer constructions an Eisenstein norm alone does not ensure
that a cyclic group of that order admits the desired action. An odd
prime $2\bmod3$ must be absent, even to an even exponent. The
verification therefore retests the small coefficients, sieves for
split orders and imposes new conditions on the norm coordinates.
The fourth-root estimate in the first bounded region uses genuine
closed real intervals. Comparing only the covered integers would
miss an open unit interval. The test with the constant 238 left
three such possible breaks in one residue. The final bound uses 240.
The second fourth-root estimate uses only the five possible smallest
distinct odd inert primes, with all eight candidate values of one
parity.

[`supersolvable.py`](verification/supersolvable.py) uses the rank
and coefficient tables from the original argument. Its coverage at
$L=13$ begins at $C=12800000000$, and its last finite length is
267. The analytic tail uses stronger inequalities on the interpolation
dimensions. The [separate C++ check](verification/check_super.cpp)
uses a direct count of distinct inert factors at each integer $U$
and checks every unit interval individually. It builds the split
orders by multiplying sorted lists of split primes, and it performs
trial division at all 661833 low coefficients.

```text
PASS eight real-axis covers [400117, 400058, 400129, 400064, 400129, 400058, 400117, 400064]
PASS 661833 coefficients with prime q, maximum f 571
PASS split-only gap 1200 and combined gap 480 46666667 5450000
PASS 264 intervals up to 9^562, last length 267
PASS 6336 supersolvable finite witnesses
PASS f=1 suffices above 640620989201423657287192 below 9^25
PASS primitive numerator examples up to 9^40001+12
PASS 3072000 real intervals of unit length
PASS split product gaps 25 23 23 25 24 23 23 25
PASS combined gaps 10 9 9 10 9 10 10 9
PASS direct trial division at all 661833 coefficients, largest f 571
```

The optional `--supersolvable` generator was also tested with literal
rank enumeration through $t=10^{26}+1$, where the norm coordinates
are $24620,243$ and the scalar order is $606321547$. The enumeration
visited $3^{15}=14348907$ matrices for this single example.

### The class-two bound

[P_GROUPS.md](P_GROUPS.md) uses the center itself in the character
calculation. Triviality of the radical is checked on elements of order
$p$ in the central quotient. Testing only order-$p$ elements of the
original group would miss elements lifting to order $p^2$. The
determinant argument applies to odd primes, as stated. For a finite
nilpotent group the direct product decomposition and coprimality
give the separate hypothesis at every Sylow subgroup.

## Solvability at the excluded difference

The [optional argument](SOLVABILITY.md) removes the dependence on the
odd-order theorem. The transfer proof only treats abelian Sylow subgroups.
The kernel of conjugation on the set of Sylow subgroups, and that on
each nonidentity class, are normal in the hypothesized simple factor.
The actions are nontrivial, hence faithful. The transfer and character
arguments use simplicity of a composition factor, without assuming
that the full group is simple. When the remaining factor is of prime
order, the possible short composition series are both included.

```text
$ python3 verification/solvability.py
PASS 101 possible simple orders and five pairs [(4725, 57), (4725, 59), (7371, 37), (7425, 37), (14175, 19)]
PASS 4725 59 proper fixed sizes [5]
PASS 7371 37 proper fixed sizes []
PASS 7425 37 proper fixed sizes [25, 99]
PASS 14175 19 proper fixed sizes [1]
PASS Sylow 19 alternatives at order 269325
```

The main calculation of this supplement loops over possible orders of
a simple factor, then their multiples. A separate local comparison
started with the 30,037 possible full orders and tried their divisors
instead. Testing normalizer orders in place of Sylow indices gave the
same five pairs. The original argument using the odd-order theorem
does not depend on this calculation.

### Checks of explicit scalar actions

The cyclic-kernel generator returns the multiplier as well as its
order. It compares all prime divisors of the action order against
the corresponding powers of the multiplier, ensuring full order
modulo every prime divisor of the kernel. For the construction at
$t=100000000001$ the unit is 50682 of order 645 modulo 59341.
At $t=9^{20}$ it is 1359567 of order 15 modulo 2487391.
[check_actions.py](verification/check_actions.py) also checks every
nontrivial power in ten representative finite-range examples and
recounts their classes by literal matrix ranks.

```text
PASS six scalar orders and six groups by direct multiplication
PASS all nontrivial powers at the prime-search maximum
PASS 10 cyclic-kernel witnesses and 23798934 matrix ranks
PASS 14 orders with exponent-three complement through 9^40001+2
```

## Replay status and limits

[The consolidated receipt](verification/receipts.txt) retains status
lines from the clean-copy replay and the separate implementations.
The first serial clean-copy run received SIGTERM while rerunning the
second prime-target shard. The cause was not determined. It had
already matched the entire first shard and verified the other primary
intervals. I restarted the second shard at its first entry and ran
the remaining primary and supplemental commands separately on the same
isolated sources. Both sequences finished successfully. All three
complete prime-search outputs matched the existing files byte for byte.

```text
PASS exact match prime_targets_0.txt
PASS exact match prime_targets_1.txt
PASS remaining primary check sequence
PASS exact match prime_pairs.txt
PASS full supplemental check sequence
```

The core exclusion, rectangle, interval, prime and rank checks were
unchanged for the final copy. The reading-copy builder and the
individual witness generator were extended. The supplemental programs
for solvability, alternate coverage and the stronger structural claim
ran separately. A further isolated smoke run of the final code and
the explicit multiplier checks also passed. The PDF passed page-boundary
inspection, text extraction and a full Ghostscript rendering check.
The displayed matrices were compared entry by entry with the programs.

These are proposed mathematical proofs with auditable computations.
The independent programs are additional implementations by the same
research agent. They do not constitute a separate referee report.
No Lean formalization or independent fresh-context audit is claimed.
The asserted negative answer to 20.52 is independent of the stronger
power-of-two classification and of every result on 20.51. The separate
problem of listing all exceptional odd multiples of the excluded
multiplier remains open in this work.
