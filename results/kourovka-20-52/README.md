# MacHale's Kourovka problems 20.52 and 20.51

[Typeset proof packet](Kourovka.pdf) · [Lean 4 formalization (20.52)](FORMALIZATION.md) · [Verification record](AUDIT.md) · [Opus 5.5 20.52 audit](OPUS_AUDIT_20_52.md) · [Opus 5.5 20.51 audit](OPUS_AUDIT_20_51.md) · [Run output](verification/receipts.txt) · [Prior-art check](SCREENING.md)

**Two computer-assisted answers, cross-provider audited (20.52 fully Lean 4 verified; 20.51 Lean 4 verified on two restricted ranges).** Both arguments were produced by `gpt-6.3-astra` and passed independent fresh-context audits by Claude Opus 5.5 (`PASS WITH MINOR NOTES`, zero mathematical or computational defects; see [OPUS_AUDIT_20_52.md](OPUS_AUDIT_20_52.md) and [OPUS_AUDIT_20_51.md](OPUS_AUDIT_20_51.md)). The disproof of Problem 20.52 is formally verified in Lean 4 (`leanprover/lean4:v4.36.0`, 21,982 lines across 13 modules, zero `sorry`, zero `native_decide`, Feit-Thompson-free, standard axioms only; see [FORMALIZATION.md](FORMALIZATION.md)). For Problem 20.51, Lean 4 (`leanprover/lean4:v4.36.0`, zero `sorry`, zero `native_decide`, standard axioms only) formally verifies two restricted ranges for odd `t`, namely `3 < t < 10^5` (`Kourovka2051.kourovka_20_51_small`) and `t >= 30 * 9^(10^10)` (`Kourovka2051.kourovka_20_51_large`); the intervening range `10^5 <= t < 30 * 9^(10^10)` is covered only by the separate informal computer-assisted argument below. Neither result has external human refereeing yet. The checks, limitations and reproduction instructions are recorded below and in AUDIT.md.

## 20.52 has a negative answer

**The least missing multiplier is $m=16\,384$.** No group of odd order
has $|G|-k(G)=262\,144=2^{18}$. [PROOF.md](PROOF.md) proves the exclusion
and minimality. [LOW.md](LOW.md) shows that this is the only missing
multiplier below $1\,654\,784$.

The proof bounds the commuting probability of every section of a
hypothetical witness. Nonnormal Sylow subgroups force sections with
explicitly computable probabilities. When the bound forces a normal
Sylow subgroup of order $p$ or $p^2$, two class-count formulas and
recursion over cyclic quotients give a finite sieve. Of 30,037 possible
orders, eight need further arguments. Sections 5 and 6 exclude them all.
[A separate argument](SOLVABILITY.md) removes reliance on the
odd-order theorem using a short check on possible composition factors.
The proof permits nontrivial centers. For instance the Heisenberg group
of order 27 has 11 classes, so neither $p\mid k(P)$ for $p$-groups nor
free central translation on classes is generally valid.

[The class-two bound](P_GROUPS.md) gives a sharper necessary condition
for odd-order groups of class at most two. If the class number is
coprime to the group order, then $k(G)>|G|^{2/3}$ for $G$ nontrivial.
The exponent is sharp.

**Complete power-of-two classification.** [POWERS.md](POWERS.md) gives
a witness at $m=2^j$ for every $j\ge0$ except 14. In particular its
[matched quotients](POWERS.md#matching-cyclic-quotients) realize the
earlier gaps at exponents 34 and 64. By taking direct products with
odd cyclic groups, every missing multiplier must have $v_2(m)=14$.
[SKEW.md](SKEW.md) and [LARGE.md](LARGE.md) give every multiple of
16 at least $9^{120}$. Any other missing multiplier must be $2^{14}d$
with $d>1$ odd, all of its prime factors at least 101, and $2^{18}d<9^{120}$.
The existence of any additional exception is unresolved.

## 20.51 has an affirmative answer

*Lean 4 verification scope:* `lean/SolutionKourovka2051.lean` (`lake build Kourovka2051`) formally verifies the affirmative answer for two restricted ranges of odd $t$: $3 < t < 10^5$ (`Kourovka2051.kourovka_20_51_small`) and $t \ge 30 \cdot 9^{10^{10}}$ (`Kourovka2051.kourovka_20_51_large`), with zero `sorry`, zero `native_decide`, and standard axioms only. The intervening range $10^5 \le t < 30 \cdot 9^{10^{10}}$ is covered only by the separate informal computer-assisted argument summarized below.

**Every odd integer $t>3$ is the class number of a finite nonabelian
group of odd order.** The [proof](CLASS_THEOREM.md) is constructive. Here is the
partition by target, with inclusive bounds in each row.

| Odd $t$ | Construction and check |
|---|---|
| 5 through $10^{11}$ | [PRIMES.md](PRIMES.md) checks all 4,118,054,811 prime targets above three. Direct products and the nine-class example cover composites. |
| $10^{11}$ through $45\cdot10^{15}$ | [FIELD.md](FIELD.md) constructs groups from an alternating form over $\mathbb F_3$ using multiplication in $\mathbb F_{27}$. Five rectangles of attainable integer pairs and an interval calculation cover every odd residue. |
| $45\cdot10^{15}$ through $9^{20}$ | [SWEEP.md](SWEEP.md) uses 738 words specifying matrices, and checks 148,583 cells of coefficients. |
| $9^{20}$ through $9^{144}$ | [SKEW.md](SKEW.md) proves 64 overlapping intervals using [CHAIN.md](CHAIN.md) for digit choices and [BANDS.md](BANDS.md) for the coefficient bounds. |
| $9^{144}$ and above | [LARGE.md](LARGE.md) gives a uniform construction of order $O(t\log t)$ by interpolation and an Eisenstein norm. |

**A stronger form.** [SUPER.md](SUPER.md) shows that the group
may be taken supersolvable and metabelian, with order $O(t\log t)$.
It has a cyclic normal Hall subgroup with complement of nilpotency
class at most two. At every odd $t\ge9^{25}$ the complement can
be a 3-group of exponent three acting through $C_3$.

The basic count for the middle ranges comes from a class-two group
defined by an alternating matrix of linear forms. Its class count is a
sum of powers of nine, one for each dual parameter. A prescribed change
in rank alters the class count by an integer multiple of 16. Matching
a quotient of order three with a scalar action supplies two coprime
weights. The resulting bounded linear combinations give consecutive
integers in the required residue. All groups in the table have a
nonabelian quotient or an explicit nontrivial action.

Two additional results are independent of the middle-range calculation.
[FINITE.md](FINITE.md) checks the stronger prime-pair claim through
$10\,000\,000\,001$ for all odd targets coprime to three, including
composites. [CLASS_COUNTS.md](CLASS_COUNTS.md) gives a separate eventual
construction using only the primes 3 and 7 and determines the eventual
class-count spectrum of groups of prime-power order at any fixed prime.

## Reproduction

From this directory the standalone 20.52 checks are

```bash
python3 verification/verify.py
python3 verification/replay.py
python3 verification/compare.py
python3 verification/solvability.py
```

The first checks multiplication tables, known witnesses, the complete
sieve and arithmetic in the eight residual cases. The second computes
the necessary class counts by a separate implementation. The third
compares every order and all intermediate sets reached by the first.
The fourth verifies the alternative solvability argument.

For a serial replay of the finite calculations for both problems, use
Python 3.13 and a C++20 compiler supporting the 128-bit product used in
the prime checks. Set `TMPDIR` to a writable directory outside the
checkout for compiler output. The driver has no third-party Python
dependencies and builds the executables in a temporary directory.
The full runs are substantial. Short checks alone do not prove coverage.

```bash
python3 -u verification/reproduce.py --quick
python3 -u verification/reproduce.py --main
python3 -u verification/reproduce.py
```

The first command is a smoke test. The second replays the main claims.
The last includes the supplements, such as the full power-of-two
certificates and the additional prime-pair run. GAP is optional for
the independent controls in AUDIT.md. The written group-theoretic
arguments still require mathematical review. For the structural
strengthening run the additional commands

```bash
python3 verification/supersolvable.py
g++ -std=c++20 -O3 verification/check_super.cpp -o "$OUT/check_super"
"$OUT/check_super"
```

Here `OUT` denotes a writable directory outside the checkout.
The [verification record](AUDIT.md) includes further separate
implementations of the five rectangles and the interval checks.

### Constructing a witness for an individual class count

With `OUT` set to an outside-repository output directory, run

```bash
g++ -std=c++20 -O3 verification/rectangles.cpp -o "$OUT/rectangles"
g++ -std=c++20 -O3 verification/recount.cpp -o "$OUT/recount"
python3 verification/class_witness.py --rectangles "$OUT/rectangles" \
  --recount "$OUT/recount" 100000000001 44999999999999999
python3 verification/check_actions.py "$OUT/rectangles" "$OUT/recount"
```

[class_witness.py](verification/class_witness.py) accepts any odd target
above three. The rectangles executable is needed between $10^{11}$ and
$45\cdot10^{15}$. The optional literal recount is for the finite matrix
constructions within the limits of [recount.cpp](verification/recount.cpp).
Omit `--recount` to handle all sizes. Add `--supersolvable` to request
the stronger group in SUPER.md, including the cyclic kernel order,
complement order and an explicit fixed-point-free scalar. The JSON gives parameters for the
construction named in each record. See [FIELD.md, Section 8](FIELD.md)
for the ternary encoding. For SKEW, `aux` is either a one-element list
containing $q$ or the two coordinates of the norm. In the stronger
mode a single entry at $f=1$ may also be a composite split order.
The parameter `word` sets
the directions. For LARGE, the shape, norm and two integers specify the
interpolation table.

## Sources and status

D. MacHale posed both questions in the [Kourovka Notebook (v51)](https://arxiv.org/abs/1401.0300v51) (where a comment by Martí Salvador covers only odd 2-adic valuations for 20.52).
The [20.52](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_52.lean)
and [20.51](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_51.lean)
Lean files mark the universal claims open. The strongest finite 20.52
coverage found in the initial check was [Ferudun's October preprint](https://eulersolve.org/papers/kou-20-52/).
It left $v_2(m)=14,34,64$ among exponents at most 120.
For 20.51, [Correia's December preprint](https://aixiv.online/abs/2612.02666)
reports density results and finite coverage through $100\,000\,001$.
The literature search was bounded, so no claim of priority follows from it.
