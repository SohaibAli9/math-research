# Referee report: fresh-context audit of the Kourovka 20.51 proof packet

Date: 15 December 2026. Referee: Claude Opus 5.5. Another agent's thread
asked me to act as a hostile referee with fresh context. I wrote no part
of the packet. I read the Markdown proofs first and wrote my own verifier
from them before comparing anything with the packet's code.

Claim audited: every odd t > 3 is the class number of a finite nonabelian
group of odd order (Kourovka Problem 20.51, MacHale). The claim is proved
by CLASS_THEOREM and README, together with the five range documents.

## Verdict

**PASS WITH MINOR NOTES.**

I tried to break the master stitching and each of the five ranges, and I
found no mathematical or computational defect. My independent verifier,
[verification/opus_audit_20_51.py](verification/opus_audit_20_51.py), has
20 checks, and all of them pass in a final end-to-end run
(Section 8). The notes in Section 7 cover:

* tight margins;
* one ambiguous sentence at a shared endpoint;
* the limits of what I could replay;
* wording.

None of them affects the theorem.

**Replayed in full by my own code:**

* all 148583 SWEEP cells;
* all 64 SKEW intervals, with their 280 endpoint inequalities;
* the BANDS sieves;
* every finite table in LARGE;
* the prime totals, against my own computation of pi(10^11);
* literal class counts at every requested boundary.

**Sampled rather than replayed:** the FIELD rectangles, the FIELD interval
union, and the prime-target run above 10^9 (note 3). The FIELD sampling
includes a dense probe of 14000 targets.

## 1. Scope and method

**Documents.** I read these in full, as far as they bear on 20.51:

* CLASS_THEOREM, README and AUDIT;
* PRIMES and FINITE (the composite reduction);
* FIELD and SWEEP;
* SKEW, with CHAIN (the pencil, table and offsets that SKEW uses) and
  BANDS;
* LARGE;
* PROOF, Sections 1 to 3.2.

SUPER is a secondary strengthening, so I read only its first part. Its
supersolvable claims and the 20.52 deficiency claims are out of scope.

**Code.** I read the following line by line:

* prime_targets.cpp and recount.cpp;
* class_witness.py;
* field.py, rectangles.cpp, field_cover.py and field_cover.cpp;
* skew_counts.py, chain.py, construct.py and selector.py;
* bands.py;
* sweep.py and sweep.cpp.

**The verifier.** It uses the Python standard library plus small C programs,
which it compiles into a private temporary directory outside the packet. It
runs on one thread. The resident memory I observed was about 320 MB, well
under the 1 GB cap. It reuses packet code in
exactly four places, and my own code re-checks each one:

* **FIELD vectors.** The packet's per-target witness search
  (`class_witness.middle`) and the `--find` mode of rectangles.cpp supply
  vectors. My own matrices, formula (2), descent corrections and literal
  rank enumeration then re-check every such witness.
* **FIELD table.** `field.RECTANGLES` and `field.FIXED` are compared with
  my transcription of the table in FIELD.md.
* **PRIMES.** prime_targets.cpp is the object under test. I compiled it,
  ran it to 10^7 and compared the output with my own search.
* **SKEW.** I compared my baselines and losses with skew_counts read-only,
  and only after computing them myself.

I also used packet data as input: the word lists sweep_words.txt and
skew_words.txt, whose losses my code computes, and the totals in
receipts.txt, which I compare against my own counts.

## 2. Master stitching

| Range | Source | Boundary facts checked |
|---|---|---|
| 5 to 10^11 | PRIMES with the FINITE reduction | 10^11 is even, so the range ends at the odd number 10^11 - 1 |
| 10^11 to 45*10^15 | FIELD | 10^11 and 45*10^15 are divisible by 16. field_cover's final union starts at 10^11 + r and ends at 45*10^15 - 16 + r in each odd residue r mod 16, with no gap allowed (code read). The dense probe of Section 4.2 checks both ends |
| 45*10^15 to 9^20 | SWEEP | Own spans: U_6(15500) = 41894489199212260 <= 45*10^15; U_7(43000) <= U_6(449952); U_7(499952) = 12217504104183567896 >= 9^20 |
| 9^20 to 9^144 | SKEW | My first interval starts below 9^20. The 64 intervals overlap successively and pass 9^144 |
| t >= 9^144 | LARGE | N = floor(log_9 t) >= 144, and the dimension table covers every N with no gap |

The dispatcher in class_witness.group uses the same cut points.

**Composite reduction.** It is correct.

* If t has a prime divisor p > 3, then p <= t <= 10^11, so p is in the
  PRIMES table. The group (C_q x| C_d) x C_{t/p} has p * (t/p) = t
  classes.
* Otherwise t = 3^k with k >= 2, and (C_19 x| C_3) x C_{t/9} has
  9 * (t/9) = t classes.
* This covers t = 9, every t = 3^k, and t = 3p.

Class numbers multiply over direct products, every order is odd, and the
Frobenius factors are nonabelian. I counted all of these literally for
t = 5, 7, 9, 11, 15, 27 and 81.

**Nonabelian and odd order.** Above 10^11, nonabelianness also follows from
k(G) = t < |G|. Every order is a product of powers of 3 with odd q, f and s.

**Class-number formula.** The matched-product formula k(G) = sA + 8fB follows
from the prime-index identity r*k(X) = b + (r^2 - 1)f, applied to K x Y,
where the fixed class count is 3B times f. I re-derived it. I also re-derived
the LARGE form k = sA + 8B by Clifford theory. Both are counted literally on
small groups (Section 3).

## 3. Literal group checks for every construction family

Each count below is a literal orbit count of conjugation over a generating
set, and each check confirms that the generators generate the whole group.

* **Scalar groups.** F_q x| C_d for 7 pairs (q, d), including C_19 x| C_3
  with 9 classes. Also (C_19 x| C_3) x C_3 and (C_19 x| C_3) x C_9, with 27
  and 81 classes.
* **Random alternating pencils.** The class-two group has
  k = sum 3^(2m - rank), the enlarged group Q has A + 8B classes, and the
  kernel K has 3A.
* **Matched products over C_3.** With Frobenius auxiliaries (f = 1, 5, 7)
  and with Eisenstein modules (s = 7, 13, 25, 49, 49), k = sA + 8fB. Every
  order is odd and every group is nonabelian.
* **LARGE.md groups.** Y x| P(M + [u]) for square matrices M has
  k = sA + 8B, with A = sum 9^(m - rank).

## 4. Range-by-range findings

### 4.1 PRIMES, 5 <= t <= 10^11

**Code audit of prime_targets.cpp.**

* The sieving primes run through the square root of the largest member of
  b + s*i. Every member exceeds that square root, which the code checks as
  b > high/b. So the strikes mark exactly the composites.
* Skipping the primes that divide s is legitimate, because gcd(b, s) = 1 is
  checked. A progression with gcd(b, 210) > 1 contains only composites.
* The tile phase is r-periodic, because the tile length is a multiple of r.
* The last word is masked both before and after inversion.
* Complements d are odd primes below 8192, tried in increasing order.
  Sparse targets resume above the last dense d, so each recorded d is the
  least prime complement.
* The certificate is a Lucas/Pocklington test with a complete factorization
  of q - 1 = d(t - d). A failed Fermat test proves compositeness, and there
  is a trial-division fallback.
* Bounds: q < 8192*10^11 < 2^50, and modular products are 128-bit.
  Progression indices stay below n + 2^20 < 2^32, which is checked.

**Independent computation.**

* I compiled the packet program and ran it to 10^7. Class by class, it
  agrees with my own least-complement search in counts, maxima and
  examples: 49 classes, 664577 targets.
* The receipts' 49 class totals sum to 4118054811 = pi(10^11) - 2. I
  computed pi(10^11) = 4118054813 myself, with the Lucy Hedgehog recursion
  in C. Class 0 equals pi(2^20) - 2 = 82023. A sieve that skipped primes or
  admitted composites would change these totals.
* I re-derived all 49 recorded maxima and examples. t = 99173328431 needs
  d = 3079, and q = 305354668758809 is prime.
* My own exhaustive search covers all 50847532 primes 5 <= p <= 10^9. The
  largest least complement is 1319, at 811022851. The search also covers
  the window [10^11 - 3*10^6, 10^11], with 118273 primes and largest least
  complement 751, and the 10^5 values on each side of 99173328431.

### 4.2 FIELD, 10^11 < t < 45*10^15

**Literal checks of the formulas.**

* F_27 pencil:
  * E_y is alternating and linear in y, with rank 6 off zero;
  * the radical is g_y = (y^2, y^8, 1);
  * the offset map has rank 12, with the stated relation;
  * dim U = 3, V is not in U, and there are 1080 directions.
* Formula (2) agrees with literal ranks in 48 random configurations of
  rectangle type, with n = 2..5.
* The extension recurrence (3) holds in 160 tests.
* With the corrections D1 and D2, formula (2) agrees with literal ranks in
  22 extension configurations, with n = 5..9, including d = V.
* A negative control that violates condition (1) mismatches in 12 cases out
  of 12, so the test has power.

**Proofs and code.**

* I re-proved the bounded two-integer lemma (5).
* The accelerations in field_cover.cpp are sound:
  * starts within one 2^24 bucket differ by less than every interval
    length, so the bucket's minimum and maximum delimit a covered interval;
  * discards only remove witnesses;
  * values stay well inside 64 bits.
* The final union walk in field_cover.py is correct per residue class.

**Rectangles.** 220 pairs were realized by vectors that satisfy (1):
all 20 corners of the five rectangles, plus 40 random interior pairs per
rectangle. Row 4 satisfies the stronger U-condition with the fixed pattern
1110111110000. My formula (2) and literal ranks of all 3^(n+3) matrices
confirm each pair.

**Dense coverage probe.** 14000 FIELD targets were checked:

* all 2000 odd t at each end of the range, that is 10^11 + 1 to
  10^11 + 3999 and 45*10^15 - 3999 to 45*10^15 - 1;
* 30 windows of 300 consecutive odd t at log-spaced points;
* 1000 random t.

The packet's per-target search proposes a witness for each target. This
search is a different algorithm from the interval union in field_cover.
Each witness is then verified from first principles by:

* condition (1);
* the Section 3 or Section 4 shape, including the row 4 base, the direction
  d outside U, and appended vectors d + v with v one of the six signed
  generators of U;
* my formula (2) with my descent corrections;
* my baseline;
* the auxiliary prime;
* the class number identity.

Every target passed. By length, the witnesses used n = 4 for 4033
targets, n = 5 for 1994, n = 6 for 1683, n = 7 for 1966, n = 8 for 1661 and
n = 9 for 2663.

**End-to-end literal checks.** Fifteen FIELD targets were verified by literal
ranks of every matrix:

* the Section 6 example at 10^11 + 1, taken straight from the text
  (I = 7564, J = 23920, A' = 45653851, B' = 45106953);
* 10^11 + 3, 10^13 + 7 and 45*10^15 - 1, the last with n = 9 and 531441
  matrices;
* 12 random targets, with n = 4..8.

### 4.3 SWEEP, 45*10^15 < t < 9^20

* I re-derived the identity U(e) - K = 16 O, including the -3uT term, and
  the interval (1) from the two-integer lemma.
* **Full independent replay of all 148583 cells**, with the 738 listed words
  and my own losses and baselines. My algorithm differs from the packet's:
  it generates every interval for every word, shift and admissible f
  (Miller-Rabin), then tests a sorted union against [0, 3T). Every cell is
  covered. The totals are 700903514 intervals for L = 6 and 797266918 for
  L = 7, equal to the counts in the packet's own secondary check.
* My own witness search at 45*10^15 + 1 reproduces the packet's witness:
  word 176492, i = 9195, j = 253577, q = 6177991, f = 511.
* The witnesses at 9^20 - 2 and 9^20 are checked by literal ranks. 30
  random targets are checked by the closed formula, 3 of them also
  literally.

### 4.4 SKEW, 9^20 <= t < 9^144

**Pencil and digit encoding.**

* I parsed the pencil from SKEW.md and checked all 13 statements plus zero:
  rank 10 with row e(y) zero at the 12 ordinary rays, and rank 4 with rows
  0, 1 and 8 zero at (1, 0, 0).
* I wrote my own CHAIN digit encoding, a different but valid choice of
  columns. A literal check shows that it shifts (A, B) by (16(i + j), 16i).

**Closed form and word data.**

* For 22 random (word, i, j) with L = 1..6, the closed form (2) matches
  literal alternating ranks, using my own descent-support losses.
* My losses for all 391 listed words, and my baselines for L = 6..67, equal
  the packet's values.

**The 64 intervals.**

* I recomputed all 64 intervals and their overlap chain from 9^20 to past
  9^144.
* I checked all 280 endpoint inequalities (3) and (4) in exact rational
  arithmetic, including the fourth-power form.
* The side conditions hold:
  * T >= 9^7 N, T odd, 0 < z_* <= 8T, W >= 0 and C + 8 < M_2;
  * X lies inside the window that each coefficient regime needs;
  * 8f <= C/16;
  * 17C/T + (16D + 8(F - 1))/C <= 1/100, which gives 0.99C <= s.
* I re-derived the row-selection argument: the bounds on D_l, the bound on
  D_0 from (3), and the step bound from (4). No monotonicity is needed. I
  also confirmed the convexity claims.

**BANDS facts used by SKEW.** I recomputed them in my own C, by direct
enumeration of U^2 + 3V^2 and deterministic Miller-Rabin:

* Norm gaps are at most 1152, with no 24 consecutive empty candidates, for
  10^7 < X < 2.8*10^8. By s mod 16 (s = 1, 3, ..., 15) the maximal gaps are
  1056, 1008, 1056, 1056, 1056, 1152, 960 and 1008.
* Combined gaps are at most 480: the longest empty run on
  [3300001, 35999995] is 9, against the bound 10.
* All 661833 coefficients e = 1 mod 6 in [479005, 4449997] are usable:
  322870 by norms and 338963 by Frobenius groups. The largest least f is
  571, at e = 4333657, and every case has 1008f <= e + 8. These counts
  equal the receipts.

**Witnesses.** My own SKEW witness search covers all four coefficient regimes
and finds s, f, the row and (i, j).

* At 9^20 it reproduces the packet's witness exactly: word 2680796,
  i = 78863, j = 4114732, f = 5, q = 2487391. Literal ranks match.
* 9^20 + 2 is confirmed by literal ranks.
* 9^144 - 2 (L = 67) is confirmed by the closed formula.
* 300 random targets in [9^20, 9^144] are confirmed by the closed formula,
  3 of them also literally.

### 4.5 LARGE, t >= 9^144 (line by line)

**Re-derived.**

* k(G) = sA + 8B by Clifford theory, since C_3 acts freely on Irr(Y)
  away from the trivial character, and |G| = 9s*3^(2m + n).
* The DAG path sum F = c + (2 - c^2)(P + c^2 Z), and the count of zeros in
  c: one zero when Z = 0, and e zeros when P = -(e+1)Z.
* The determinant identity, and nullity <= 1 at y = 1.
* The rank lower bound at y = 0, r1 + r2 + 4[c != 0] + [v != 0] +
  2[w != 0]. Each pivot sits in a fresh row and column, and (4) needs only
  this lower bound.
* For (4): the constants 2.91 and 3, and the product bound 1.9.
* The residue table: all 64 residue pairs (U, V), gaps 10 and 6, and the
  constant 36 sqrt(22/3) < 100.
* The chain s(s+8) < 2C^2 <= D <= 3C 9^L < 9^(L+1) s.

**Recomputed.**

* All 9 dimension rows (E, alpha, range of L, range of N), with no gaps over
  N = 144..1122.
* The joins for b = 10..399, and the induction E_{b+1} <= 2E_b - 5.
* The product bound for every L in every row.
* The O(t log t) order bound of Section 4.2.

**End-to-end literal checks.** These use my own shape selection, and my own
interpolation and DAG matrices built from the text; selector.py is not used.
For each target, I computed the all-zero-digit baseline A, B literally and
checked it against (4). I then computed s, i and j, and enumerated the class
count literally.

* 9^144: m = 91, L = 54, S = 37, as LARGE.md states.
* 9^144 + 2.
* 10^200 + 1, with N = 209. My selection chose L = 82, S = 45.
* 6 random targets, with N in {155, 199, 237, 253, 254, 256}.

## 5. Requested boundary spot checks

| t | Construction | How verified |
|---|---|---|
| 5, 7, 9, 11, 15, 27, 81 | (C_q x\| C_d) x C_m | literal class count |
| 10^11 - 1 | (C_238019 x\| C_11) x C_4619151 | 21649 classes counted literally, times C_{t/p} |
| 10^11 + 1 | FIELD, the text example | 2187 literal ranks |
| 45*10^15 - 1 | FIELD, n = 9 | 531441 literal ranks |
| 45*10^15 + 1 | SWEEP, L = 6 | 59049 literal ranks |
| 9^20 - 2, 9^20 | SWEEP, L = 7 | 177147 literal ranks each |
| 9^20, 9^20 + 2 | SKEW, L = 7 | 177147 literal ranks each |
| 9^144 - 2 | SKEW, L = 67 | closed formula (2), own losses and table |
| 9^144, 9^144 + 2 | LARGE, N = 144 | 2 x 177147 literal ranks each |
| 10^200 + 1 | LARGE, N = 209 | 2 x 177147 literal ranks |

9^20 is checked under both SWEEP and SKEW because the two ranges share it.

## 6. C and C++ audit summary

**Overflow.**

* prime_targets: 128-bit modular products, q < 2^50, and 32-bit progression
  indices below n + 2^20 (checked), with n < 4.8*10^8.
* sweep.cpp: differences are bounded, and every precondition of a check is
  asserted.
* field_cover.cpp: A < 3*10^12 and rA < 1.5*10^17, below INT64_MAX/16;
  endpoints are checked.
* recount.cpp: 64-bit masks, with sizes <= 64 checked.

**Off-by-one errors.**

* The first center is low + (7 - low mod 6) mod 6, and the first r is
  low + (3 - low mod 6) mod 6.
* The loops over centers and r are inclusive.
* q is bounded by 1 + hF, and by 1 + r^2/36 for the sieve sizes.
* Merges join only adjacent or overlapping integer intervals.

I found no defect.

## 7. Notes (none affects validity)

1. **Tight margins.** Several finite facts hold with little or no slack.
   They are exact integer facts, so this is not a defect, but they leave no
   room for transcription changes.
   * The norm gap reaches exactly 1152 = 24 * 48, in the class s = 11 mod 16.
   * The longest empty run in the combined sieve is 9, against the bound 10.
   * The largest least f is exactly the cap 571.
   * In the first part of SKEW at C = 480000, 4608/C = 0.0096, against the
     budget 0.01 for 0.99C <= s.
   * At C = 4450000 for key 7-4, (3) holds with 3.258*10^7 <= 3.498*10^7.
2. **Shared endpoint C = 4450000.** SKEW.md Section 4 lists the parts as "Up
   to 4450000" with (F, D) = (571, 3) and "4450000 to 35000000" with
   (17, 30), and says to check (3) and (4) "at both endpoints of each
   applicable part". For key 7-4, whose range ends at 4450000, the second
   part meets the key only in the single point C = 4450000. Read literally,
   the sentence asks for (3) there with (17, 30), and (3) fails: the left
   side is 1.741*10^8, against 3.498*10^7. The packet handles this point
   correctly:
   * skew_counts.py skips the degenerate one-point part;
   * its witness selection uses the first part whenever C <= 4450000;
   * with (571, 3), (3) holds at that point (3.258*10^7 <= 3.498*10^7);
   * X <= C <= 4450000 gives e <= 4449997, inside the BANDS Section 6 range.

   I suggest rewording the second row as "4450000 < C <= 35000000".
3. **Independence limits.** I did not replay three computations in full:
   * the exhaustive marking of the five rectangles (up to 3.06*10^9 pairs
     in one rectangle);
   * the FIELD interval union for n = 6..9 (about 4*10^10 interval
     evaluations);
   * the full prime-target run to 10^11.

   These are multi-hour runs, which the brief excluded. For them I relied
   on:
   * reading the code;
   * literal re-verification of every formula they rest on;
   * the rectangle samples and the dense probe;
   * my own prime search to 10^9, with windows near 10^11;
   * the receipts' totals.

   The packet's own second implementations (check_rectangles.cpp,
   check_cover.cpp and check_sweep.cpp) are by the same author, as AUDIT.md
   says. My code replayed the following in full: SWEEP, the SKEW intervals,
   the BANDS sieves, and all the finite arithmetic of LARGE.
4. **SKEW at L >= 8** rests on the closed form (2), because literal
   enumeration is infeasible there. I confirmed the closed form literally
   for random words and digits at L <= 7. The rank argument in SKEW.md
   Section 3 is uniform in L.
5. **Wording.** README says that SWEEP "checks 148,583 intervals of
   coefficients". But 148583 is the number of cells (centers). The counter
   that sweep.cpp calls "intervals" counts greedy steps, 5112041 + 2836343.
6. **My own errors, for transparency.** Some early runs failed or hung
   because of bugs in my own checks, not in the packet:
   * an operator-precedence slip in one consistency check;
   * one budget split for 0.99C <= s was too strict;
   * a window test in my C code ran before recording a norm at the top of
     the window;
   * an inequality at X = 4450000 was strict where it should not have been;
   * I first treated the degenerate one-point part of note 2 as applicable;
   * two hangs: a `range()` over about 10^31 values, and an exact rational
     with an exponent near 2^22, which is now capped at 40, an upper bound.

   I fixed each one. The final run used the finished file.

## 8. Reproduction and final run

From the packet root:

```bash
TMPDIR=/scratch/outside/packet python3 -B -I verification/opus_audit_20_51.py           # default sections
TMPDIR=/scratch/outside/packet python3 -B -I verification/opus_audit_20_51.py full      # adds primes to 1e9 and all SWEEP cells
TMPDIR=/scratch/outside/packet python3 -B -I verification/opus_audit_20_51.py --fast    # smoke run
```

Run times here: `--fast` takes a few minutes, the default run about 12
minutes, and `full` about 20 minutes.

Final run of `full`, using the finished verifier file, on one thread at
nice 19:

| Section | What it checks | Time |
|---|---|---:|
| groups | literal class counts for every construction family | 21.4 s |
| field | FIELD pencil, formula (2), extension corrections, recurrence (3), negative control | 1.7 s |
| skew | rank enumerator, SKEW pencil, closed form (2), the 64 intervals | 2.9 s |
| large | LARGE residue table, constants, dimension rows, joins | 0.0 s |
| bands | BANDS norm and combined sieves, Section 6 table | 5.7 s |
| sweep | SWEEP spans, the t to (e, v) reduction, sampled cells | 9.5 s |
| primesbig | packet program at 10^7, receipts, own search to 10^9 and near 10^11 | 191.8 s |
| rectangles | 220 rectangle pairs, by literal ranks | 8.9 s |
| witnesses | all requested boundary targets | 20.6 s |
| random | 348 random targets across the four constructive ranges | 10.4 s |
| fielddense | 14000 FIELD targets | 618.9 s |
| sweepfull | all 148583 SWEEP cells | 276.5 s |

The log ends with `ALL 20 CHECKS PASSED in 1168 s` and exit status 0.
Several sections report more than one check.

## 9. Files written and side effects

* I wrote only this report and
  [verification/opus_audit_20_51.py](verification/opus_audit_20_51.py). I
  edited no existing file and ran no git command that writes.
* The transient binaries were built in private temporary directories under
  $TMPDIR (/root/.local/share/vps-scratch/tmp), outside the packet. These
  include my C helpers and compiled copies of the packet's prime_targets.cpp
  and rectangles.cpp. I deleted the 12 directories that earlier runs left
  behind. The verifier now removes its directory at exit, and the final run
  left none.
* One side effect to disclose: early runs imported packet modules
  (class_witness, field, field_cover, skew_counts and their imports) and my
  own module. Before I switched bytecode caching off, those imports wrote or
  refreshed .pyc files in verification/__pycache__/. That directory existed
  before the audit, and it is gitignored. No source or data file changed.
  Some of the files there may come from a concurrent audit of 20.52 working
  in the same folder, rather than from my runs. I deleted the cache file of my own module
  (opus_audit_20_51.cpython-313.pyc). The verifier now sets
  sys.dont_write_bytecode, and every later run used python3 -B. The final
  run wrote nothing there: the folder's timestamps stop at 08:42, before
  that run started.
