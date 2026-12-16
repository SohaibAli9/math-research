# Theory audit: Erdős 137 for k = 3..7 and powerful C(n, 4)

Fresh-context adversarial audit, 16 Dec 2026 (PKT). The auditor wrote new code from first principles in `audit/` and imports nothing from the packages except where a line says otherwise. The audit covers every reduction lemma between EMW and the finite searches for:

* `erdos-137-k3` (read only; already independently audited 26/26 in `erdos-137-k3-audit/AUDIT.md`);
* `erdos-137-k4`;
* `erdos-137-k6-cn4`.

Nothing under `/root/hobby/math-research` was touched. No heavy compute was run: the largest job was 51 CPU-s and 50 MB RSS.

## Verdict

**The mathematics is sound. No missed residue class, no wrong constant, no wrong covering search, and no counterexample below 10^6 were found.** Every class table was re-derived independently, and every bound reproduces to 10^-9 bits.

**One operational defect would block certification** (G1). It is not a mathematical gap. The post-run witness routine in both `verify.py` files cannot handle a term whose part prime to 30 is a large prime. A known member of the searched sets (a planted UQ solution at c ≈ 2^120) triggers it, so **`erdos-137-k6-cn4/verify.py all` will abort on the production logs** even though C(n, 4) is visibly not powerful there. The fix is in this directory: `audit/certify.py` produces rigorous Pocklington certificates, and `populate_results.py` calls it automatically.

There are also five honest caveats: G2 to G6 below.

| Item | Outcome |
|---|---|
| EMW citation, theorem numbers, hypotheses | PASS (E1 to E4) |
| Theorem 1: k = 5 and k = 7 need no search | PASS (zero residual classes mod 36 and mod 900, plus a robustness re-run) |
| k = 4 classes, centres, bounds, families | PASS (12 classes mod 72, worst bound 2^143.0749033) |
| k = 6 classes, centres, bounds, covering | PASS (256 classes mod 3600; every lift covered) |
| C(n, 4) classes, centres, bounds, covering | PASS (240 classes mod 432; every lift covered) |
| Lattice reduction lemmas (k3 Section 6, k4 Section 5, k6 Section 6) | PASS on a line-by-line reading (Section 6 below). The C++ solvers were **not** re-audited line by line |
| Brute force: C(n, 4) for n ≤ 10^6, and k-blocks for k = 3..7 with m ≤ 10^6 | PASS: the only powerful C(n, 4) is n = 4 (value 1); no powerful block |
| Post-run witness step | **DEFECT G1** (operational), fixed here |

## 1. The EMW dependency (E1 to E4)

**E1. Exact citation.** "EMW" is *Erdős-Mollin-Walsh*, not Evertse-Moree-Weger:

* OpenAI, *The Erdős-Mollin-Walsh conjecture and gaps in powerful progressions*, preprint dated December 14, 2026;
* repository `github.com/openai/math`, family 385 ("Beal's conjecture and powerful progressions");
* TeX source `erdos-137-k3/refs/EMW.tex`, sha256 `a6ae72988f22b0873eb662d173e20f0e939a14cfc46873d2794f2cd01e0a2a9a` (re-hashed by the auditor, it matches).

The preprint is **unrefereed, and its analytic part is not formalized**. Every result in this pipeline depends on it.

**E2. Theorem numbers, verified from the TeX.** Theorems share one counter with `[section]` numbering, and there is no `\appendix` before line 13015. The section "Heights of progressions and simple prime factors" (line 12958) is the 15th `\section`. Its environments in order:

| Number | Label | Line |
|---|---|---|
| 15.1 | `def:simple` (Definition) | 12976 |
| 15.2 | `def:weight` (Definition) | 12985 |
| 15.3 | `A:progression` (Theorem) | 13015 |
| 15.4 | `A:cut` (Theorem) | |

`I:main` = Theorem 1.1 (line 238) and `I:gap` = Theorem 1.2.

**E3. What is used, and by which result.**

| Result | EMW 1.1 (d = 1) | EMW 15.3 (b = √3, D = 1) | Columns $C_2$ used |
|---|---|---|---|
| A(3) | yes (even centre) | yes (odd centre) | 15.625 |
| A(4) | via A(3) (Cor. 3.3 restricts the classes) | yes | 14.22431, 13.1952, 13.3491 |
| A(5) | via A(3), A(4) | via A(4) | none new |
| A(6) | via A(3), A(4), A(5) | yes | all four odd-D columns |
| A(7) | via A(3..6) | via A(4), A(6) | none new |
| **C(n, 4)** | **no** | **yes** | all four odd-D columns |

**Sharpening (new).** The C(n, 4) theorem does **not** depend on EMW Theorem 1.1. Its local reduction has no sub-block exclusion, so it never invokes A(3) or A(4). It uses only:

* EMW 15.3;
* the *search outputs* of the k = 3 and k = 4 runs, whose completeness is a property of the enumeration and is EMW-free (k3 Theorem B).

The packages state "conditional on EMW 1.1 and 15.3" for C(n, 4), which is weaker than necessary. The manuscript states the sharper dependency.

Hidden dependency: EMW Theorem 1.1 for d = 1 is itself proved from 15.3 plus EMW's own computer enumeration (`refs/emw_supp/computations/`). That enumeration is part of the trust base of A(3) through A(7), but not of C(n, 4).

**E4. Hypotheses and constants of Theorem 15.3** (quoted from lines 12985 to 13034).

* The hypotheses are "coprime integers N > D > 0, either quadratic interval". There is no lower bound on N and no other hypothesis. We use N = c ≥ 2 and D = 1, so they hold.
* At b = √3 we have A = Y − R/6 = 2 − 19/(6√3) = A_0, so the left side is A_0 log W_*(N).
* The table entries are stated to be **rounded up** (line 13973, eq. `A:round`).

`audit/emw_c2.py` recomputes the λ_2 part of eq. `A:round`. For D even, the λ_2 terms cancel against (5R/6) log D, so the even-D entry 12.823642 is an upper bound for C(δ) itself. With that value, each odd-D entry satisfies C(δ) + λ_2(v_2(N)) log 2 < printed value:

| Column | Slack at b = √3 | Slack at b = b_* |
|---|---|---|
| v_2 = 0 | 3.7e-5 | 7.9e-6 |
| v_2 = 1 | 7.5e-6 | 4.4e-7 |
| v_2 = 2 | 1.0e-4 | 4.9e-5 |
| v_2 ≥ 3 | 6.6e-4 | 6.4e-6 |

Two independent anchors agree:

* EMW's own worked value, "between 14.8975195 and 14.8975196" (b = b_*, v_2 = 1), is reproduced: 14.897519563.
* The k3 audit's 15.62496 is reproduced: 15.624962979.

**Not reproduced:** C(δ) itself. It needs Θ for F = Q(√3), and the F = Q formula at line 1440 does not apply. So the even-D entry is taken on trust, exactly as EMW's own steps 1 and 2 take it.

## 2. Bounds (`audit/audit_classes.py` S1, 60-digit decimals)

A_0 = 0.17172414756618507905..., inside EMW's stated enclosure. All values are log_2 of the bound on W_*(c):

| (column, P(c), P(c²−1)) | Recomputed | Package value | Used for |
|---|---|---|---|
| (0, 1, 1) | 131.2693079766 | 131.269308 / 131.28 | k = 3; C(n, 4) odd powerful centre |
| (0, 3, 1) | 139.0711690867 | 139.0711691 | T families (k = 6, C(n, 4)) |
| (1, 6, 1) | 132.2260685469 | 132.226069 | UE |
| (1, 2, 3) | 143.0749032647 | 143.074904 | k = 4 worst |
| (3, 1, 3) | 130.7996314510 | 130.799632 | k = 4 |
| (2, 1, 3) | 129.5066812752 | 129.506682 | k = 4 |
| (1, 2, 1) | 124.4242074368 | 124.424208 | k = 4 E(2, 1) |
| (3, 3, 1) | 119.9507967331 | 119.950797 | UP, UQ |
| (2, 3, 1) | 118.6578465573 | 118.657848 | UP, UQ |
| (3, 1, 1) | 112.1489356231 | 112.148936 | VP, VQ; EMW 15.4 (112.15) |
| (2, 1, 1) | 110.8559854472 | 110.855986 | |
| (0, 1, 3) | 149.9200038045 | 149.920004 | C(n, 3) only (not used) |

EMW 15.4 also reproduces: d = 2 gives 127.346571 (paper 127.35).

## 3. Theorem 1: k = 5 and k = 7 need no search (`audit_classes.py` S2)

* Lemma 3.1(a), (b), (c) and Lemma 3.2 were re-proved by hand.
  * (a) needs only that p ≥ k divides at most one of k consecutive integers.
  * (c) uses (a) for p ≥ k and the hypothesis for p < k. That includes primes p with |S| ≤ p < k, which is correct.
  * 3.2: capping at 2 preserves "sum = 1".
* **Re-enumeration.** k = 5 mod 36 and k = 7 mod 900 both give **zero residual classes**.
  * As a robustness check the enumeration was redone with exact valuations over m = 1..216 (k = 5) and m = 1..27000 (k = 7), which cover higher 2-, 3- and 5-adic digits. Again zero.
  * Every locally powerful 5-block has a locally powerful sub-block of length 3 (18 classes) or 4 (10).
  * Every locally powerful 7-block has one of length 3 (242), 4 (114) or 6 (112). **k = 7 needs A(6) and never A(5)** in the shortest-sub-block sense, but the theorem as stated (A(3..6)) is correct.
* Sub-blocks start at m + s ≥ 1, so A(j) applies (A2 of the k4 self-audit). The Formal Conjectures form with n ≥ 0 adds only the block starting at 1, whose product is k!, and k! is never powerful for k ≥ 2 by Bertrand.

## 4. k = 4 (`audit_classes.py` S3)

* Residual classes mod 36 are {3, 9, 12, 21, 24, 30}, as stated. That gives 12 classes mod 72, and the designated centres, columns, P(c), P(c²−1) and bounds match PROOF.md Section 4 row for row.
* In every class the centre is even with 3 ∤ c.
* The worst class bound is 143.0749032647 < 143.074904 (K_E).
* **Covering.** Every class was lifted through 2592 values c' = c + 72t. For each lift, the search was recomputed from c's own factorization at 2 and 3, using B mod 12 via B' ≡ c' mod 24 for the 6-free parts. Every lift lands in a k = 4 key E(1,1), E(2,1), E(2,3), P(1,1), P(2,3), Q(1,1) or Q(2,3) whose K exceeds the class bound. No lift is uncovered.

## 5. k = 6 and C(n, 4) (`audit_classes.py` S4, S5)

**k = 6.**

* There are 256 residual classes mod 3600: the 128 classes mod 1800 of the harvest, each refined by v_2(c+1).
* Bound histogram (48, 64, 40, 40, 32, 32 classes at 139.07, 132.23, 130.80, 129.51, 119.95, 118.66) matches `logs/verify_classes.log` exactly.
* At every designated centre, v_5(c) ≠ 1 and v_5(c+1) ≠ 1. This is required for b_w | h and for κ, and it was checked on every lift.
* Every lift (2592 per class) is covered: TA, TB, UE, UP, UQ, or a k = 4 key with a large enough H.
* **No k = 6 class needs the k = 3 run or the V families.** That is consistent with the package.

**C(n, 4).**

* The local conditions are re-derived by hand (Lemma 3.3).
  * v_2(C(n, 4)) = 1 + v_2(multiple of 4) − 3, so the condition is v_2(multiple of 4) ≠ 3.
  * At 3, either one multiple of 3 with v_3 ≠ 2, or m ≡ 0 mod 3 and m + 3 ≡ 0 mod 3. In the second case one of the two has v_3 = 1, so the other must have v_3 ≥ 2.
  * Period 2^4 · 3^3 = 432 is correct. The caps (v_2 at 4, v_3 at 3) preserve both conditions exactly.
* There are 240 residual classes, and the histogram matches.
* Every lift is covered. The k = 3 run is used only in its S1 and S2a modes, **never S2b**. This is forced: S2b means v_2(c+1) = 3, so v_2(C(n, 4)) = 1 and C(n, 4) is not powerful.

**Small n.** C(4, 4) = 1, which is powerful under the convention 1 ∈ powerful (EMW, the k3 paper and Golomb all use it). C(5, 4) = 5, C(6, 4) = 15 and C(7, 4) = 35 are not powerful. The packages state "n ≥ 8", which is Granville's 3 ≤ k ≤ n/2 convention. The full statement is: **C(n, 4) is powerful iff n = 4 (for n ≥ 4)**. For n < 4, C(n, 4) = 0, which Formal Conjectures counts as powerful. The manuscript excludes it explicitly.

## 6. Lattice reduction lemmas (hand check)

These were checked line by line in k3 PROOF Section 6, k4 PROOF Section 5 and k6 PROOF_PLAN Section 6.

* **Divisor ideals, κ = 1.** For K_u = (u, η) with Tr η = 2 and u odd, K_u K̄_u ∋ u², 2u, so the product is uO. The order is irrelevant: η = 1 + hω ∈ Z[ω] ⊂ Z[θ]. OK in E, P, Q, U, V.
* **The prime above 3 (κ = 3).**
  * 3 ∤ h, B ≡ 2 mod 3, and 3 splits in Q(√−B).
  * In Z[θ], (3, 2θ) = Z3 + Zθ uses 3 | (1+B)/4. That is correct because B ≡ 2 mod 3, so 1 + B ≡ 0 mod 3, and 4 is invertible mod 3.
  * The sign normalization uses up conjugation, so both signs of x are searched. OK.
* **T families.** k3 Section 6 uses only that B is odd and squarefree and its class mod 4 or 8.
  * B = 3b_w ≡ 9 mod 12 gives B ≡ 1 mod 4 (S1). B ≡ 3 mod 12 gives B ≡ 3 mod 4 (S2).
  * S2b needs (1+B)/4 even. This holds since c ≡ 7 mod 8 and c ≡ B mod 8, because h is odd.
  * 3 ∤ M since κM ≡ 1 mod 3, so the short-vector filter gcd(m, 2B) = 1 remains valid. OK.
* **Two-lattice lemma, normal form, integrality, converse.** Verified as stated, including the τ = 2 converse in Z[θ]: Tr y = u = ±2 forces v even.
* **Cone test for target τ.** For j, k ≥ 1 and all f_i ≥ 0, f(ju+kv) ≥ f(u+v). So |f(u+v)| > τ excludes the open cone, and boundary rays are tested separately. OK.
* **Search ranges.**
  * T: c ≥ 3b_w³, B_max = 23,715,555.
  * UE: c ≥ 6b_w³.
  * UP and UQ: h is even, so c ≥ 12b_w³.
  * V: c ≥ 4b_w³.
  * k4 E: c ≥ 2b³. k4 P and Q: c ≥ 4B³.
  * All reproduced, as `run.py table` prints.

**Not re-audited:** the C++ (`search137k4.cpp`, `search_k6cn4.cpp`) line by line. The packages rely on:

* the verbatim generic part from the audited k = 3 solver;
* 119 + 22 exact set comparisons against independent brute force;
* full-height planted tests (75/75 relaxed, K = 139).

This audit adds only the witness-side pre-flight of Section 7.

## 7. Findings

### G1. Operational defect that blocks `verify.py all`: weak witness routine (FIXED HERE)

`rough_witness` in both `erdos-137-k4/verify.py` and `erdos-137-k6-cn4/verify.py` works as follows:

1. Trial-divide by primes up to 2·10^6.
2. Stop when p^5 exceeds the cofactor.
3. Return `None` if the primes run out.

So any term whose 30-rough part has no simple prime below 2·10^6 and exceeds (2·10^6)^5 ≈ 2^105 gets no witness. The commonest such term is a large prime.

**Concrete instance** (`audit/preflight_witness.py`, which uses the package's own `planted.py` and `verify.py`). There are 61 strict planted solutions, explicit members of the searched sets up to c ≈ 2^139, and the production run must find all of them. One of them:

* family UQ, B = 3, c ≈ 2^120;
* n = 1005965416935259005706408914025525250;
* C(n, 4) gets **no witness**, so `cmd_hits` raises `AssertionError: candidate solution or witness search too weak`.

The term n − 3 = 1005965416935259005706408914025525247 is prime. A Pocklington certificate is in `audit/preflight_witness.json` (also `python3 audit/certify.py selftest`): n − 4 = 2 · 409 · 22247 · 371999 · 1987849 · (rest), with factored part F > √(n−3). So v_{n−3}(C(n, 4)) = 1, and C(n, 4) is not powerful.

The other 361 checks on the planted set and all 81 checks on 41 Pell-orbit members of the k = 4 sets (up to 2^141) pass.

* **Consequence.** The production k6/cn4 run will contain this c, so `verify.py all` *will* fail. The production k = 4 run may fail too: it is the same routine, with hits up to 2^143.
* **Fix.**
  * `audit/certify.py` re-certifies any block or binomial the package routine leaves without a witness. It uses either a local 2-, 3- or 5-adic witness, or a prime q ≥ 7 (6-blocks) or q ≥ 5 (C(n, 4), 4-blocks) with v_q(term) = 1, together with a primality certificate for q:
    * deterministic Miller-Rabin with the first 13 prime bases for q < 3.3·10^24;
    * recursive Pocklington otherwise.
  * Every certificate is re-checked by `check_cert`, which needs no trust in the factoring code.
  * `populate_results.py` runs the package verifiers, parses the "without a witness" list, certifies each item, and reports PASS only if every item is certified.
* **If an item cannot be certified,** the item is reported as such. It is either a genuine counterexample, or a term needing ECM-class factoring (PARI `factor` and `isprime(.,1)` on Colab).

### G2. Operational: the k = 4 burst skips its tarball when `verify.py` fails

`erdos-137-k4/burst.sh` runs `python3 verify.py all logs/prod | tee ...` under `set -euo pipefail`. By G1 this is likely to exit non-zero, and then the `tar` and `sha256sum` steps never run.

**Before the Colab runtime is recycled, copy `logs/prod/`, `logs/prod-run.log` and `logs/prod-verify.log` off the box by hand.** `populate_results.py` accepts a bare log directory, so the tarball is not needed.

### G3. Tight constants: zero margin beyond EMW's printed table

Each production H is ⌈2^K⌉ with K equal to the class bound rounded up at 10^-6. The slack in bits:

| Search | Slack in bits |
|---|---|
| k4 E worst | 7.4e-7 |
| T | 9.1e-7 |
| UE | 4.5e-7 |
| UP, UQ | 2.7e-7 |
| V | 3.8e-7 |

In units of C_2, that is a tolerance below 10^-7. The k = 3 run, by contrast, had 0.72 bits (C_2 tolerance 0.087).

This is sound, because EMW states that the C_2 entries are rounded up (E4). But the k = 4 and k = 6/C(n, 4) results are conditional on the printed constants **exactly**. Any EMW revision that raises a v_2 ≥ 1 column entry by more than about 10^-7 invalidates the searched heights, and the searches would need re-running at a larger H. The cost grows like 2^{0.3ΔK}, so +0.1 bit costs about +2%.

**Recommendation.** If the runs are ever repeated, use K + 0.05.

### G4. Prior art and framing (correct the brief)

* **"C(n, 4): 100% open on erdosproblems.com" is not supported.** The `powerful` tag page (16 problems: #137, #364 to #367, #935 to #943, #1081, #1107) has no problem about binomial coefficients. The powerful-C(n, k) question is a literature problem (Granville, Mathematika 46 (1999); under abc only finitely many powerful C(n, k) with 3 ≤ k ≤ n/2; the only known example is C(50, 3) = 140²). The manuscript says exactly this.
* **erdosproblems #137 page (edited 15 Dec 2026).** It says: "This formalisation claims a proof of this stronger conjecture (and hence the predicted negative answer to the original question)", linking a conjectures.io result for the [Er82c] variant. That claim is abc-conditional, and conjectures.io rejected it as NOT_NOVEL (`priorart/conjio_137.html`).
  * The [Er82c] statement is for block lengths n ≥ n_0(k), so it does not settle any fixed small k.
  * The forum (ScottHughes) notes that abc implies "powerful only finitely often" for each fixed k. With openai/math family 383 (abc, 11 Dec 2026; also unrefereed) that finiteness is now claimed unconditionally, but with a non-effective-in-practice constant.
  * **The contribution here is the effective statement "never" for 3 ≤ k ≤ 7.** The manuscript must not claim more.

### G5. Validation coverage to confirm after the run

* `colab_burst.sh` does not run `src/planted.py check`; only the merge step does.
* The full-height relaxed planted test omitted fields B = 3 and B = 6, the most expensive ones. Their only full-height check is the strict `planted.py check` (61 solutions, including the B = 3 and B = 6 orbits).

`populate_results.py` runs `planted.py check` and makes it a hard gate.

### G6. Silent-pass hazard in `erdos-137-k6-cn4/verify.py all`

`cmd_hits(logdir, k4_hits=None, k3_hits=None)` checks only the new families' candidates when the two optional paths are omitted, and still prints `ALL CHECKS PASSED`. A run of `verify.py all LOGDIR` without the K4 and K3 paths therefore **does not** check the 6-blocks and C(n, 4) through the k = 3 and k = 4 candidates.

`populate_results.py` always passes both paths and checks the "distinct c from the k4 run" line is present.

### Documentation nits (non-blocking)

* `erdos-137-k4/README.md` says 38.5 CPU-h; `AUDIT.md` D1 says "40 to 110 CPU-h estimated". The measured figure is 38.5.
* PROOF_PLAN Theorem 2 lists A(3) and A(4) as hypotheses for part (b), C(n, 4). They are not needed (E3).
* `verify.py` `rough_witness` uses a floating-point cube test, `round(z ** (1/3)) ** 3 == z`. It is correct for the z < 2^150 that can occur: the absolute error is below 2^-3. It would break above about 2^160. Not reachable here.

## 8. Brute force (`audit/brute_small.py`, exact, no EMW, no lattice)

Range: m, n ≤ 10^6, which includes the requested n ≤ 10^5.

| Question | Result |
|---|---|
| Powerful C(n, 4), 4 ≤ n ≤ 10^6 | **only n = 4** (C(4, 4) = 1) |
| Powerful C(n, 3), 3 ≤ n ≤ 10^6 | n = 3 (1), n = 4 (4 = 2²), n = 50 (19600 = 140²) |
| Powerful m(m+1)...(m+k−1), k = 3..7, 1 ≤ m ≤ 10^6 | none |

The outputs are `audit/brute_small_1e5.json` and `audit/brute_small_1e6.json`.

Larger independent floors already exist in the record:

* `scan/small` to 3·10^6;
* k3 `verify.py direct` to 10^11 for odd centres;
* lefttosolve's #137 log: 10^10 for any width, and 10^16 for widths 3 to 17 (not replayed).

## 9. Reproduce

```
cd audit
python3 audit_classes.py          # S1-S6, ~6 s, prints AUDIT-CLASSES: PASS
python3 emw_c2.py                 # C_2 column consistency
python3 preflight_witness.py      # G1 pre-flight on planted solutions (imports the packages read-only)
python3 certify.py selftest       # the G1 certificate
python3 brute_small.py 100000     # 4 s; 1000000 takes 51 s
python3 field_counts.py           # number of fields Q(sqrt(-B)) per search family
```
