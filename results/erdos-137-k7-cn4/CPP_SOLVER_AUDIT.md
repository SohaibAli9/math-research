# C++ solver audit: `search137k4.cpp` and `search_k6cn4.cpp`

Fresh-context adversarial audit, 16 Dec 2026 (PKT). It closes the one trust gap that `THEORY_AUDIT.md` Section 6 left open: the C++ was not read line by line.

* **Scope.** Every line of:
  * `erdos-137-k4/src/search137k4.cpp` (560 lines, sha256 `f65d0ebe...40d2`);
  * `erdos-137-k6-cn4/src/search_k6cn4.cpp` (560 lines, sha256 `117cffca...cb`);
  * the drivers that call them (`src/run.py`, `verify.py` log parsing, `burst.sh`, `colab_burst.sh`);
  * for comparison, the audited k = 3 solver `erdos-137-k3/src/search137.cpp`.
* **Isolation.** No package file was modified; the hashes were checked before and after the test run. All builds and patched copies live in `audit/cpp_bin/`. The test code shares no code with the packages.
* **Compute.** About 3.5 CPU-min in total; peak RSS 155 MB.

## Verdict: **PASS WITH MINOR NOTES**

**No soundness bug and no boundary off-by-one was found.** Each search returns exactly its documented set, plus two documented supersets that `verify.py` filters out.

| Check | Result |
|---|---|
| Exact-integer height comparison (no floating point near the 10^-6-bit G3 margin) | PASS (static) |
| Overflow: every add and multiply is checked; the 64-bit path retries in 128 bits; 128-bit overflow aborts | PASS (static, plus forced-path builds) |
| Loop bounds, cone and height stops, Lb formula, early exit | PASS (static, plus boundary tests and mutants M1, M2) |
| Congruence filters, B classes, squarefree sieve, conjugate symmetry | PASS (static, plus mutants M4, M5) |
| Hit reporting and completion markers | PASS: no silent-drop path |
| Differential vs an independent exact Python enumerator, 35 runs | **35/35 identical, 0 false negatives, 0 unexplained rows** |
| Boundary at the exact ceiling H = c·bw³ and at H − 1, and exact B endpoints | **69/69 PASS** |
| Production-height planted solutions (2^88 to 2^140, using the production H) | **13/13 PASS** |
| CLI partition (j-slices, a-blocks, B-intervals reunite) | 4/4 PASS |
| Never-exercised paths forced on (256-bit coefficients, i128-only visit, exact `max_root`) | 5/5 identical to the normal build |
| Mutation power check | 4 of 5 planted bugs caught. The 5th sits on a branch that never fires (N3) |

Four minor notes follow (N1 to N4). None affects the correctness of a completed production run. N1 and N2 concern log provenance.

## 1. Static audit, line by line

Line numbers are k4 / k6.

### 1.1 Provenance of the generic part

* k4 lines 24 to 239 are byte-identical to the audited k = 3 solver (`diff` against `search137.cpp`). That covers:
  * overflow-checked arithmetic;
  * `ExactDiv`, U256, the quadratic order;
  * `Lattice` with Gauss reduction;
  * `products` and `powgens`.
* k6 lines 24 to 305 are identical to k4. Only the header comments differ (lines 1 to 23).
* Code that is new relative to k = 3:
  * the target-2 cone test (385 / 384);
  * the S256 wide-coefficient path (264 to 305, 417 to 421 / 414 to 418);
  * the U256 `Lb` from a decimal H (469 to 475 / 467 to 473);
  * the parity filter (349 / 349);
  * the family loops in `main` (489 to 560 / 488 to 560).

  All of it was read and tested below.

### 1.2 Integer widths and floating point (the G3 concern)

The 10^-6-bit margin of G3 is never touched by floating point. The production H is an exact integer: `run.py` computes ⌈2^K⌉ by exact rational bisection. The auditor recomputed every H independently with 150-digit `Decimal`, and all 11 match `run.py table`.

Inside the solver, every decision that can *exclude* a solution uses exact integers:

* `Lb = ⌊(⌊H / bw³⌋ + 1) / κ⌋` uses U256 `divmod_small` (469 to 473 / 467 to 471). Then κM − 1 ≤ ⌊H/bw³⌋ ⇔ M ≤ Lb, which is exact.
* `hit()` computes M = F·q^r in U256 with an overflow flag and compares `cmp(M, Lb) > 0` exactly (343 to 344).
* bw³ | c is checked by three exact `divmod_small` steps (352).

Floating point appears only in quantities that may *overestimate*:

* `cut` (484 / 483) is ≥ ⌊Lb^{1/5}⌋, computed as `powl(Lb, 0.2)·(1 + 2^-40) + 1`.
* `stop_for` (398 to 404 / 395 to 401) returns `est·(1 + 2^-40) + 1`. The long double error is a few ulp, about 2^-63 relative.
  * If long double were only a 53-bit double (MSVC, Apple arm64), the error 2^-52 would still sit below the 2^-40 cushion.
  * When Lb ≥ 2^128 it switches to `max_root`, which is exact, verified by U256 `ok()`.
* An overestimate only enlarges the search, and `hit()` re-checks exactly. Builds use no `-ffast-math`.

Widths:

* i64 `a·c`, `Bp²`: B < 2^26, so safe.
* `a^6·δ0` in i128: a < 9500, so below 2^84.
* Short norm m ≤ cut < 2^29.
* `factor = m^(5−d)` < 2^87, checked with `ml`.
* Coefficients `c.x·TA + c.y·TB`:
  * the overflow builtins send any overflow to the exact S256 path;
  * `uabs128` aborts above 2^126;
  * `sdiv_exact` checks every remainder and that the quotient is below 2^126.
* `visit` in i64 throws `Narrow` on any overflow, or when stop ≥ 2^61; the caller re-runs in i128. In i128 it aborts.
* `ExactDiv` checks that the low bits are zero and multiplies back. The Newton inverse from x = o is correct to 3·2^7 ≥ 128 bits.
* **There is no path on which an overflow wraps silently.**

### 1.3 Loop boundaries and stops

* **Short vectors** (450 to 453 / 447 to 450).
  * `j·j·q(u) <= cut` and `m > cut → break` are inclusive.
  * Only primitive (j, k) with j ≥ 1 and k ≥ 0 per cone, and the cones (u, u+v), (u+v, v), (v, −u) cover a half-plane. The rays are the j = 1, k = 0 points, and −u ≡ u up to sign.
  * The jj/nj slicing `j ≡ jj+1 (mod nj)` partitions j ≥ 1. Tested.
* **Long side** (425 to 429, 388 / 422 to 426, 387).
  * `qu > stop` skips a cone and `q(u+v) > stop` stops a subtree. Both are valid because the cross term q(u,v) ≥ 0 is kept (CHECK at 233), which gives q(ju+kv) ≥ q(u+v) ≥ q(u).
  * Every ray is tested before its cone. The Stern-Brocot recursion `visit` reaches each primitive interior point exactly once, as the u+v of one sub-cone, and visits both children (loop plus recursion, 391 to 392).
* **Height** (344): M = Lb is accepted.
* **Early exit** (482 / 480): it skips a field only if κ·Lb − 1 < B·bw², the smallest possible c (c = B h², bw | h). The relax build uses c ≥ B. Correct.
* **Ideal classes** (508 to 513, 531 to 538 / 527 to 547).
  * Every primitive reduced form is enumerated: 3a² ≤ 4B (disc −4B) or 3a² ≤ B (disc −B); x over a full residue system mod a; c ≥ a; gcd(a, 2x, c) = 1 (resp. gcd(a, B', c) = 1).
  * Duplicates such as a = c only cost time.

### 1.4 Filters and symmetry

* **`gcd(m, filt) > 1 → skip`** (407 / 404). Short norms divide M = (c+1)/κ, and M is coprime to B, so the filters are necessary conditions:
  * `2B` where M is odd: k4 all; k6 S1, S2b, U, V;
  * `6B` where 3 ∤ M: k4 k3;
  * `B` for S2a, where M may be even.
* **Conjugate symmetry** (`x >= 0`, `Bp > 0`) is used only where conjugation maps the sub-search to itself:
  * k4 k1 and k1b;
  * k6 S1, because I = (2, 1+w) is ramified and conjugation-invariant;
  * k6 S2a, U and V.

  The asymmetric sub-searches run on every x: k4 k3 (the prime p over 3) and k6 S2b (the prime q over 2). Both choices are correct.
* **Cone test for target 2** (380 to 385). When the coefficient signs are constant, |f(ju+kv)| ≥ |f(u+v)|, so the cone is pruned only if |f(u+v)| > 2. That is correct and conservative.
  * For target 1 the immediate `return` is EMW's test. It is valid because |f(u+v)| = 1 with constant signs would force one nonzero end coefficient. That makes f = ±j^d, which needs u, v to be Q-dependent: impossible.

### 1.5 Reporting

* Each hit is a `printf` line on stdout before the final `passed N ...` line.
* `die()` flushes stdout, then calls `abort()`: non-zero exit and no `passed` line.
* `run.py run_job` runs with `check=True` and then asserts three things:
  * the last line starts with `passed`;
  * the hit count equals the number of `hit` lines, which equals `lines − 1`;
  * the log is written atomically (tmp file, then `os.replace`) only after success.
* An OOM kill or timeout raises an error. A `Narrow` retry can print a hit twice; that is harmless and counted consistently.
* **A hit cannot be dropped silently.**

### 1.6 CLI

* `parse_dec` is strict.
* `atoll` accepts trailing garbage (`12x` becomes 12), but every value is range-checked by the CHECK at 496 to 498 / 495 to 497. The arguments come only from `run.py`.
* Family strings are validated.
* The job partition (B intervals 1 to Bmax, a-blocks 1 to amax, all jj) is re-checked by `verify.py partition`, which the auditor read.

## 2. Dynamic tests (`audit/diff_test_cpp.py`)

**Reference.** An exact Python enumerator in the opposite direction from the package brute force:

1. Generate every powerful M = a²b³ (b squarefree) up to (H+1)/κ.
2. Set c = κM − 1.
3. Keep c if c = B h² for a squarefree B of the family, with:
   * the parity of the family;
   * the M condition: odd, or 3 ∤ M;
   * bw | h (not in the relax build);
   * c·bw³ ≤ H.

The class definitions were re-derived from PROOF.md Section 5 and PROOF_PLAN.md Section 5:

* k4: B mod 4 by family; B mod 3 and κ by sub-search; b is the odd part of B.
* k6: B mod 12 by family; bw = B / gcd(B, 6).

**Solver rows.** Every solver row is re-verified algebraically:

* c + 1 = κ m^(5−r) q^r;
* membership in its set.

The only non-member rows allowed are the two documented supersets (k4 k3 with 3 | M; k6 S2b with v2(c+1) > 3).

Results are in `audit/diff_test_cpp.json` and `audit/diff_test_cpp.log`, plus quick mode in `*_quick.json`: **128/128 PASS**.

| Test | Coverage | Result |
|---|---|---|
| Strict differential, H = 2·10^11 + 3 (deliberately not a power of 2) | k4 E, P, Q with all three sub-searches; k6 TA, TB, UE, UP, UQ, VP, VQ | 10/10 identical sets |
| Each k4 sub-search alone at distinct heights (H/3, H/5, H/7, others 0) | 9 runs | 9/9 |
| Relax differential (bw³ \| c dropped), H = 3·10^9 + 19 | all 10 families | 10/10 |
| Medium discriminants, B ∈ [1500, 1800], relax, H = 10^11 + 3 | k4 E, Q; k6 TB, UE, VQ, TA | 6/6 |
| Boundaries: largest and smallest reference hits per family. H = c·bw³ with B = [B, B] must be found; H = c·bw³ − 1 must not; B ∈ [B+1, B+9] and [B−9, B−1] must not; [B−3, B] and [B, B+3] must be found | 69 cases, incl. c = 2 (k4 E k3, M = 1) and c = 3 (TB S2a) | 69/69 |
| CLI partitions: union of 7 j-slices, of a-blocks of width 2 and of B-intervals of width 5 equals the whole run | k4 E, Q; k6 TB, UQ | 4/4 |
| Forced paths: patched copies with the S256 coefficient path always on, i128-only `visit`, and `max_root` always used, compared with the normal build | k4 E, Q; k6 TA, TB, UQ (`wide` = 76 to 1071 per run) | 5/5 identical |
| **Production-height plants.** Pell orbits c = B h², c + 1 = κ s³ y², at the production H itself, then at H = c·bw³ (must be found) and at H = c·bw³ − 1 (must not be), with B = [B, B] and slice jj = 0 of nj = 1024 | k4 E k1 (2^109.9), E k3 (2^140.2), E k1b (2^120.1), P k1 (2^102.1, s = 5), Q k1 (2^118.3); k6 TB S2a (2^138.6), UE (2^130.3), UP (2^101.4), UQ (2^119.6), VP (2^88.3), VQ (2^112.0, relax), TA S1 (2^126.7, relax, s = 5), TB S2b (2^121.3, relax, s = 5) | 13/13 |

**Paths exercised by the production-height plants.**

* The `!lb_fits` / exact `max_root` path, wherever Lb ≥ 2^128:
  * E k1: about 2^136;
  * E k3: about 2^141.5;
  * TB S2a: about 2^137;
  * UE: about 2^132.
* The `Narrow` retry path fires there (`retry` = 1 to 8).
* The UQ plant c ≈ 2^119.6 is the same c as the G1 witness instance in `THEORY_AUDIT.md`.

There is **no Q/k3 plant**. With c even, M = (c+1)/3 ≡ 3 (mod 4), so M is never a square, and no base with a small cube part exists (searched B < 600, h < 20000). Q/k3 is covered by the differential runs.

**Mutation power check** (`audit/mutation_check.py`, `audit/mutation_check.log`). Five single-line bugs were planted in patched copies:

| Mutant | Caught? |
|---|---|
| M1: `cmp(M, Lb) > 0` changed to `>= 0` (height off-by-one) | caught by 52 tests |
| M2: drop the `+1` in Lb | caught by 52 tests |
| M3: target-2 prune `>` changed to `>=` | **not caught** (see N3) |
| M4: k4 symmetry `x >= 0` changed to `x > 0` | caught by 6 tests |
| M5: k6 symmetry `x >= 0` changed to `x > 0` | caught by 20 tests |

## 3. Notes (non-blocking)

**N1. Logs do not record H (provenance).**

* `run.py` names a log `FAM-al-ah-Bl-Bh-jj-nj` without H, and the `passed` line does not print H. `run_job` reuses any existing log of that name.
* So a log produced at a smaller H (a test run copied into `logs/prod`) would be accepted by `run.py`, `verify.py` and `populate_results.py`. `verify.py` checks only c·bw³ ≤ H_prod, an upper bound.
* The G5 planted gate catches this only for jobs that contain a planted solution.
* **Fix (for any re-run):** print H, plus `H11 H23 H21` for k4, in the `passed` line, and assert it in `verify.py hits` and `populate_results.log_stats`. Until then, confirm that `logs/prod` was created empty by the production burst. The burst scripts write only there.

**N2. `verify.py hits` does not check that all job logs are present.**

* It globs whatever `*.txt` exist, so a missing shard passes `verify.py all`.
* `populate_results.py` gates on `jobs_missing == 0` and no unfinished logs, so the paper pipeline is safe. This is analogous to G6: do not certify from `verify.py all` alone.

**N3. The target-2 equality branch is dead in practice.**

* The branch is line 385 / 384 in the case |f(u+v)| = 2 with constant signs.
* `audit/sceq_probe.py` (`audit/sceq_probe.log`) counted it in 8 runs: Q, UQ and VQ, strict and relax, up to H = 10^12, plus two production-height runs. It counted **0** occurrences, which is why M3 is not observable.
* The shipped `>` is the provably correct conservative choice (Section 1.4), so this is a test-power limit, not a defect.

**N4. Two paths never fired in any package test, nor in natural runs** (`wide=0`, and `max_root` only for Lb ≥ 2^128):

* the 256-bit coefficient path;
* the exact `max_root`.

Both are now verified by the forced-path builds and the production-height plants. Also, k4 builds with `-march=native` and k6 with `-march=x86-64-v2`. Neither uses fast-math, so long double semantics are unchanged.

## 4. Residual trust

* The differential tests are exhaustive only up to H ≈ 2·10^11 strict and 3·10^9 relax (10^11 in the B-band).
* At the production heights the evidence is:
  * 13 planted orbit points in single fields (slice 0);
  * the package's 75/75 relaxed plants at K = 139;
  * the static argument that each stop and filter is a sound overestimate.
* A bug that appears only at large heights *and* only off the paths exercised here would need a code path that depends on the magnitude of H. The only such switches are:
  * i64 to i128 (`Narrow`);
  * the narrow-to-wide coefficient path;
  * `lb_fits` to `max_root`.

  All three were forced on and shown identical.
* The mathematical lemmas behind the lattices remain as audited in `THEORY_AUDIT.md` Section 6. That includes the claim that short vectors are primitive; the tests agree with it empirically.

## 5. Reproduce

```
cd audit
python3 diff_test_cpp.py          # 128 tests, ~3 min wall, ~1.6 CPU-min incl. 8 g++ builds, 155 MB
python3 diff_test_cpp.py quick    # 111 tests, ~2 min wall
python3 mutation_check.py         # ~1.2 CPU-min; M1, M2, M4, M5 caught, M3 see N3
python3 sceq_probe.py             # ~20 CPU-s; equality-branch counts
```
