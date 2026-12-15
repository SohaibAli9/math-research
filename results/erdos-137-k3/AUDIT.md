# Independent audit: Erdős Problem 137, k = 3

**AUDIT: PASS 26/26. No blocking defect: no mathematical flaw, constant error, off-by-one, prime-2 gap or missed candidate found. 4 non-blocking documentation nits (§7).**

Auditor: a fresh-context Claude Opus 5.5 instance (model `claude-opus-5-5`) acting as referee. It had no
access to the sprint's conversation, only to its files. All audit code was written from scratch in this
directory and shares no code with `search137.cpp`, `brute137.cpp`, `run.py` or `verify.py`. The one
exception is `search137_relaxed.cpp`, a copy of the audited program with exactly one line removed (the
`b^3 | N` filter), used as the object under test. Date: 15 Dec 2026. Nothing in
`/root/hobby/math-research` was modified, and nothing was posted or opened anywhere.

Audited artifacts: `/root/hobby/math-research/results/erdos-137-k3/` (PROOF.md, src/, verify.py,
witnesses-K132.json, lean/) and the run logs in `/root/.local/share/vps-scratch/maths-sprints/erdos-137-k3/`
(`logs/K132/`, `hits-K132.txt`, `refs/EMW.tex`, sha256 `a6ae7298...a2a9a`, verified).

## Verdict in one paragraph

The deduction from EMW is sound: Theorem 15.3 with D = 1 applies with no hidden hypotheses, and the
cell C₂ = 15.625 (D odd, v₂(N) = 0, interval √3) is the right one and is consistent with EMW's own formula
(15.62496). So N b³ < 2^131.28 holds for every odd counterexample. The 2-adic split S1/S2a/S2b is complete,
and the lattice reduction and the C++ enumeration are correct on a line-by-line reading. The b ∈ [1024, 2^18]
weak spot is closed: the search program, with only its b³ | N filter removed, was rerun over every b in
[1025, 2^18] at the full height 2^132. Its 14,392 distinct relaxed solutions agree **exactly, in both
directions**, with two referees that share no method with it:
* a continued-fraction (Legendre) Pell solver: 12,129 solutions, 100% recovered;
* a sieve brute force: 400 values of b, 113 solutions, including 40 b values near 2^16-2^18 at full height.

The relaxed solutions reach N b³ = 2^131.996. Separately, the strict continued-fraction solver reproduces
**exactly the 54 candidates** for all b ≤ 2^18 (cube part ≤ 60) and finds nothing new for any b ≤ 2^22
(cube part ≤ 30). All 54 witnesses re-verify, and the Lean file compiles with standard axioms only and
faithfully transcribes EMW 1.1, EMW 15.3 and Theorem B. What remains conditional is exactly what PROOF.md
says: EMW is an unrefereed preprint, and the search is tested, not formally verified.

## Check table

| # | Check | Method (independent unless noted) | Result |
|---|---|---|---|
| 1 | EMW Thm 1.1 statement and its use (n = N even, d = 1) | read `I:main` | PASS |
| 2 | EMW Defs 15.1, 15.2 (P, T, E₊, W_*) | read l.12976-13000 | PASS |
| 3 | EMW Thm 15.3: hypotheses, column, cell C₂ = 15.625 at D = 1, odd N | read l.13015-13035, proof l.13780-13990 | PASS |
| 4 | Constants: A₀ enclosure; 15.625/(A₀ log 2) = 131.2693 < 131.28; EMW's C(δ)+R log 2 = 15.62496 < 15.625 | mpmath 60 digits + exact rationals (`constants_check.py`) | PASS |
| 5 | Valuation edge cases: P(N) = P(N²-1) = 1, v₂(N²-1) ≥ 3, N b³ ≤ W_*(N) | re-derived | PASS |
| 6 | Reduction lemmas 3.1-3.6 (prime-2 types S1, S2a, S2b, incl. v₂(N+1) ≥ 4) | re-derived | PASS |
| 7 | Lattice lemmas 6.1-6.5, indices, δ, normal form, S2b sign convention | re-derived | PASS |
| 8 | `search137.cpp` line by line: cases, bases, cones, Stern-Brocot, sign/norm tests, bounds, overflow | code reading | PASS |
| 9 | Job partition: 1415 logs cover b ∈ [1, 2²²], all a, all j-residues; every log `passed` | `audit_hits.py` (from file names) | PASS |
| 10 | Logs reproducible from the audited source | rebuilt from sha af96a127; 10 K=132 jobs byte-identical | PASS |
| 11 | Relaxed binary ≡ original except the b³ \| N filter | 6 jobs (20 strict hits): same f=±1 counts, strict = relaxed ∩ {b³ \| N} | PASS |
| 12 | Referee 1 (sieve brute force) correct | vs naive trial division, 22 values of b | PASS |
| 13 | Referee 2 (continued fractions) correct | vs Referee 1 with complete V, 10 values of b | PASS |
| 14 | Lattice == brute force, reduced heights, b ∈ [1025, 2^18] | 360 random b (2^24 ≤ hmax ≤ 2^28), 98 solutions, exact equality | PASS |
| 15 | Lattice == brute force, **full height K = 132** | 40 b (28 near 2^16-2^18 + 12 with known solutions), hmax up to 1.7·10^10, 15 solutions, exact equality | PASS |
| 16 | Relaxed full-height run over **all** b ∈ [1025, 2^18] | 160 jobs, 12,506 CPU s, 0 aborts, 29,068 rows recomputed, 14,392 distinct solutions | PASS |
| 17 | Pell/CF recovery, all 105,822 b ∈ [1025, 2^18], v ≤ 40 | 12,111 solutions: 100% recovered; lattice hits with v ≤ 40 == CF set | PASS |
| 18 | Pell/CF recovery, 1,500 sampled b, v ≤ 2500 | 405 solutions: 100% recovered; two-sided equality | PASS |
| 19 | Strict CF, b ≤ 1024, v ≤ 3000, full height | exactly the 54 candidates | PASS |
| 20 | Strict CF, b ≤ 2^18, v ≤ 60, full height | exactly the 54 candidates | PASS |
| 21 | Strict CF, **every** b ≤ 2^22 (1,699,889 values), v ≤ 30 | 50 pairs, all among the 54; all 50 candidates with v ≤ 30 found | PASS |
| 22 | 261 hit rows recomputed; merged file == union of logs; 54 distinct N re-derived (powerful, type, height) | `audit_hits.py`, sympy | PASS |
| 23 | Third term: odd(N-1) not powerful for all 54 | prime of exponent 1 (sympy isprime / factorint) | PASS |
| 24 | `witnesses-K132.json`: all 54 certificates (45 prime, 9 cofactor) | re-checked from scratch | PASS |
| 25 | Lean compiles, no sorry, axioms [propext, Classical.choice, Quot.sound] | Lean v4.36.0, 13 s | PASS |
| 26 | Lean hypotheses faithful to EMW 1.1, 15.3 and Theorem B; conclusion == FC k = 3 | line-by-line vs EMW.tex and FC `Full.lean` / `137.lean` | PASS |

## 1. EMW inputs, line by line against `refs/EMW.tex`

* **Theorem 1.1** (`I:main`, l.238): "Let n > d > 0 be integers. If n-d, n, n+d are powerful, then d ≥ 3."
  EMW counts 1 as powerful. Used with n = N even, d = 1. No hidden hypotheses. **PASS.**
* **Definition 15.1** (`def:simple`, l.12976): P(j) = product of p with v_p(j) = 1. **Definition 15.2**
  (`def:weight`, l.12985): T, E₊, W_* exactly as in PROOF.md §2 and in the Lean file. **PASS.**
* **Theorem 15.3** (`A:progression`, l.13015): hypotheses are only "coprime integers N > D > 0" and the
  choice of interval. There is no size condition: EMW reduce to the range `A:range` inside the proof
  (l.13780-13800, `A:range` at l.13799), so the statement holds for all coprime N > D > 0. With D = 1 and N ≥ 3 odd:
  coprime, D odd, v₂(N) = 0, so the column is `2 ∤ D, v₂(N) = 0` and the row b = √3 entry is
  **15.625**. That is the right cell: the table's columns are "2 | D" and four `v₂(N)` columns under
  "2 ∤ D".
* **Constants** (eq. `A:constants`, l.13004; `def:quadratic`, l.1476): R = 8β/3 - 1/β = 7/√3,
  Y = 2 - 2/β, A = Y - R/6, A₀ = A at β = √3, so the left side is A₀ log W_*(N).
  Re-derived at 60 digits: A₀ = 0.171724147566185..., inside EMW's stated enclosure.
* **The C₂ entry itself.** EMW's rounding rule (`A:round`, l.13974) says
  C(δ) + λ₂(0) log 2 < C₂ with C(δ) = R(log 72 + B + 4Θ + log2/6 + log3/2 + δ), Θ = -0.962,
  δ = 0.00009, λ₂(0) = R. Recomputed: **15.62496 < 15.625** (EMW's margin 3.8e-5; their even-D entry
  12.823642 also reproduces as C(δ) = 12.8236413). So the entry we use is consistent with EMW's own
  derivation.
* **Valuation edge cases.** P(N) = 1 because N is powerful. P(N² - 1) = 1 because N² - 1 is powerful:
  v₂(N² - 1) ≥ 3, and each odd prime divides exactly one of N ± 1 with exponent ≥ 2. EMW's proof
  states the same thing ("No factor 2 occurs in P(N² - D²) since N² - D² is either odd or divisible by
  8", l.13955). log D = 0. There is no gap between "1" and "2" here, and the N-odd versus N-powerful
  distinction is handled correctly.
* **Bound.** A₀ log W_*(N) < 15.625 gives log₂ W_*(N) < 131.2693 (exact rational check). Then
  N b³ ≤ W_*(N), since each p | b has exponent m ≥ 3 odd and weight 3.09 + 1.801(m-3) ≥ 3.09 > 3.
  So N b³ < 2^131.28 ≤ 2^132 follows with no hidden hypotheses. Slack: K = 132 tolerates any
  C₂ < 132·A₀·log 2 = 15.71197.
* **Numbering.** Section counter 15 and the shared theorem counter give def:simple = 15.1,
  def:weight = 15.2, A:progression = 15.3, I:main = 1.1. **PASS.**

## 2. Reduction and lattice argument (PROOF.md §§3-6), re-derived

* Lemma 3.1 (coprimality, the 2-adic sum v₂((N-1)(N+1)) ≥ 3), Lemma 3.3 (N = b h², b | h), Lemma 3.4
  (table mod 8) and Lemma 3.6 (every odd counterexample is S1, S2a or S2b, including the case
  e = v₂(N+1) ≥ 4 for b ≡ 7 mod 8, which goes to S2a) are all correct.
* Maximal orders: S1 Z[ω] (-b ≡ 3 mod 4); S2 Z[θ]. Ideals at 2: I = (2, 1+ω) with I² = 2O; 𝔮 = (2, θ)
  is an ideal exactly when (1+b)/4 is even, i.e. b ≡ 7 mod 8; γ ∈ 𝔮 ⇔ h ≡ 1 mod 4. All correct.
* Lemma 6.1 (K_u K̄_u = uO, K_u K_v = K_uv, the three principal identities) and Lemma 6.2 (EMW
  two-lattice lemma; q(t) = D, q(s) = E): correct. The table X, Y, β; X²Y³ = 2αO, γO, 4γO;
  indices a³, 2a², a³, a², 2a³, 2a²; δ = 4a⁶, a⁶, 4a⁶: all re-derived and correct.
* Normal form (F_A), (F_B): the conjugation argument is right in S1 (fixes I) and S2a (B → -B), and
  correctly *not* applied in S2b (it would swap 𝔮 and 𝔮̄), where both signs of B are searched. The
  bounds 3a² ≤ 4b and 3a² ≤ b and gcd(a, Tr g, c) = 1 are necessary conditions, so the loops include
  every J that occurs.
* Lemma 6.5 (converse) and the remark that an S2b row with v₂(N+1) ≥ 4 is a genuine S2a pair: correct.

## 3. Code audit of `src/search137.cpp` (sha256 af96a127..., the source that produced the logs)

Read line by line. Findings:

* **Prime-2 cases.** Family A: `Tt = 0, Nth = b`, J³ and I·J̄² with I = {2, 1+ω}, den 4a⁶, κ 2, filter 2b.
  Family B: `Tt = 1, Nth = (1+b)/4`, S2a with B > 0 only (J³, J̄², a⁶, κ 4, filter b), S2b for
  b ≡ 7 mod 8 with **both** signs of B (𝔮̄J³, 𝔮J̄², 4a⁶, κ 8, filter 2b), 𝔮̄ = (2, 1-θ). Matches §6.
* **Lattice bases.** HNF by Euclid on θ-coordinates with the index checked against the expected value
  at run time; Gauss reduction to -q(u)/2 ≤ q(u,v) ≤ 0. The cones (u, u+v), (u+v, v), (v, -u) are
  unimodular and cover the closed half-plane; consecutive generators have q(·,·) ≥ 0 (also CHECKed).
* **Stern-Brocot recursion.** `split` is the exact de Casteljau update of multilinear coefficients for
  the cones (R₀, R₀+R₁) and (R₀+R₁, R₁) (verified by hand for d = 2, 3). The sign test is valid because
  f vanishes on r distinct lines; the norm test because q(R₀+R₁) is the least norm in the open cone.
  Every ray is tested exactly once up to sign, and every primitive interior point is reached.
* **Short vectors.** j ≥ 1, k ≥ 0, gcd = 1 over the three cones covers every primitive vector up to
  sign; norms are monotone in k, so the loop break is valid; the j-residue split covers all j.
* **Bounds and overflow.** L_b = ⌊(⌊H/b³⌋ + 1)/κ⌋ is exact (U256 for b = 1; `hb_fast` re-derived);
  `cut` and `stop` are upper bounds with a 2^-40 relative margin; every hit is re-tested exactly.
  64-bit overflow throws and is retried in 128 bits; 128-bit overflow, subtraction and multiplication
  overflow abort. The U256 multiply carry logic was traced. All 1415 logs end in `passed`, so no job
  aborted.
* **Partition (`run.py`).** Re-derived independently from the 1415 log file names: both families cover
  b ∈ [1, 2²²] contiguously, a-blocks cover [1, a_max] contiguously with a_max recomputed, and every
  (b-interval, a-block) has all residues 0..nj-1.
* No defect found. Nits are listed in §7.

## 4. Closing the b ∈ [1024, 2^18] weak spot

PROOF.md §9.1 flags this honestly: at full height the only check there was the search itself, because
there are no strict pairs with b > 79 to recover. The audit closes it as follows.

**Key idea: the relaxed problem.** Drop b | h: find all odd h with n = 1 + b h² = κM, M powerful
(2-adic type as in Definition 3.5), N b³ ≤ 2¹³², N = b h². Sections 6 and 7 never use b | h except in
the final `b³ | N` test, so `search137_relaxed` (that one line removed, everything else byte-identical)
must find every relaxed solution. Relaxed solutions exist for every range of b, so agreement is now
**non-empty** evidence for the whole code path at large b and at full height.

**Referee 1, sieve brute force (`src/brute_relaxed.cpp`).** Segmented sieve over odd h with every prime
p ≤ P, the roots of b h² ≡ -1 mod p and their Hensel lifts mod p², to find every relaxed solution.
Survivors' cofactors have all primes > P and are < P⁵, so they are powerful iff 1, a square or a cube.
It was validated against naive trial-division factoring on 22 values of b.

**Referee 2, continued fractions (`src/cf_solver.py`, `src/cf_strict.py`).** With M = v³X² (v
squarefree), the relaxed equation is κv³X² - bh² = 1. Since 0 < X/h - √(b/κv³) < 1/(2√(κv³b) h²)
< 1/(2h²), Legendre's theorem makes X/h a convergent, so for fixed (b, v) the exact continued fraction
lists every solution. The strict version replaces b h² by b³ k². It was validated against Referee 1 on
10 values of b with V ≥ n_max^(1/3), where it is complete.

**Results.**

| Test | b | Height | Solutions | Outcome |
|---|---|---|---|---|
| Relaxed lattice run (`logs/relaxed/`, 160 jobs) | every odd squarefree b ∈ [1025, 2^18] | 2^132 | 29,068 rows; 14,392 distinct (S1 2,391; S2a 9,126; S2b 2,875; plus 1,629 S2b rows with v₂(N+1) ≥ 4, every one also found by S2a) | all rows recomputed exactly; none strict (consistent with the original run's zero hits there) |
| CF referee, all b | all 105,822 b, v ≤ 40 | 2^132 | 12,111 | 100% recovered; lattice hits with v ≤ 40 equal the CF set exactly |
| CF referee, sample | 1,500 b, v ≤ 2,500 | 2^132 | 405 | 100% recovered; two-sided equality |
| Brute referee, reduced | 360 random b | hmax 2^24 and 2^28 | 98 | exact equality per b and per type |
| Brute referee, full | 40 b: 16 just below 2^18, 8 in [2^17, 2^18], 4 just above 2^16, and 12 near 2^18 chosen because they have solutions | 2^132 (hmax up to 1.7·10^10) | 15 | exact equality per b and per type |

Coverage of the dangerous paths: relaxed solutions reach N b³ = 2^131.996 (1,456 rows above 2^128, so the
long-vector bound is tight at the top of the range), 7,529 rows have N > 2^64 (128-bit arithmetic), and
both long-vector degrees are exercised (r = 2: 22,419 rows, r = 3: 6,649). Every residue class b mod 8 is
covered. The CF union (12,129 distinct solutions) also reaches 2^131.996.

**Conclusion.** For b ∈ [1024, 2^18] at full height, `search137.cpp` recovers 100% of 12,129
independently generated Pell solutions, and agrees 100% with an independent brute force on 400 sampled
values of b. Since the strict search differs from the relaxed one only by a final divisibility test
(check 11), this closes the weak spot.

## 5. Re-verification of the 54 candidates and witnesses (`src/audit_hits.py`, sympy)

* 1415 logs: each ends in `passed X f1=.. retry=..` with X equal to the number of hit rows. The merged
  `hits-K132.txt` equals the union of the logs (261 rows, 138 distinct rows).
* Each row: mode matches b mod 4/8, b = ac - x² or 4ac - B², f = ±1, N + 1 = κ m^(5-r) q^r,
  N b³ ≤ 2^132, b³ | N, N = b h² with h odd and b | h, b squarefree.
* 54 distinct N. Each is powerful, (N+1)/κ is powerful with the stated 2-adic type (35 S1, 12 S2a,
  7 S2b by true type; the one N found by both S2a and S2b has v₂(N+1) ≥ 4), and N b(N)³ ≤ 2^132.
  The largest is N = 767367059973695908389028616715231006249 ≈ 2^129.17.
* Third term: for every N, odd(N-1) has a prime of exponent exactly 1. Trial division finds one for 48
  of them (p ≤ 54,121). The other 6 are settled by full sympy factorization with isprime on each factor.
  (This split differs from the witness file's 45/9 only because the audit's trial division does not stop
  at the fifth-root bound.)
* `witnesses-K132.json`: same 54 N, same modes; 45 prime certificates and 9 cofactor certificates
  (smooth part powerful with primes < bound, cofactor primes ≥ bound, cofactor < bound⁵, neither a
  square nor a cube) all re-verified.
* 9,795 individual assertions, all passing (`logs/audit_hits.log`).

## 6. Lean file (`results/.../lean/Erdos137K3.lean`, sha256 b6cea360...)

* Compiled a copy with Lean v4.36.0 against the existing Mathlib build (read-only): exit 0 in 13 s;
  `#print axioms Erdos137K3.erdos_137_k3` gives `[propext, Classical.choice, Quot.sound]`. There is no
  `sorry`, `axiom`, `admit`, `native_decide` or `implemented_by` (grep).
* `Nat.Full` and `Nat.Powerful` match `FormalConjecturesForMathlib/Data/Nat/Full.lean` (FC commit
  91804c04) verbatim. The conclusion `∀ n, ¬ (∏ x ∈ Finset.Ioc n (n + 3), x).Powerful` is the k = 3
  instance of the negation of FC's `erdos_137 : ∃ k ≥ 3, ∃ n, (∏ x ∈ Finset.Ioc n (n + k), x).Powerful`.
* `EMW_main` is a faithful transcription of Theorem 1.1 (natural subtraction is exact as d < n).
  `EMW_progression_sqrt3` is a faithful transcription of Theorem 15.3 on the β = √3 interval: same
  hypotheses (0 < D < N, coprime), same inequality, all five C₂ entries of the row, with P, T, E₊, W_*
  per Defs 15.1/15.2 (real powers via `rpow`; Lean decimal literals are exact rationals).
  `TheoremB` matches PROOF.md's Theorem B exactly. **PASS.**
* The proposed FC variant statement (`drafts/formal-conjectures-137-PR.md`) was also typechecked
  (`lean/FCVariantCheck.lean`).

## 7. Defects and nits

**Blocking defects: none.**

Non-blocking nits for PROOF.md and the README before publication:

1. PROOF.md §8 and LEAN_PLAN.md give the Lean sha256 as `8f6ed1c4...`. That is the sprint copy. The
   copy in `results/` was later converted to the `module`/`public import` header (only the first 8 lines
   differ) and has sha256 `b6cea360...`. Update the hash, or note both.
2. PROOF.md §9.1, last bullet: the "weak evidence" caveat for b ∈ (1024, 2^18) can now point to this
   audit (§4 above).
3. "Largest candidate ≈ 2^129.2" is 2^129.17. Fine as rounded; the paper says 2^129.17.
4. EMW's rounding margin for C₂ = 15.625 is only 3.8e-5 above their own formula. That is EMW's claim,
   not ours, and our K = 132 tolerates C₂ up to 15.71197. Worth one sentence in the trust-base section
   (included in the paper).

## 8. Reproduction

```
cd /root/.local/share/vps-scratch/maths-sprints/erdos-137-k3-audit
g++ -O2 -std=gnu++17 -march=native src/search137_orig.cpp -o bin/search137
g++ -O2 -std=gnu++17 -march=native src/search137_relaxed.cpp -o bin/search137_relaxed
g++ -O2 -std=gnu++17 -march=native src/brute_relaxed.cpp -o bin/brute_relaxed
uv venv .venv && VIRTUAL_ENV=.venv uv pip install sympy mpmath
.venv/bin/python src/audit_hits.py                 # 54 candidates, witnesses, partition
.venv/bin/python src/constants_check.py            # EMW constants
python3 src/naive_check.py; python3 src/cf_selftest.py
python3 src/xcheck_brute.py reduced 300 24 137     # and: reduced 60 28 4242; full <b...>
python3 src/relaxed_jobs.py > data/relaxed_jobs.txt && ./src/run_relaxed.sh   # ~3 CPU-h
python3 src/cf_solver.py all 40 data/cf_all_V40.txt; python3 src/cf_solver.py sample 1500 2500 99 data/cf_sample_V2500.txt
python3 src/cf_strict.py 1024 3000 ...; python3 src/cf_strict.py 262144 60 ...; python3 src/cf_strict.py 4194304 30 ...
.venv/bin/python src/compare_relaxed.py
./src/repro.sh; ./src/equiv_check.sh
```

Logs for every run are in `logs/`; data in `data/`; the preprint in `paper/` (`PROOF.pdf`); outbound
drafts in `drafts/` (not posted).
