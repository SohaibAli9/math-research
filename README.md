# Math research

Unrefereed proofs, counterexamples, and reproducible verification suites for open mathematical conjectures, curated by Sohaib Ali.

Each result on `main` links to its source, proof or counterexample, and independent adversarial audit. The individual reports describe which checks can be replayed and which inputs they assume. Both Lillo and Rosas Conjecture 6.9 and Kourovka Notebook Problem 20.52 are fully verified in Lean 4 (zero `sorry`, zero `native_decide`, standard axioms only). For Kourovka Notebook Problem 20.51, Lean 4 verifies two restricted ranges for odd `t`, namely `3 < t < 10^5` and `t >= 30 * 9^(10^10)` (zero `sorry`, zero `native_decide`, standard axioms only), while the intervening range `10^5 <= t < 30 * 9^(10^10)` is covered only by the separate informal computer-assisted argument. None of these results have external human peer review yet.

## Solved conjectures

| Problem | Source | Verdict | Audit & Lean status | Proof & checks |
| :--- | :--- | :--- | :--- | :--- |
| **Kourovka Notebook Problem 20.52** (D. MacHale) | [Kourovka v51](https://arxiv.org/abs/1401.0300v51) · [FormalConjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_52.lean) | **Disproved** (`m = 16,384` impossible; all other powers of two realized, including `2^34` and `2^64`) | **Lean 4 verified** ([Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000152), `formal-complete`, zero `sorry`, zero `native_decide`, Feit-Thompson-free, standard axioms) · Cross-provider + GAP audit PASS (24/24) | [Overview](results/kourovka-20-52/README.md) · [Proof](results/kourovka-20-52/PROOF.md) · [PDF](results/kourovka-20-52/Kourovka.pdf) · [Lean 4](results/kourovka-20-52/FORMALIZATION.md) · [Audit](results/kourovka-20-52/OPUS_AUDIT_20_52.md) |
| **Kourovka Notebook Problem 20.51** (D. MacHale) | [Kourovka v51](https://arxiv.org/abs/1401.0300v51) · [FormalConjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Kourovka/20_51.lean) | **Proved** (every odd `t > 3` is `k(G)` for a finite non-abelian odd-order group; even supersolvable & metabelian) | **Lean 4 partial** ([Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000022), odd `3 < t < 10^5` and `t >= 30 * 9^(10^10)`, zero `sorry`, zero `native_decide`, standard axioms; intervening range `10^5 <= t < 30 * 9^(10^10)` covered only by the separate informal computer-assisted argument) · Cross-provider audit PASS (20/20, see replay note below) | [Overview](results/kourovka-20-52/README.md) · [Proof](results/kourovka-20-52/CLASS_THEOREM.md) · [PDF](results/kourovka-20-52/Kourovka.pdf) · [Audit](results/kourovka-20-52/OPUS_AUDIT_20_51.md) |
| **Lillo and Rosas Conjecture 6.9** | [arXiv:2612.18870v1](https://arxiv.org/abs/2612.18870v1) (Dec 11, 2026) | **Disproved** (134-vertex tree with two adjacent rootings having identical expected bonsai counts at every order, plus infinite family for all `n >= 164`, `n = 2 mod 6`) | **Lean 4 verified** ([Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000151), `formal-complete`, zero `sorry`, standard axioms) · Cross-provider audit PASS (74/74) | [Overview](results/bonsai-trees/README.md) · [Proof](results/bonsai-trees/PROOF.md) · [PDF](results/bonsai-trees/PROOF.pdf) · [Lean 4](results/bonsai-trees/FORMALIZATION.md) · [Audit](results/bonsai-trees/OPUS_AUDIT.md) |

### Quick reproduction

**Lillo and Rosas Conjecture 6.9 (Lean 4 kernel-verified + ~2-second Python check):**

```bash
# Lean 4 formal verification (zero sorry, standard axioms only)
cd lean && lake exe cache get && lake build Bonsai69

# Standalone Python check
cd ../results/bonsai-trees
python3 verification/verify.py
python3 verification/audit.py
python3 verification/identity.py
```

**Kourovka Problem 20.52 (Lean 4 kernel-verified + ~15-second Python check):**

```bash
# Lean 4 formal verification (zero sorry, zero native_decide, standard axioms only)
cd lean && lake exe cache get && lake build Kourovka2052

# Standalone Python check
cd ../results/kourovka-20-52
python3 verification/verify.py
python3 verification/replay.py
python3 verification/compare.py
python3 verification/solvability.py
```

**Kourovka Problem 20.51 (Lean 4 restricted-range theorems + smoke test and full replay instructions in `results/kourovka-20-52/README.md`):**

```bash
# Lean 4 formal verification of odd 3 < t < 10^5 and t >= 30 * 9^(10^10)
cd lean && lake exe cache get && lake build Kourovka2051

# Standalone Python smoke test for the separate informal computer-assisted proof
cd ../results/kourovka-20-52
python3 -u verification/reproduce.py --quick
```

*Replay scope note for Kourovka 20.51:* All range stitchings, class-number formulas, 148,583 `SWEEP` cells, 64 `SKEW` intervals, 280 endpoint inequalities, `LARGE` tables, primes up to `10^9`, and 14,000 sampled `FIELD` targets were independently replayed in [OPUS_AUDIT_20_51.md](results/kourovka-20-52/OPUS_AUDIT_20_51.md). Three multi-hour C++ sweeps (primes up to `10^11`, exhaustive rectangle marking, and the `FIELD` interval union for `n = 6..9`) were verified by the author's byte-for-byte replay logs plus independent code audit and sampling rather than re-run end to end during audit.

## Wang and Zhang Conjecture 2 at four qubits and level five

**Theorem.** `C_5(4) ⊆ GSC(4)`. [Manuscript PDF (30 pages)](results/quantum-semiclifford-4q/manuscript/paper.pdf) ([LaTeX](results/quantum-semiclifford-4q/manuscript/paper.tex)). [Case (i)](results/quantum-semiclifford-4q/CASE1_REPORT.md) gives a Pauli pair. Clifford normalization reduces the gate to one control, where [Case (ii)](results/quantum-semiclifford-4q/CASE2_REPORT.md) applies [Theorem E](results/quantum-semiclifford-4q/REPORT.md) and [Theorem F](results/quantum-semiclifford-4q/F31_REPORT.md). The [complete informal proof](results/quantum-semiclifford-4q/README.md) passed a [cross-provider audit](results/quantum-semiclifford-4q/OPUS_ADVERSARIAL_AUDIT.md) with minor notes. [The general conjecture](https://arxiv.org/abs/2610.06402) remains open for four qubits at levels `k ≥ 6`.

The proof depends on Wang and Zhang's Gaussian certificates, cited hand theorems including the diagonal criterion, and Theorem E's 29,445,792-configuration level-five enumeration. [Lean 4 verifies nine targets](results/quantum-semiclifford-4q/README.md#lean-4-scope) ([Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000038)) covering all five cases of Lemma P for every qubit count, 32nd-root pattern realizability and three conceptual Lemma F theorems. Theorem E, the operator layer and induction of Theorem F, both cases and the full inclusion remain informal.

## Standalone Lean 4 formalizations

- **22-vertex graph with quantum chromatic number 3 and chromatic number 4 (J. Zeiss, Hexagon 2612.00421v1, Prop. 6.1):** [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000176) · [Challenge](lean/ChallengeQChrom22.lean) · [Proof](lean/QChromF22.lean) · [Metadata](lean/palomar/qchrom-22/formalization.yaml). Independent Lean 4 kernel verification (zero `sorry`, zero `native_decide`, standard axioms) that `F22` (22 vertices, 42 edges) has `chi_q(F22) = 3` and `chi(F22) = 4`.

## Conditional and computational results

- **Erdős Problem #137 (`k = 3..7`) and powerful `C(n, 4)` (conditional on EMW):** [Overview](results/erdos-137-k7-cn4/README.md) · [Manuscript PDF](results/erdos-137-k7-cn4/paper.pdf) · [Theory audit](results/erdos-137-k7-cn4/THEORY_AUDIT.md) · [C++ solver audit](results/erdos-137-k7-cn4/CPP_SOLVER_AUDIT.md) · [Companion `k = 3`](results/erdos-137-k3/). Assuming Theorems 1.1 and 15.3 of the unrefereed December 14, 2026 OpenAI Erdős-Mollin-Walsh preprint, settles `k in {3, 4, 5, 6, 7}` (`k = 5, 7` search-free; `k = 4` and `k = 6` / `C(n, 4)` via 215+ CPU-h audited lattice enumerations) and shows `C(n, 4)` is powerful only for `n = 4` (using Theorem 15.3 alone). Unrefereed.
- **Optimization Constants `3e` and `51a` lower bounds:** [Archive & verifiers](results/optimization-constants-3e-51a/README.md) · [3e proof](results/optimization-constants-3e-51a/PROOF3.md) · [51a proof](results/optimization-constants-3e-51a/PROOF51.md). Exact stdlib Python verifiers (`verify3.py`, `verify51.py`, `controls.py`) plus axiom-free Lean 4.36.0 integer certificate (`Certificate51.lean`) improving `C_3e > 1.2725583638973314*` and `C_51a > 0.58507881967451359318*` (upstream PRs `teorth/optimizationproblems#976` and `#977`). Unrefereed.

## Partial and restricted results (on `research`)

Exploratory work, partial theorems, and restricted-family results live on the [`research` branch](../../tree/research):

- **Sharp Heilbronn bounds for planar affine images of the four-cube** ([manuscript PDF](../../blob/research/results/cube16/manuscript/paper.pdf), [proof](../../blob/research/results/cube16/PROOF.md), [corner theorem](../../blob/research/results/cube16/CORNER.md)): proves Beyleveld's `7/341` optimum and the `(181 - 24*sqrt(53))/308` corner-constrained optimum across all real affine projections of the 4-cube into the unit square (exact 40,626-node certificate).
- **Diwan's weighted-cycle conjecture (`arXiv:2407.01198`)** ([overview](../../blob/research/results/diwan-cycles/README.md)): lowers Diwan's uniform sufficient minimum degree from `2k - 1` to `2k - 3` for all finite abelian groups of order `k >= 5` (`2k - 4` for odd `k >= 7`) and proves the sharp `k + 1` bound for all finite abelian groups of order `2 <= k <= 6`.
- **Lillo and Rosas Conjectures 6.13 and 6.8 (`arXiv:2612.18870v1`)** ([overview](../../blob/research/results/bonsai-records/README.md)): multiplicative independence of all 20,247,374 tree record-count polynomials through order 20, height `<= 3` / `<= 4` reconstruction theorems, and a finite-exception theorem for bounded branch sizes.
- **Karpov and Karabekyan Conjecture 1 (`arXiv:2612.15764v1`)** ([overview](../../blob/research/results/three-voter-scores/README.md)): verified through 30 alternatives plus infinite families.
- **Luzar and Sotak Problems 5.1 and 5.2 (`arXiv:2511.02892`)** ([overview](../../blob/research/results/cubic-homogeneous/README.md)): structural partial results on 2-homogeneous colourings of cubic graphs.

## Verification workflow and standards

1. Screen each problem verbatim against primary sources and recent prior art before attacking it.
2. Build exact standalone verifiers before trusting any derivation or search output.
3. Separate proof production from adversarial review: every promoted package on `main` passed a fresh-context cross-provider audit with independent verification code written from scratch.
4. Keep exploratory campaigns and partial results on `research`; promote only reviewed, self-contained packages to `main`.
5. Log all promotions, corrections, and withdrawals in [HISTORY.md](HISTORY.md).

If you find an error, missing case, or prior resolution for any entry, please open an issue.
