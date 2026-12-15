# Four-Qubit Generalized Semi-Clifford Conjecture (`F(2,2)` Case & Lean 4 Components)

New structural results toward Conjecture 2 of Wang and Zhang (*When is the Clifford hierarchy generalized semi-Clifford?*, `arXiv:2610.06402`), which asks whether every four-qubit Clifford-hierarchy gate is generalized semi-Clifford (`C_k(4) ⊆ GSC(4)` for all `k`).

## Main Results

- **Theorem E (Informal + Exact Computation in [`REPORT.md`](REPORT.md)):** Every `F(2,2)` gate in the four-qubit Clifford hierarchy is generalized semi-Clifford at **every level `k` and every conductor** (`F(2,2) ∩ C(4) ⊆ GSC(4)`), removing Wang and Zhang's conductor-2 (`Q(i)`) restriction on the return-two step.
- **Lean 4 (`v4.36.0`) Palomar Package (`SemiClifford4Q`, 2,321 lines across 14 modules):** Formalizes 10 core structural theorems with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):
  - **Theorem B for every `n`:** `corrections_preserve_algebra`, `correction_mem_controlFamily`, `correction_isGSC`.
  - **One-qubit phase criterion:** `diagPhase_mem_hierarchy_iff` (`diag(1, lambda) ∈ C_k(1) ↔ lambda^(2^k) = 1`).
  - **Lemma P generalized to every `n` (5 theorems)** + **finer `pattern_realizability` for every level:** Machine-checks the exact reduction of all levels `k >= 6` to the single `mu_32` filter (42,166,544 configurations, 0 survivors).

## Lean 4 / Palomar Files

- **Challenge:** [`lean/ChallengeSemiClifford4Q.lean`](../../lean/ChallengeSemiClifford4Q.lean)
- **Proof library:** [`lean/SemiClifford4Q/`](../../lean/SemiClifford4Q/)
- **Solution:** [`lean/SolutionSemiClifford4Q.lean`](../../lean/SolutionSemiClifford4Q.lean)
- **Comparator config:** [`lean/comparator-semiclifford-4q.json`](../../lean/comparator-semiclifford-4q.json)
- **Palomar metadata:** [`lean/palomar/semiclifford-4q/formalization.yaml`](../../lean/palomar/semiclifford-4q/formalization.yaml)
- **Audit & summary:** [`REPORT.md`](REPORT.md), [`AUDIT.md`](AUDIT.md), [`SUMMARY.json`](SUMMARY.json)
