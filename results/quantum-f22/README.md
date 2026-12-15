# Quantum Chromatic Number 3, Classical Chromatic Number 4 (`F22`)

Independent Lean 4 (`v4.36.0`) formal verification of Proposition 6.1 of J. Zeiss (*Explicit graphs with quantum chromatic number three and large chromatic number*, Hexagon `2612.00421v1`, 2026-12-04), together with a DRAT-certified minimality and uniqueness proof for `F22` within its 211-measurement two-qubit Pauli family.

## Main Lean 4 Result

- **Challenge:** [`lean/ChallengeQChrom22.lean`](../../lean/ChallengeQChrom22.lean)
- **Proof:** [`lean/QChromF22.lean`](../../lean/QChromF22.lean)
- **Solution:** [`lean/SolutionQChrom22.lean`](../../lean/SolutionQChrom22.lean)
- **Comparator config:** [`lean/comparator-qchrom-22.json`](../../lean/comparator-qchrom-22.json)
- **Palomar metadata:** [`lean/palomar/qchrom-22/formalization.yaml`](../../lean/palomar/qchrom-22/formalization.yaml)

Proves `QChrom.exists_qchrom3_chrom4_on_22`:

```lean
theorem exists_qchrom3_chrom4_on_22 :
    ∃ G : SimpleGraph (Fin 22),
      (∀ c, QColorable G c ↔ 3 ≤ c) ∧ G.chromaticNumber = 4
```

Zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Minimality and Uniqueness Audit

Full audit and DRAT-verified SAT search details live in [`REPORT.md`](REPORT.md):
- Every projector and orthogonality identity holds over `(1/4) Z` (purely real two-qubit Pauli projectors).
- Independently rebuilt CaDiCaL + `drat-trim` certificates prove that no graph on `<= 21` vertices exists in `F22`'s 211-measurement two-qubit Pauli family (with or without the center vertex), and `F22` is unique up to symmetry among 22-vertex centered witnesses in that family.
