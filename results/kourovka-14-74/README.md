# Gallagher's Inequality and Structured Cases of Kourovka Problem 14.74 (Pyber)

Lean 4 (`v4.36.0`) formalization of Gallagher's class-number inequality (`k(G) <= k(N) * k(G / N)`) and structured families and reductions for Kourovka Notebook Problem 14.74 (L. Pyber, `FormalConjectures/Kourovka/14_74.lean`), together with a GAP 4.14.0 computational verification across all finite groups of order `<= 2000`, all 2,320 Atlas character tables, `S_n` and `A_n` (`n <= 300`), primitive, transitive, and wreath families.

## Main Lean 4 Results

- **Challenge:** [`lean/ChallengePyber1474.lean`](../../lean/ChallengePyber1474.lean)
- **Proof:** [`lean/Pyber1474.lean`](../../lean/Pyber1474.lean)
- **Solution:** [`lean/SolutionPyber1474.lean`](../../lean/SolutionPyber1474.lean)
- **Comparator config:** [`lean/comparator-pyber-14-74.json`](../../lean/comparator-pyber-14-74.json)
- **Palomar metadata:** [`lean/palomar/pyber-14-74/formalization.yaml`](../../lean/palomar/pyber-14-74/formalization.yaml)

Proves five theorems with zero `sorry`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):
1. `Pyber1474.gallagher_inequality`: `k(G) <= k(N) * k(G / N)` for every normal subgroup `N`.
2. `Pyber1474.pyber_of_atMostOneNonabelian`: `k(G) <= prod_{p | |G|} k(P_p)` whenever at most one Sylow subgroup of `G` is nonabelian.
3. `Pyber1474.pyber_of_card_lt_216`: Pyber's inequality holds for every finite group with `|G| < 216`.
4. `Pyber1474.kourovka_14_74_of_sylowTower`: Pyber's inequality holds for every finite group with a Sylow tower.
5. `Pyber1474.kourovka_14_74_of_subgroup`: Subgroup reduction to any subgroup containing a full Sylow `p`-subgroup for every prime `p` with nonabelian Sylow subgroups.

## Computational Search and Theory

Full GAP 4.14.0 search results, minimal-counterexample reductions, and Navarro (2023) side checks are documented in [`REPORT.md`](REPORT.md) and [`LEAN_PLAN.md`](LEAN_PLAN.md).
