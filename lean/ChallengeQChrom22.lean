module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Challenge: a 22-vertex graph with quantum chromatic number 3 and chromatic number 4

Zeiss, *Explicit graphs with quantum chromatic number three and large chromatic number*,
Hexagon 2612.00421v1 (2026-12-04), Proposition 6.1: `N_3(4,1) ≤ 22`. Quantum colorings are
those of Cameron, Montanaro, Newman, Severini and Winter (2007): projective measurements on
`ℂ^d`, `d > 0`, with orthogonal same-color projectors on adjacent vertices.
-/

namespace QChrom

open Matrix

/-- A (projective) quantum `c`-coloring of `G` in local dimension `d`. -/
structure QuantumColoring {V : Type*} (G : SimpleGraph V) (c d : ℕ) where
  P : V → Fin c → Matrix (Fin d) (Fin d) ℂ
  isHermitian : ∀ v i, (P v i).IsHermitian
  idem : ∀ v i, P v i * P v i = P v i
  sum_eq_one : ∀ v, ∑ i, P v i = 1
  orth : ∀ u v, G.Adj u v → ∀ i, P u i * P v i = 0

/-- `G` has a quantum `c`-coloring in some positive finite dimension (`χ_q(G) ≤ c`). -/
def QColorable {V : Type*} (G : SimpleGraph V) (c : ℕ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ Nonempty (QuantumColoring G c d)

/-- `N_3(4,1) ≤ 22`. -/
theorem exists_qchrom3_chrom4_on_22 : ∃ G : SimpleGraph (Fin 22),
    (∀ c, QColorable G c ↔ 3 ≤ c) ∧ G.chromaticNumber = 4 := by
  sorry

end QChrom
