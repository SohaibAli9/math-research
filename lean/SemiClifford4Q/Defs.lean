module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Definitions

## Pauli algebras and generalized semi-Clifford pairs

Definitions follow Wang and Zhang, *When is the Clifford hierarchy generalized semi-Clifford?*,
arXiv:2610.06402 (Sections 1, 2 and Appendix A, Table 1).

* `n` qubits: computational basis `Fin n → Bool`, operators `Op n` (complex `2^n × 2^n` matrices).
* Pauli labels `v = (x, z) ∈ F_2^{2n}`, stored qubit by qubit: `v j = (x_j, z_j)`.
* `pauli n v = P_v = i^{x·z} X^x Z^z = ⊗_j i^{x_j z_j} X^{x_j} Z^{z_j}`, so that
  `P_v |b⟩ = i^{x·z} (-1)^{z·b} |b + x⟩`.
* `omega` is the symplectic form `ω((x,z),(x',z')) = x·z' + x'·z`.
* A subspace `S ≤ F_2^{2n}` is isotropic if `ω` vanishes on it, Lagrangian if moreover `dim S = n`.
* `pauliAlg S = 𝒜_S = span_ℂ {P_v : v ∈ S}`.
* `gscPairs U` is the set of Lagrangian pairs `(L, M)` with `U 𝒜_L U† = 𝒜_M`. By Wang and Zhang,
  Lemma `lagrangian`, `U` is generalized semi-Clifford iff this set is nonempty.

## Permutations of `F_2^3` (Theorem F)

A gate `U` with `U 𝒜_S U† = 𝒜_T` for isotropic `S, T` of dimension 3 permutes the eight minimal
projections `E_y` (`y ∈ F_2^3`) of the Pauli algebras; this defines its control permutation
`π ∈ Sym(F_2^3)`. A Pauli acts on the `E_y` as a translation `t_b`, and a correction `U P_v U†` acts
as the shadow `π t_a π⁻¹`.

* `F23 = F_2^3`, `transl b = t_b`, `shadow π a = π t_a π⁻¹`.
* `IsFlagType π`: `π = α ∘ ρ ∘ β` with `α, β` affine bijections of `F_2^3` and `ρ` preserving a
  complete flag `0 < W₁ < W₂ < F_2^3`, that is, mapping every coset of each `W_i` into (hence onto) a
  coset of `W_i`.
-/

namespace SemiClifford4Q

open Matrix

/-- Operators on `n` qubits: complex matrices indexed by computational basis states `Fin n → Bool`. -/
abbrev Op (n : ℕ) := Matrix (Fin n → Bool) (Fin n → Bool) ℂ

/-- Pauli labels `v = (x, z) ∈ F_2^{2n}`, stored qubit by qubit: `v j = (x_j, z_j)`. -/
abbrev Label (n : ℕ) := Fin n → ZMod 2 × ZMod 2

/-- The one-qubit Pauli `i^{xz} X^x Z^z` for the label `(x, z)`: its `(a, b)` entry is
`i^{xz} (-1)^{z b}` if `a = b + x` and `0` otherwise. So `(0,0) ↦ I`, `(1,0) ↦ X`, `(0,1) ↦ Z`,
`(1,1) ↦ i X Z = Y`. -/
def pauli1 (xz : ZMod 2 × ZMod 2) (a b : Bool) : ℂ :=
  if a = xor b (decide (xz.1 = 1)) then
    Complex.I ^ (xz.1.val * xz.2.val) * (-1) ^ (xz.2.val * b.toNat)
  else 0

/-- The canonical Hermitian Pauli `P_v = i^{x·z} X^x Z^z = ⊗_j i^{x_j z_j} X^{x_j} Z^{z_j}`
(Kronecker product of the one-qubit factors). -/
def pauli (n : ℕ) (v : Label n) : Op n :=
  fun a b => ∏ j, pauli1 (v j) (a j) (b j)

/-- The symplectic form `ω((x,z),(x',z')) = x·z' + x'·z` on `F_2^{2n}`. -/
def omega {n : ℕ} (v w : Label n) : ZMod 2 :=
  ∑ j, ((v j).1 * (w j).2 + (w j).1 * (v j).2)

/-- A subspace of `F_2^{2n}` is isotropic if the symplectic form vanishes on it. -/
def IsIsotropic {n : ℕ} (S : Submodule (ZMod 2) (Label n)) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, omega v w = 0

/-- A Lagrangian subspace: an isotropic subspace of dimension `n`. -/
def IsLagrangian {n : ℕ} (L : Submodule (ZMod 2) (Label n)) : Prop :=
  IsIsotropic L ∧ Module.finrank (ZMod 2) L = n

/-- The Pauli algebra `𝒜_S = span_ℂ {P_v : v ∈ S}`. -/
def pauliAlg {n : ℕ} (S : Submodule (ZMod 2) (Label n)) : Submodule ℂ (Op n) :=
  Submodule.span ℂ (pauli n '' (S : Set (Label n)))

/-- Conjugation `A ↦ U A U†` as a `ℂ`-linear map. -/
def conj {n : ℕ} (U : Op n) : Op n →ₗ[ℂ] Op n :=
  LinearMap.mulLeft ℂ U ∘ₗ LinearMap.mulRight ℂ (star U)

/-- `U 𝒜_S U† = 𝒜_T`. -/
def MapsAlg {n : ℕ} (U : Op n) (S T : Submodule (ZMod 2) (Label n)) : Prop :=
  (pauliAlg S).map (conj U) = pauliAlg T

/-- The GSC Lagrangian pairs `𝓛(U) = {(L, M) : U 𝒜_L U† = 𝒜_M}`. -/
def gscPairs {n : ℕ} (U : Op n) :
    Set (Submodule (ZMod 2) (Label n) × Submodule (ZMod 2) (Label n)) :=
  {LM | IsLagrangian LM.1 ∧ IsLagrangian LM.2 ∧ MapsAlg U LM.1 LM.2}

/-- The rotation `rot(P_p, ν) = (I + P_p)/2 + ν (I - P_p)/2` about the Pauli axis `p`. -/
noncomputable def rot {n : ℕ} (p : Label n) (ν : ℂ) : Op n :=
  (1 / 2 : ℂ) • (1 + pauli n p) + (ν / 2) • (1 - pauli n p)

/-- The transvection `t_p(v) = v + ω(v, p) p`. -/
def transvection {n : ℕ} (p v : Label n) : Label n :=
  v + omega v p • p

/-! ### Permutations of `F_2^3` -/

/-- `F_2^3`, the labels of the eight minimal projections of a 3-dimensional Pauli algebra. -/
abbrev F23 := Fin 3 → ZMod 2

/-- The translation `t_b(y) = y + b` of `F_2^3`. -/
def transl (b : F23) : Equiv.Perm F23 :=
  Equiv.addRight b

/-- The shadow `τ_a = π t_a π⁻¹` of `a ∈ F_2^3` under a permutation `π` of `F_2^3`. -/
def shadow (π : Equiv.Perm F23) (a : F23) : Equiv.Perm F23 :=
  π * transl a * π⁻¹

/-- `ρ` maps every coset of `W` into a coset of `W`. Since `ρ` is a bijection of a finite set and
all cosets of `W` have the same size, it then maps every coset of `W` onto a coset of `W`. -/
def PreservesCosets (ρ : Equiv.Perm F23) (W : Submodule (ZMod 2) F23) : Prop :=
  ∀ x y, x - y ∈ W → ρ x - ρ y ∈ W

/-- `π` is of flag type: `π = α ∘ ρ ∘ β` with `α, β` affine bijections of `F_2^3` and `ρ`
preserving the cosets of both members of a complete flag `0 < W₁ < W₂ < F_2^3`. -/
def IsFlagType (π : Equiv.Perm F23) : Prop :=
  ∃ (α β : F23 ≃ᵃ[ZMod 2] F23) (ρ : Equiv.Perm F23) (W₁ W₂ : Submodule (ZMod 2) F23),
    Module.finrank (ZMod 2) W₁ = 1 ∧ Module.finrank (ZMod 2) W₂ = 2 ∧ W₁ ≤ W₂ ∧
      PreservesCosets ρ W₁ ∧ PreservesCosets ρ W₂ ∧ ∀ x, π x = α (ρ (β x))

end SemiClifford4Q
