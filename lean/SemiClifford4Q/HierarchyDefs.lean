module

public import SemiClifford4Q.Defs

@[expose] public section

/-!
# Definitions: the Clifford hierarchy and generalized semi-Clifford gates

Supporting definitions used by the internal lemmas (Theorem B, the one-qubit phase criterion) but
not by the selected target statements.

* `pauliGroup n = 𝒫(n) = {λ P_v : λ ∈ μ_4}`.
* `hierarchy n 1 = 𝒫(n)` and `hierarchy n (k+1) = {U unitary : U P U† ∈ hierarchy n k for all P ∈ 𝒫(n)}`.
* `U` is generalized semi-Clifford (`IsGSC`) iff `U 𝒜_L U† = 𝒜_M` for Lagrangians `L, M`
  (Wang and Zhang, Lemma `lagrangian`).
* `U` is `n_c`-generalized semi-Clifford (`IsNcGSC`) iff `U 𝒜_S U† = 𝒜_T` for isotropic `S, T` of
  dimension `n_c`. By Wang and Zhang, Lemma `control-form`, for `U ∈ 𝒞(n)` this is exactly membership
  in `ℱ(n_c, n - n_c)`, the gates `C₁ (∑_x |π(x)⟩⟨x| ⊗ V_x) C₂` with Cliffords `C₁, C₂`.
-/

namespace SemiClifford4Q

/-- The Pauli group `𝒫(n) = {λ P_v : λ ∈ μ_4, v ∈ F_2^{2n}}`. -/
def pauliGroup (n : ℕ) : Set (Op n) :=
  {U | ∃ (c : ℂ) (v : Label n), c ^ 4 = 1 ∧ U = c • pauli n v}

/-- The Clifford hierarchy: `𝒞_1(n) = 𝒫(n)` and
`𝒞_{k+1}(n) = {U unitary : U P U† ∈ 𝒞_k(n) for every P ∈ 𝒫(n)}` (`𝒞_0(n) = ∅` is unused). -/
def hierarchy (n : ℕ) : ℕ → Set (Op n)
  | 0 => ∅
  | 1 => pauliGroup n
  | k + 2 => {U | U ∈ unitary (Op n) ∧ ∀ P ∈ pauliGroup n, U * P * star U ∈ hierarchy n (k + 1)}

/-- The Clifford hierarchy `𝒞(n) = ⋃_{k ≥ 1} 𝒞_k(n)`. -/
def cliffordHierarchy (n : ℕ) : Set (Op n) :=
  {U | ∃ k, U ∈ hierarchy n k}

/-- Generalized semi-Clifford: `U 𝒜_L U† = 𝒜_M` for some Lagrangians `L, M`
(Wang and Zhang, Lemma `lagrangian`). -/
def IsGSC {n : ℕ} (U : Op n) : Prop :=
  (gscPairs U).Nonempty

/-- `n_c`-generalized semi-Clifford: `U 𝒜_S U† = 𝒜_T` for isotropic `S, T` of dimension `n_c`. -/
def IsNcGSC {n : ℕ} (nc : ℕ) (U : Op n) : Prop :=
  ∃ S T : Submodule (ZMod 2) (Label n), IsIsotropic S ∧ IsIsotropic T ∧
    Module.finrank (ZMod 2) S = nc ∧ Module.finrank (ZMod 2) T = nc ∧ MapsAlg U S T

/-- `ℱ(n_c, n - n_c)`: hierarchy gates that are `n_c`-generalized semi-Clifford. By Wang and Zhang,
Lemma `control-form`, these are exactly the hierarchy gates `C₁ (∑_x |π(x)⟩⟨x| ⊗ V_x) C₂` with
`n_c` control qubits. `ℱ(2,2)` on four qubits is `controlFamily 4 2`. -/
def controlFamily (n nc : ℕ) : Set (Op n) :=
  {U | U ∈ cliffordHierarchy n ∧ IsNcGSC nc U}

/-- The one-qubit phase gate `diag(1, λ)`. -/
def diagPhase (lam : ℂ) : Op 1 :=
  Matrix.diagonal fun b => if b 0 then lam else 1

end SemiClifford4Q
