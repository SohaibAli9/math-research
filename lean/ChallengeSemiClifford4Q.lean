module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Challenge: verified components of Theorem E (`ℱ(2,2) ∩ 𝒞(4) ⊆ GSC(4)`)

Wang and Zhang, *When is the Clifford hierarchy generalized semi-Clifford?*, arXiv:2610.06402,
Conjecture 2 asks whether `𝒞_k(4) ⊆ GSC(4)` for every `k`. Theorem E of the accompanying report
proves the `ℱ(2,2)` case at every level and every conductor, by induction on the level, from:

* Theorem B: `ℱ(n_c, n - n_c)` and `GSC` are closed under taking corrections
  (`correction_mem_controlFamily`, `correction_isGSC`, `corrections_preserve_algebra`);
* the one-qubit phase criterion behind Lemma M(c) (`diagPhase_mem_hierarchy_iff`);
* Lemma P, the GSC pairs of `rot(P_p, a) P_w rot(P_q, b)†` for every `n`
  (`lemmaP_angle_free`, `lemmaP_anticomm`, `lemmaP_same_label_mu2`, `lemmaP_same_label_mu4`,
  `lemmaP_same_label_generic`);
* pattern realizability: every angle pattern at any level occurs at level 6
  (`pattern_realizability`);
* together with results of Wang and Zhang (`level-four-gsc`, `two-group-chamber`, `tool-blocks`,
  `tool-unique`, `C(3) ⊆ GSC(3)`) and exact finite computations over `μ_16` and `μ_32`.

This challenge states the components above. It does not state Theorem E itself: the Wang and
Zhang inputs and the finite computations are not formalized here.

The definitions below are those of `SemiClifford4Q/Defs.lean`, verbatim.
-/

/-!
# Definitions: Pauli group, Clifford hierarchy, generalized semi-Clifford gates

Definitions follow Wang and Zhang, *When is the Clifford hierarchy generalized semi-Clifford?*,
arXiv:2610.06402 (Sections 1, 2 and Appendix A, Table 1).

* `n` qubits: computational basis `Fin n → Bool`, operators `Op n` (complex `2^n × 2^n` matrices).
* Pauli labels `v = (x, z) ∈ F_2^{2n}`, stored qubit by qubit: `v j = (x_j, z_j)`.
* `pauli n v = P_v = i^{x·z} X^x Z^z = ⊗_j i^{x_j z_j} X^{x_j} Z^{z_j}`, so that
  `P_v |b⟩ = i^{x·z} (-1)^{z·b} |b + x⟩`.
* `pauliGroup n = 𝒫(n) = {λ P_v : λ ∈ μ_4}`.
* `hierarchy n 1 = 𝒫(n)` and `hierarchy n (k+1) = {U unitary : U P U† ∈ hierarchy n k for all P ∈ 𝒫(n)}`.
* `omega` is the symplectic form `ω((x,z),(x',z')) = x·z' + x'·z`.
* A subspace `S ≤ F_2^{2n}` is isotropic if `ω` vanishes on it, Lagrangian if moreover `dim S = n`.
* `pauliAlg S = 𝒜_S = span_ℂ {P_v : v ∈ S}`.
* `U` is generalized semi-Clifford (`IsGSC`) iff `U 𝒜_L U† = 𝒜_M` for Lagrangians `L, M`
  (Wang and Zhang, Lemma `lagrangian`).
* `U` is `n_c`-generalized semi-Clifford (`IsNcGSC`) iff `U 𝒜_S U† = 𝒜_T` for isotropic `S, T` of
  dimension `n_c`. By Wang and Zhang, Lemma `control-form`, for `U ∈ 𝒞(n)` this is exactly membership
  in `ℱ(n_c, n - n_c)`, the gates `C₁ (∑_x |π(x)⟩⟨x| ⊗ V_x) C₂` with Cliffords `C₁, C₂`.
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

/-- The rotation `rot(P_p, ν) = (I + P_p)/2 + ν (I - P_p)/2` about the Pauli axis `p`. -/
noncomputable def rot {n : ℕ} (p : Label n) (ν : ℂ) : Op n :=
  (1 / 2 : ℂ) • (1 + pauli n p) + (ν / 2) • (1 - pauli n p)

/-- The transvection `t_p(v) = v + ω(v, p) p`. -/
def transvection {n : ℕ} (p v : Label n) : Label n :=
  v + omega v p • p

/-- The one-qubit phase gate `diag(1, λ)`. -/
def diagPhase (lam : ℂ) : Op 1 :=
  Matrix.diagonal fun b => if b 0 then lam else 1

/-- **Theorem B, core.** If `U` is unitary and `U 𝒜_S U† = 𝒜_T`, then every correction
`U P_v U†` maps `𝒜_T` onto itself. -/
theorem corrections_preserve_algebra {n : ℕ} {U : Op n} (hU : U ∈ unitary (Op n))
    {S T : Submodule (ZMod 2) (Label n)} (hST : MapsAlg U S T) (v : Label n) :
    MapsAlg (U * pauli n v * star U) T T := by
  sorry

/-- **Theorem B, `ℱ(n_c, n - n_c)` version.** Every correction of a gate in
`ℱ(n_c, n - n_c) ∩ 𝒞_{k+2}(n)` lies in `ℱ(n_c, n - n_c) ∩ 𝒞_{k+1}(n)`. With `n = 4`, `n_c = 2`
this is the closure of `ℱ(2,2)` under corrections used in the induction of Theorem E. -/
theorem correction_mem_controlFamily {n nc k : ℕ} {U : Op n} (hU : U ∈ hierarchy n (k + 2))
    (hF : U ∈ controlFamily n nc) (v : Label n) :
    U * pauli n v * star U ∈ hierarchy n (k + 1) ∧
      U * pauli n v * star U ∈ controlFamily n nc := by
  sorry

/-- **Theorem B, GSC version.** Every correction of a GSC gate in `𝒞_{k+2}(n)` is a GSC gate
in `𝒞_{k+1}(n)`. -/
theorem correction_isGSC {n k : ℕ} {U : Op n} (hU : U ∈ hierarchy n (k + 2)) (hG : IsGSC U)
    (v : Label n) :
    U * pauli n v * star U ∈ hierarchy n (k + 1) ∧ IsGSC (U * pauli n v * star U) := by
  sorry

/-- **Phase gates in the one-qubit hierarchy** (Cui, Gottesman and Krishna). For `k ≥ 1`,
`diag(1, λ) ∈ 𝒞_k(1)` iff `λ^{2^k} = 1`. This is the input to Lemma M(c): a non-Clifford block
angle of a gate in `𝒞_k` lies in `μ_{2^{k-1}} \ μ_4`. -/
theorem diagPhase_mem_hierarchy_iff (k : ℕ) (hk : 1 ≤ k) (lam : ℂ) :
    diagPhase lam ∈ hierarchy 1 k ↔ lam ^ (2 ^ k) = 1 := by
  sorry

/-- **Lemma P, angle-free part** (all `n`). Let `|a| = |b| = 1` with `a, b ∉ μ_4`, and let
`p = 0`, `q = 0` or `p ≠ q`. The GSC pairs of `rot(P_p, a) P_w rot(P_q, b)†` are exactly the
`(L, L)` with `L` Lagrangian and `p, q ∈ L`. In particular they do not depend on the angles. -/
theorem lemmaP_angle_free {n : ℕ} {p q w : Label n} (hpq : p = 0 ∨ q = 0 ∨ p ≠ q) {a b : ℂ}
    (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1) (hb : b * star b = 1) (hb4 : b ^ 4 ≠ 1)
    (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot q b)) ↔
      IsLagrangian L ∧ p ∈ L ∧ q ∈ L ∧ M = L := by
  sorry

/-- **Lemma P, anticommuting labels** (all `n`). If `P_p` and `P_q` anticommute and
`|a| = |b| = 1` with `a, b ∉ μ_4`, then `rot(P_p, a) P_w rot(P_q, b)†` has no GSC pair. -/
theorem lemmaP_anticomm {n : ℕ} {p q w : Label n} (h : omega p q = 1) {a b : ℂ}
    (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1) (hb : b * star b = 1) (hb4 : b ^ 4 ≠ 1) :
    gscPairs (rot p a * pauli n w * star (rot q b)) = ∅ := by
  sorry

/-- **Lemma P, same label, `ν ∈ μ_2`** (all `n`). Put `ν = a b̄` if `P_w` commutes with `P_p`
and `ν = a b` otherwise. If `ν^2 = 1`, the GSC pairs of `rot(P_p, a) P_w rot(P_p, b)†` are all
`(L, L)` with `L` Lagrangian. -/
theorem lemmaP_same_label_mu2 {n : ℕ} {p w : Label n} {a b ν : ℂ} (hb : b * star b = 1)
    (hν : ν = if omega w p = 0 then a * star b else a * b) (hν2 : ν ^ 2 = 1)
    (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot p b)) ↔ IsLagrangian L ∧ M = L := by
  sorry

/-- **Lemma P, same label, `ν ∈ μ_4 \ μ_2`** (all `n`). With `ν` as above and `|a| = |b| = 1`,
if `ν^2 = -1`, the GSC pairs of `rot(P_p, a) P_w rot(P_p, b)†` are all `(L, t_p L)` with `L`
Lagrangian, where `t_p(v) = v + ω(v, p) p` is the transvection. -/
theorem lemmaP_same_label_mu4 {n : ℕ} {p w : Label n} {a b ν : ℂ} (ha : a * star a = 1)
    (hb : b * star b = 1) (hν : ν = if omega w p = 0 then a * star b else a * b)
    (hν2 : ν ^ 2 = -1) (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot p b)) ↔
      IsLagrangian L ∧ (M : Set (Label n)) = transvection p '' (L : Set (Label n)) := by
  sorry

/-- **Lemma P, same label, `ν ∉ μ_4`** (all `n`). With `ν` as above and `|a| = |b| = 1`, if
`ν^4 ≠ 1`, the GSC pairs of `rot(P_p, a) P_w rot(P_p, b)†` are the `(L, L)` with `L` Lagrangian
and `p ∈ L`. -/
theorem lemmaP_same_label_generic {n : ℕ} {p w : Label n} {a b ν : ℂ} (ha : a * star a = 1)
    (hb : b * star b = 1) (hν : ν = if omega w p = 0 then a * star b else a * b)
    (hν4 : ν ^ 4 ≠ 1) (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot p b)) ↔
      IsLagrangian L ∧ p ∈ L ∧ M = L := by
  sorry

/-- **Pattern realizability.** Let `λ_1, λ_2, λ_3` be `2^K`-th roots of unity outside `μ_4`,
for any `K`. Then there are `32`-nd roots of unity `μ_1, μ_2, μ_3` outside `μ_4` with the same
angle pattern: for all `i, j`, `λ_i λ̄_j ∈ μ_2` iff `μ_i μ̄_j ∈ μ_2`, `λ_i λ̄_j ∈ μ_4` iff
`μ_i μ̄_j ∈ μ_4`, and likewise for `λ_i λ_j` and `μ_i μ_j`. So every pattern of at most three
angles at any level already occurs at level 6. -/
theorem pattern_realizability (K : ℕ) (lam : Fin 3 → ℂ) (hlam : ∀ i, lam i ^ (2 ^ K) = 1)
    (hng : ∀ i, lam i ^ 4 ≠ 1) :
    ∃ mu : Fin 3 → ℂ, (∀ i, mu i ^ 32 = 1) ∧ (∀ i, mu i ^ 4 ≠ 1) ∧ ∀ i j,
      (((lam i * star (lam j)) ^ 2 = 1 ↔ (mu i * star (mu j)) ^ 2 = 1) ∧
        ((lam i * star (lam j)) ^ 4 = 1 ↔ (mu i * star (mu j)) ^ 4 = 1) ∧
        ((lam i * lam j) ^ 2 = 1 ↔ (mu i * mu j) ^ 2 = 1) ∧
        ((lam i * lam j) ^ 4 = 1 ↔ (mu i * mu j) ^ 4 = 1)) := by
  sorry

end SemiClifford4Q
