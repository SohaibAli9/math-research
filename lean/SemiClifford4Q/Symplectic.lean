module

public import SemiClifford4Q.Pauli
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# The symplectic space `F_2^{2n}`: isotropic subspaces, Lagrangians, transvections

* `omega` is bilinear, symmetric (char 2) and alternating, and it is nondegenerate.
* An isotropic subspace has dimension at most `n` (via the dual annihilator).
* A Lagrangian `L` equals its symplectic complement: a label commuting with all of `L` lies in `L`.
* The transvection `t_p` is a symplectic involution, so it maps Lagrangians to Lagrangians.
-/

namespace SemiClifford4Q

open Finset

variable {n : ℕ}

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

lemma omega_add_left (u v w : Label n) : omega (u + v) w = omega u w + omega v w := by
  unfold omega
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

lemma omega_add_right (u v w : Label n) : omega u (v + w) = omega u v + omega u w := by
  rw [omega_comm, omega_add_left, omega_comm v, omega_comm w]

lemma omega_smul_left (c : ZMod 2) (v w : Label n) : omega (c • v) w = c * omega v w := by
  unfold omega
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma omega_smul_right (c : ZMod 2) (v w : Label n) : omega v (c • w) = c * omega v w := by
  rw [omega_comm, omega_smul_left, omega_comm]

@[simp] lemma omega_zero_left (w : Label n) : omega 0 w = 0 := by
  simp [omega]

@[simp] lemma omega_zero_right (w : Label n) : omega w 0 = 0 := by
  rw [omega_comm, omega_zero_left]

lemma omega_self (v : Label n) : omega v v = 0 := by
  unfold omega
  exact sum_eq_zero fun j _ => zmod2_add_self _

/-- The symplectic form as a linear map into the dual space. -/
noncomputable def omegaL : Label n →ₗ[ZMod 2] Module.Dual (ZMod 2) (Label n) :=
  LinearMap.mk₂ (ZMod 2) omega omega_add_left omega_smul_left omega_add_right omega_smul_right

lemma omegaL_apply (v w : Label n) : omegaL v w = omega v w := rfl

/-- The label of `X` on qubit `j`. -/
def xLabel (j : Fin n) : Label n := Pi.single j (1, 0)

/-- The label of `Z` on qubit `j`. -/
def zLabel (j : Fin n) : Label n := Pi.single j (0, 1)

lemma omega_xLabel (v : Label n) (j : Fin n) : omega v (xLabel j) = (v j).2 := by
  unfold omega xLabel
  rw [sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

lemma omega_zLabel (v : Label n) (j : Fin n) : omega v (zLabel j) = (v j).1 := by
  unfold omega zLabel
  rw [sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

lemma omega_nondeg (v : Label n) (h : ∀ w, omega v w = 0) : v = 0 := by
  funext j
  refine Prod.ext ?_ ?_
  · simpa [omega_zLabel] using h (zLabel j)
  · simpa [omega_xLabel] using h (xLabel j)

lemma omegaL_injective : Function.Injective (omegaL (n := n)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => omega_nondeg v fun w => ?_
  rw [← omegaL_apply, hv]
  rfl

lemma finrank_label : Module.finrank (ZMod 2) (Label n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod, mul_comm]

/-- Isotropic subspaces of `F_2^{2n}` have dimension at most `n`. -/
lemma isotropic_finrank_le (S : Submodule (ZMod 2) (Label n)) (hS : IsIsotropic S) :
    Module.finrank (ZMod 2) S ≤ n := by
  have h1 : S.map omegaL ≤ S.dualAnnihilator := by
    rintro _ ⟨s, hs, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    exact hS s hs w hw
  have h2 : Module.finrank (ZMod 2) (S.map omegaL) = Module.finrank (ZMod 2) S :=
    (Submodule.equivMapOfInjective _ omegaL_injective S).finrank_eq.symm
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq (K := ZMod 2) (V := Label n) S
  have h4 := Submodule.finrank_mono h1
  rw [finrank_label] at h3
  omega

lemma isIsotropic_sup_span {L : Submodule (ZMod 2) (Label n)} (hL : IsIsotropic L)
    {v : Label n} (hv : ∀ w ∈ L, omega w v = 0) :
    IsIsotropic (L ⊔ Submodule.span (ZMod 2) {v}) := by
  intro a ha b hb
  obtain ⟨l, hl, s, hs, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨l', hl', s', hs', rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hs
  obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hs'
  rw [omega_add_left, omega_add_right, omega_add_right, omega_smul_left, omega_smul_left,
    omega_smul_right, omega_smul_right, hL l hl l' hl', hv l hl, omega_comm v l', hv l' hl',
    omega_self]
  ring

/-- A label commuting with every element of a Lagrangian lies in it (`L^⊥ = L`). -/
lemma mem_of_perp {L : Submodule (ZMod 2) (Label n)} (hL : IsLagrangian L) {v : Label n}
    (hv : ∀ w ∈ L, omega w v = 0) : v ∈ L := by
  by_contra hvL
  have hlt : L < L ⊔ Submodule.span (ZMod 2) {v} := by
    refine lt_of_le_of_ne le_sup_left fun h => hvL ?_
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
  have h1 := Submodule.finrank_lt_finrank_of_lt (K := ZMod 2) (V := Label n) hlt
  have h2 := isotropic_finrank_le _ (isIsotropic_sup_span hL.1 hv)
  rw [hL.2] at h1
  omega

lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  rcases zmod2_cases a with rfl | rfl
  · exact absurd rfl h
  · rfl

/-- A label outside a Lagrangian anticommutes with some element of it. -/
lemma exists_omega_eq_one {L : Submodule (ZMod 2) (Label n)} (hL : IsLagrangian L)
    {v : Label n} (hv : v ∉ L) : ∃ w ∈ L, omega w v = 1 := by
  by_contra h
  push Not at h
  exact hv (mem_of_perp hL fun w hw =>
    (zmod2_cases _).resolve_right (h w hw))

/-! ## Transvections -/

lemma transvection_add (p u v : Label n) :
    transvection p (u + v) = transvection p u + transvection p v := by
  unfold transvection
  rw [omega_add_left, add_smul]
  abel

lemma omega_transvection_left (p v : Label n) : omega (transvection p v) p = omega v p := by
  unfold transvection
  rw [omega_add_left, omega_smul_left, omega_self, mul_zero, add_zero]

lemma transvection_transvection (p v : Label n) : transvection p (transvection p v) = v := by
  conv_lhs => rw [transvection, omega_transvection_left]
  unfold transvection
  rw [add_assoc, ← add_smul, zmod2_add_self, zero_smul, add_zero]

lemma omega_transvection (p u v : Label n) :
    omega (transvection p u) (transvection p v) = omega u v := by
  unfold transvection
  rw [omega_add_left, omega_add_right, omega_add_right, omega_smul_left, omega_smul_left,
    omega_smul_right, omega_smul_right, omega_self, omega_comm p v]
  have h := zmod2_add_self (omega u p * omega v p)
  linear_combination h

/-- The transvection as a linear map. -/
def transvectionL (p : Label n) : Label n →ₗ[ZMod 2] Label n where
  toFun := transvection p
  map_add' := transvection_add p
  map_smul' c v := by
    rcases zmod2_cases c with rfl | rfl
    · simp [transvection]
    · simp

lemma transvectionL_injective (p : Label n) : Function.Injective (transvectionL p) :=
  Function.LeftInverse.injective (g := transvection p) (transvection_transvection p)

lemma coe_map_transvectionL (p : Label n) (L : Submodule (ZMod 2) (Label n)) :
    ((L.map (transvectionL p) : Submodule (ZMod 2) (Label n)) : Set (Label n)) =
      transvection p '' (L : Set (Label n)) := by
  rw [Submodule.map_coe]
  rfl

/-- Transvections map Lagrangians to Lagrangians. -/
lemma isLagrangian_map_transvection (p : Label n) {L : Submodule (ZMod 2) (Label n)}
    (hL : IsLagrangian L) : IsLagrangian (L.map (transvectionL p)) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact (omega_transvection p u v).trans (hL.1 u hu v hv)
  · exact ((Submodule.equivMapOfInjective _ (transvectionL_injective p) L).finrank_eq.symm).trans
      hL.2

end SemiClifford4Q
