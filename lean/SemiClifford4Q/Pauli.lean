module

public import SemiClifford4Q.Defs
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Pauli matrices: products, commutation, Hermiticity, trace orthogonality

All `n`-qubit facts are reduced to one-qubit facts through the Kronecker product form of
`pauli n v`, using `Fintype.prod_sum` to exchange the matrix-product sum with the product
over qubits.
-/

namespace SemiClifford4Q

open Matrix Finset

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

@[simp] lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl
@[simp] lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- The sign `(-1)^x` of an element of `F_2`. -/
def sgn (x : ZMod 2) : ℂ := (-1) ^ x.val

lemma sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> simp [sgn]

lemma sgn_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]

@[simp] lemma sgn_zero : sgn 0 = 1 := by simp [sgn]
@[simp] lemma sgn_one : sgn 1 = -1 := by simp [sgn]

lemma sgn_sq (x : ZMod 2) : sgn x * sgn x = 1 := by
  rcases zmod2_cases x with rfl | rfl <;> simp

/-- The phase in the one-qubit product `P_v P_w = ph v w • P_{v+w}`. -/
def ph (v w : ZMod 2 × ZMod 2) : ℂ :=
  Complex.I ^ (v.1.val * v.2.val + w.1.val * w.2.val + 3 * ((v + w).1.val * (v + w).2.val)) *
    (-1) ^ (v.2.val * w.1.val)

lemma ph_pow_four (v w : ZMod 2 × ZMod 2) : ph v w ^ 4 = 1 := by
  unfold ph
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 4, mul_comm _ 4, pow_mul, pow_mul,
    Complex.I_pow_four]
  norm_num

lemma ph_ne_zero (v w : ZMod 2 × ZMod 2) : ph v w ≠ 0 := by
  intro h
  have := ph_pow_four v w
  rw [h] at this
  norm_num at this

/-- Case analysis over a one-qubit label. -/
lemma label1_cases (v : ZMod 2 × ZMod 2) :
    v = (0, 0) ∨ v = (0, 1) ∨ v = (1, 0) ∨ v = (1, 1) := by
  obtain ⟨x, z⟩ := v
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases z with rfl | rfl <;> simp

lemma pauli1_mul (v w : ZMod 2 × ZMod 2) (a b : Bool) :
    ∑ c, pauli1 v a c * pauli1 w c b = ph v w * pauli1 (v + w) a b := by
  rcases label1_cases v with rfl | rfl | rfl | rfl <;>
  rcases label1_cases w with rfl | rfl | rfl | rfl <;>
  cases a <;> cases b <;>
  simp [pauli1, ph, pow_succ, Prod.mk_add_mk]

lemma pauli1_star (v : ZMod 2 × ZMod 2) (a b : Bool) :
    star (pauli1 v b a) = pauli1 v a b := by
  rcases label1_cases v with rfl | rfl | rfl | rfl <;>
  cases a <;> cases b <;> simp [pauli1, pow_succ]

lemma pauli1_zero (a b : Bool) : pauli1 0 a b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> simp [pauli1]

lemma ph_self (v : ZMod 2 × ZMod 2) : ph v v = 1 := by
  rcases label1_cases v with rfl | rfl | rfl | rfl <;> simp [ph, pow_succ, Prod.mk_add_mk]

/-- One-qubit commutation: `ph v w = (-1)^{ω(v,w)} ph w v`. -/
lemma ph_swap (v w : ZMod 2 × ZMod 2) :
    ph v w = sgn (v.1 * w.2 + w.1 * v.2) * ph w v := by
  rcases label1_cases v with rfl | rfl | rfl | rfl <;>
  rcases label1_cases w with rfl | rfl | rfl | rfl <;>
  simp [ph, sgn, pow_succ, Prod.mk_add_mk]

lemma pauli1_trace (v : ZMod 2 × ZMod 2) :
    ∑ a, pauli1 v a a = if v = 0 then 2 else 0 := by
  rcases label1_cases v with rfl | rfl | rfl | rfl <;>
  simp [pauli1]

variable {n : ℕ}

lemma pauli_apply (v : Label n) (a b : Fin n → Bool) :
    pauli n v a b = ∏ j, pauli1 (v j) (a j) (b j) := rfl

/-- The phase of `P_v P_w = phase v w • P_{v+w}`. -/
def phase (v w : Label n) : ℂ := ∏ j, ph (v j) (w j)

lemma phase_pow_four (v w : Label n) : phase v w ^ 4 = 1 := by
  rw [phase, ← prod_pow]
  simp [ph_pow_four]

lemma phase_ne_zero (v w : Label n) : phase v w ≠ 0 := by
  rw [phase, prod_ne_zero_iff]
  exact fun j _ => ph_ne_zero _ _

lemma pauli_mul (v w : Label n) : pauli n v * pauli n w = phase v w • pauli n (v + w) := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, pauli_apply, Matrix.smul_apply, smul_eq_mul, phase, Pi.add_apply]
  simp_rw [← prod_mul_distrib, ← pauli1_mul]
  rw [Fintype.prod_sum (fun j c => pauli1 (v j) (a j) c * pauli1 (w j) c (b j))]

lemma pauli_zero : pauli n 0 = 1 := by
  refine Matrix.ext fun a b => ?_
  simp only [pauli_apply, Pi.zero_apply, pauli1_zero, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ b j := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    exact prod_eq_zero (mem_univ j) (by simp [hj])

lemma phase_self (v : Label n) : phase v v = 1 := by
  simp [phase, ph_self]

lemma label_add_self (v : Label n) : v + v = 0 := by
  ext j
  · show (v j).1 + (v j).1 = 0
    rcases zmod2_cases (v j).1 with h | h <;> rw [h] <;> decide
  · show (v j).2 + (v j).2 = 0
    rcases zmod2_cases (v j).2 with h | h <;> rw [h] <;> decide

lemma pauli_mul_self (v : Label n) : pauli n v * pauli n v = 1 := by
  rw [pauli_mul, phase_self, one_smul, label_add_self, pauli_zero]

lemma pauli_star (v : Label n) : star (pauli n v) = pauli n v := by
  refine Matrix.ext fun a b => ?_
  rw [Matrix.star_apply, pauli_apply, pauli_apply, star_prod]
  exact prod_congr rfl fun j _ => pauli1_star _ _ _

lemma pauli_mem_unitary (v : Label n) : pauli n v ∈ unitary (Op n) := by
  rw [Unitary.mem_iff, pauli_star, pauli_mul_self]
  exact ⟨rfl, rfl⟩

lemma phase_swap (v w : Label n) : phase v w = sgn (omega v w) * phase w v := by
  rw [phase, phase, omega, sgn_sum, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => ph_swap _ _

lemma add_comm_label (v w : Label n) : v + w = w + v := add_comm v w

/-- Paulis commute up to the sign `(-1)^{ω(v,w)}`. -/
lemma pauli_comm (v w : Label n) :
    pauli n v * pauli n w = sgn (omega v w) • (pauli n w * pauli n v) := by
  rw [pauli_mul, pauli_mul, phase_swap, smul_smul, add_comm v w]

lemma omega_comm (v w : Label n) : omega v w = omega w v := by
  unfold omega
  exact sum_congr rfl fun j _ => by ring

/-- Conjugating a Pauli by a Pauli: `P_v P_w P_v = (-1)^{ω(v,w)} P_w`. -/
lemma pauli_conj_pauli (v w : Label n) :
    pauli n v * pauli n w * star (pauli n v) = sgn (omega v w) • pauli n w := by
  rw [pauli_star, pauli_comm v w, smul_mul_assoc, mul_assoc, pauli_mul_self, mul_one]

lemma pauli_trace (u : Label n) :
    trace (pauli n u) = if u = 0 then (2 : ℂ) ^ n else 0 := by
  rw [Matrix.trace]
  simp only [Matrix.diag, pauli_apply]
  rw [← Fintype.prod_sum (fun j c => pauli1 (u j) c c)]
  simp_rw [pauli1_trace]
  by_cases hu : u = 0
  · subst hu; simp
  · rw [ite_eq_right hu]
    obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hu (funext hc)
    exact prod_eq_zero (mem_univ j) (by simp [hj])

lemma label_eq_of_add_eq_zero {v w : Label n} (h : v + w = 0) : v = w := by
  have := congrArg (· + w) h
  simpa [add_assoc, label_add_self] using this

lemma trace_pauli_mul (v w : Label n) :
    trace (pauli n v * pauli n w) = if v = w then (2 : ℂ) ^ n else 0 := by
  rw [pauli_mul, trace_smul, pauli_trace]
  by_cases hvw : v = w
  · subst hvw; simp [label_add_self, phase_self]
  · rw [ite_eq_right hvw, ite_eq_right (fun h => hvw (label_eq_of_add_eq_zero h)), smul_zero]

/-- The Pauli coefficient `X ↦ tr(P_v X) / 2^n`, a linear functional. -/
noncomputable def coefL (v : Label n) : Op n →ₗ[ℂ] ℂ :=
  ((1 / 2 ^ n : ℂ) • Matrix.traceLinearMap (Fin n → Bool) ℂ ℂ) ∘ₗ
    LinearMap.mulLeft ℂ (pauli n v)

lemma coefL_apply (v : Label n) (X : Op n) :
    coefL v X = (1 / 2 ^ n : ℂ) * trace (pauli n v * X) := rfl

lemma coefL_pauli (v w : Label n) : coefL v (pauli n w) = if v = w then 1 else 0 := by
  rw [coefL_apply, trace_pauli_mul]
  split_ifs <;> simp

/-- Elements of `span {P_v : v ∈ S}` have vanishing Pauli coefficients outside `S`. -/
lemma coefL_eq_zero_of_mem_span {S : Set (Label n)} {X : Op n}
    (hX : X ∈ Submodule.span ℂ (pauli n '' S)) {v : Label n} (hv : v ∉ S) :
    coefL v X = 0 := by
  have hle : Submodule.span ℂ (pauli n '' S) ≤ LinearMap.ker (coefL v) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, coefL_pauli, ite_eq_right]
    rintro rfl
    exact hv hw
  exact hle hX

lemma mem_of_coefL_ne_zero {S : Set (Label n)} {X : Op n}
    (hX : X ∈ Submodule.span ℂ (pauli n '' S)) {v : Label n} (hv : coefL v X ≠ 0) : v ∈ S := by
  by_contra h
  exact hv (coefL_eq_zero_of_mem_span hX h)

lemma pauli_mem_span_iff {S : Set (Label n)} {v : Label n} :
    pauli n v ∈ Submodule.span ℂ (pauli n '' S) ↔ v ∈ S := by
  constructor
  · intro h
    exact mem_of_coefL_ne_zero h (by simp [coefL_pauli])
  · intro h
    exact Submodule.subset_span ⟨v, h, rfl⟩

/-- Spans of Paulis determine their label sets. -/
lemma set_eq_of_span_eq {S T : Set (Label n)}
    (h : Submodule.span ℂ (pauli n '' S) = Submodule.span ℂ (pauli n '' T)) : S = T := by
  ext v
  rw [← pauli_mem_span_iff (S := S), ← pauli_mem_span_iff (S := T), h]

lemma pauliAlg_injective {S T : Submodule (ZMod 2) (Label n)}
    (h : pauliAlg S = pauliAlg T) : S = T := by
  have := set_eq_of_span_eq h
  exact SetLike.coe_injective this

lemma pauli_mem_pauliAlg_iff {S : Submodule (ZMod 2) (Label n)} {v : Label n} :
    pauli n v ∈ pauliAlg S ↔ v ∈ S :=
  pauli_mem_span_iff

end SemiClifford4Q
