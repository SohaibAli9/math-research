module

public import SemiClifford4Q.Hierarchy

@[expose] public section

/-!
# The one-qubit phase criterion: `diag(1, λ) ∈ 𝒞_k(1) ↔ λ^{2^k} = 1`

This is the one-qubit case of the Cui-Gottesman-Krishna criterion for diagonal gates. It is the
step `diag(1, λ) ∈ 𝒞_{k-1}(1) ⇒ λ ∈ μ_{2^{k-1}}` used in Lemma N and Lemma M(c) of REPORT.md.

The key identity is `D X D† = λ X D(λ̄²)` for `D = diag(1, λ)` with `|λ| = 1`.
-/

namespace SemiClifford4Q

open Matrix

/-- The basis state `|b⟩` of one qubit. -/
def e1 (b : Bool) : Fin 1 → Bool := fun _ => b

lemma eq_e1 (a : Fin 1 → Bool) : a = e1 (a 0) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

@[simp] lemma e1_apply (b : Bool) (i : Fin 1) : e1 b i = b := rfl

lemma e1_ne : e1 false ≠ e1 true := by
  intro h
  have := congrFun h 0
  simp at this

lemma sum_fin1 (f : (Fin 1 → Bool) → ℂ) : ∑ c, f c = f (e1 false) + f (e1 true) := by
  have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {e1 false, e1 true} := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rw [eq_e1 a]
    cases a 0 <;> simp
  rw [huniv, Finset.sum_pair e1_ne]

lemma ext1 {A B : Op 1} (h : ∀ x y : Bool, A (e1 x) (e1 y) = B (e1 x) (e1 y)) : A = B := by
  refine Matrix.ext fun a b => ?_
  rw [eq_e1 a, eq_e1 b]
  exact h _ _

lemma mul_e1 (A B : Op 1) (x y : Bool) :
    (A * B) (e1 x) (e1 y) = A (e1 x) (e1 false) * B (e1 false) (e1 y) +
      A (e1 x) (e1 true) * B (e1 true) (e1 y) := by
  rw [Matrix.mul_apply, sum_fin1]

lemma e1_inj {x y : Bool} : e1 x = e1 y ↔ x = y := by
  constructor
  · intro h
    exact congrFun h 0
  · rintro rfl
    rfl

lemma pauli_e1 (v : Label 1) (x y : Bool) : pauli 1 v (e1 x) (e1 y) = pauli1 (v 0) x y := by
  rw [pauli_apply, Fin.prod_univ_one]
  rfl

lemma diagPhase_e1 (lam : ℂ) (x y : Bool) :
    diagPhase lam (e1 x) (e1 y) = if x = y then (if x then lam else 1) else 0 := by
  rw [diagPhase, Matrix.diagonal_apply]
  cases x <;> cases y <;> simp [e1_inj]

lemma one_e1 (x y : Bool) : (1 : Op 1) (e1 x) (e1 y) = if x = y then 1 else 0 := by
  rw [Matrix.one_apply]
  cases x <;> cases y <;> simp [e1_inj]

lemma star_e1 (A : Op 1) (x y : Bool) : (star A) (e1 x) (e1 y) = star (A (e1 y) (e1 x)) :=
  Matrix.star_apply A _ _

lemma smul_e1 (c : ℂ) (A : Op 1) (x y : Bool) : (c • A) (e1 x) (e1 y) = c * A (e1 x) (e1 y) :=
  rfl

/-- One-qubit labels. -/
def lab1 (xz : ZMod 2 × ZMod 2) : Label 1 := fun _ => xz

lemma eq_lab1 (v : Label 1) : v = lab1 (v 0) := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

/-- `X`, `Z` and `Y = i X Z` on one qubit. -/
abbrev X1 : Op 1 := pauli 1 (lab1 (1, 0))
abbrev Z1 : Op 1 := pauli 1 (lab1 (0, 1))
abbrev Y1 : Op 1 := pauli 1 (lab1 (1, 1))

lemma Y1_eq : Y1 = Complex.I • (X1 * Z1) := by
  refine ext1 fun x y => ?_
  rw [smul_e1, mul_e1]
  simp only [pauli_e1, lab1]
  cases x <;> cases y <;> simp [pauli1]

lemma diagPhase_mul_star (lam : ℂ) :
    diagPhase lam * star (diagPhase lam) = diagPhase (lam * star lam) := by
  refine ext1 fun x y => ?_
  rw [mul_e1]
  simp only [star_e1, diagPhase_e1]
  cases x <;> cases y <;> simp

lemma diagPhase_one : diagPhase 1 = 1 := by
  refine ext1 fun x y => ?_
  rw [diagPhase_e1, one_e1]
  cases x <;> cases y <;> simp

lemma star_diagPhase (lam : ℂ) : star (diagPhase lam) = diagPhase (star lam) := by
  refine ext1 fun x y => ?_
  rw [star_e1, diagPhase_e1, diagPhase_e1]
  cases x <;> cases y <;> simp

lemma diagPhase_mul (a b : ℂ) : diagPhase a * diagPhase b = diagPhase (a * b) := by
  refine ext1 fun x y => ?_
  rw [mul_e1]
  simp only [diagPhase_e1]
  cases x <;> cases y <;> simp

lemma star_diagPhase_mul {lam : ℂ} (h : lam * star lam = 1) :
    star (diagPhase lam) * diagPhase lam = 1 := by
  rw [star_diagPhase, diagPhase_mul, mul_comm, h, diagPhase_one]

lemma diagPhase_mem_unitary {lam : ℂ} (h : lam * star lam = 1) :
    diagPhase lam ∈ unitary (Op 1) := by
  rw [Unitary.mem_iff]
  exact ⟨star_diagPhase_mul h, by rw [diagPhase_mul_star, h, diagPhase_one]⟩

lemma diagPhase_comm_Z (lam : ℂ) : diagPhase lam * Z1 = Z1 * diagPhase lam := by
  refine ext1 fun x y => ?_
  rw [mul_e1, mul_e1]
  simp only [pauli_e1, diagPhase_e1, lab1]
  cases x <;> cases y <;> simp [pauli1]

/-- `D X D† = λ X D(λ̄²)` for `|λ| = 1`. -/
lemma diagPhase_conj_X {lam : ℂ} (h : lam * star lam = 1) :
    diagPhase lam * X1 * star (diagPhase lam) = lam • (X1 * diagPhase (star lam ^ 2)) := by
  refine ext1 fun x y => ?_
  simp only [smul_e1, mul_e1, pauli_e1, star_e1, diagPhase_e1, lab1]
  simp only [Complex.star_def] at h ⊢
  cases x <;> cases y <;> simp [pauli1]
  linear_combination (-(starRingEnd ℂ) lam) * h

lemma X1_mul_self : X1 * X1 = 1 := pauli_mul_self _

lemma unit_of_diagPhase_unitary {lam : ℂ} (h : diagPhase lam ∈ unitary (Op 1)) :
    lam * star lam = 1 := by
  have h1 := Unitary.mul_star_self_of_mem h
  rw [diagPhase_mul_star] at h1
  have h2 := congrArg (fun A : Op 1 => A (e1 true) (e1 true)) h1
  simp only [diagPhase_e1, one_e1] at h2
  simpa using h2

lemma diagPhase_mem_pauliGroup_iff (lam : ℂ) : diagPhase lam ∈ pauliGroup 1 ↔ lam ^ 2 = 1 := by
  constructor
  · rintro ⟨c, v, _, hv⟩
    have h00 := congrArg (fun A : Op 1 => A (e1 false) (e1 false)) hv
    have h11 := congrArg (fun A : Op 1 => A (e1 true) (e1 true)) hv
    simp only [diagPhase_e1, smul_e1, pauli_e1] at h00 h11
    rcases label1_cases (v 0) with h | h | h | h <;> rw [h] at h00 h11 <;>
      simp [pauli1] at h00 h11
    · rw [h11, ← h00]; norm_num
    · rw [h11, ← h00]; norm_num
  · intro h
    have : lam = 1 ∨ lam = -1 := by
      have h0 : (lam - 1) * (lam + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h0 with h1 | h1
      · left; linear_combination h1
      · right; linear_combination h1
    rcases this with rfl | rfl
    · rw [diagPhase_one, ← pauli_zero]
      exact pauli_mem_pauliGroup 0
    · refine ⟨1, lab1 (0, 1), one_pow 4, ext1 fun x y => ?_⟩
      rw [smul_e1, one_mul, diagPhase_e1, pauli_e1]
      cases x <;> cases y <;> simp [pauli1, lab1]

lemma X1_mem : X1 ∈ pauliGroup 1 := pauli_mem_pauliGroup _
lemma Z1_mem : Z1 ∈ pauliGroup 1 := pauli_mem_pauliGroup _

lemma conj_X_eq (lam : ℂ) (h : lam * star lam = 1) :
    diagPhase (star lam ^ 2) = star lam • (X1 * (diagPhase lam * X1 * star (diagPhase lam))) := by
  rw [diagPhase_conj_X h, mul_smul_comm, ← mul_assoc, X1_mul_self, one_mul, smul_smul,
    mul_comm (star lam) lam, h, one_smul]

lemma star_unit {lam : ℂ} (h : lam * star lam = 1) : star lam * star (star lam) = 1 := by
  rw [star_star, mul_comm, h]

/-- Level two: `diag(1, λ)` Clifford forces `λ^4 = 1`. -/
lemma pow_four_of_mem_two {lam : ℂ} (h : diagPhase lam ∈ hierarchy 1 2) : lam ^ 4 = 1 := by
  obtain ⟨hu, hc⟩ := mem_hierarchy_add_two.1 h
  have hunit := unit_of_diagPhase_unitary hu
  obtain ⟨c, w, hc4, hw⟩ := mem_hierarchy_one.1 (hc X1 X1_mem)
  rw [diagPhase_conj_X hunit] at hw
  have h10 := congrArg (fun A : Op 1 => A (e1 true) (e1 false)) hw
  simp only [smul_e1, mul_e1, pauli_e1, diagPhase_e1, lab1] at h10
  have hne : lam ≠ 0 := by
    rintro rfl
    simp at hunit
  rcases label1_cases (w 0) with h' | h' | h' | h' <;> rw [h'] at h10 <;>
    simp [pauli1] at h10
  · exact absurd h10 hne
  · exact absurd h10 hne
  · rw [h10, hc4]
  · rw [h10, mul_pow, hc4, Complex.I_pow_four, one_mul]

lemma pow_of_mem_aux (k : ℕ) {lam : ℂ} (h : diagPhase lam ∈ hierarchy 1 (k + 2)) :
    lam ^ (2 ^ (k + 2)) = 1 := by
  induction k generalizing lam with
  | zero => simpa using pow_four_of_mem_two h
  | succ k ih =>
    obtain ⟨hu, hc⟩ := mem_hierarchy_add_two.1 h
    have hunit := unit_of_diagPhase_unitary hu
    have hX := hc X1 X1_mem
    have hmem : diagPhase (star lam ^ 2) ∈ hierarchy 1 (k + 2) := by
      rw [conj_X_eq lam hunit]
      exact smul_mem_hierarchy_of_unit (star_unit hunit) k
        (pauli_mul_mem_hierarchy X1_mem (k + 1) hX)
    have h2 := ih hmem
    rw [← pow_mul, ← pow_succ'] at h2
    have h3 := congrArg star h2
    rwa [star_pow, star_star, star_one] at h3

lemma diagPhase_conj_Z {lam : ℂ} (h : lam * star lam = 1) :
    diagPhase lam * Z1 * star (diagPhase lam) = Z1 := by
  rw [diagPhase_comm_Z, mul_assoc, diagPhase_mul_star, h, diagPhase_one, mul_one]

lemma mem_of_pow_aux (k : ℕ) {lam : ℂ} (h : lam ^ (2 ^ (k + 1)) = 1) :
    diagPhase lam ∈ hierarchy 1 (k + 1) := by
  induction k generalizing lam with
  | zero => exact mem_hierarchy_one.2 ((diagPhase_mem_pauliGroup_iff lam).2 (by simpa using h))
  | succ k ih =>
    have hunit : lam * star lam = 1 := unit_of_pow_eq_one h (by positivity)
    -- the conjugate of `X`
    have hX : diagPhase lam * X1 * star (diagPhase lam) ∈ hierarchy 1 (k + 1) := by
      rw [diagPhase_conj_X hunit]
      have hμ : (star lam ^ 2) ^ (2 ^ (k + 1)) = 1 := by
        rw [← pow_mul, ← pow_succ', ← star_pow, h, star_one]
      have hD := pauli_mul_mem_hierarchy X1_mem k (ih hμ)
      cases k with
      | zero => exact smul_mem_hierarchy_of_pow_four (by simpa using h) 0 hD
      | succ k => exact smul_mem_hierarchy_of_unit hunit k hD
    refine mem_hierarchy_add_two.2 ⟨diagPhase_mem_unitary hunit, fun P hP => ?_⟩
    obtain ⟨c, w, hc4, rfl⟩ := hP
    have key : diagPhase lam * (c • pauli 1 w) * star (diagPhase lam) =
        c • (diagPhase lam * pauli 1 w * star (diagPhase lam)) := by
      rw [mul_smul_comm, smul_mul_assoc]
    rw [key]
    refine smul_mem_hierarchy_of_pow_four hc4 k ?_
    rw [eq_lab1 w]
    rcases label1_cases (w 0) with h' | h' | h' | h' <;> rw [h']
    · rw [show lab1 (0, 0) = (0 : Label 1) from rfl, pauli_zero, mul_one, diagPhase_mul_star,
        hunit, diagPhase_one]
      exact pauliGroup_subset_hierarchy k one_mem_pauliGroup
    · exact (diagPhase_conj_Z hunit).symm ▸ pauliGroup_subset_hierarchy k Z1_mem
    · exact hX
    · rw [show pauli 1 (lab1 (1, 1)) = Y1 from rfl, Y1_eq, mul_smul_comm, smul_mul_assoc]
      refine smul_mem_hierarchy_of_pow_four Complex.I_pow_four k ?_
      have : diagPhase lam * (X1 * Z1) * star (diagPhase lam) =
          (diagPhase lam * X1 * star (diagPhase lam)) * (diagPhase lam * Z1 * star (diagPhase lam)) := by
        have hs : star (diagPhase lam) * diagPhase lam = 1 := star_diagPhase_mul hunit
        calc diagPhase lam * (X1 * Z1) * star (diagPhase lam)
            = diagPhase lam * X1 * (star (diagPhase lam) * diagPhase lam) * Z1 *
                star (diagPhase lam) := by rw [hs, mul_one, mul_assoc (diagPhase lam) X1 Z1]
          _ = _ := by simp only [mul_assoc]
      rw [this, diagPhase_conj_Z hunit]
      exact mul_pauli_mem_hierarchy Z1_mem k hX

/-- **One-qubit CGK criterion.** For `k ≥ 1`, `diag(1, λ) ∈ 𝒞_k(1)` iff `λ^{2^k} = 1`. -/
theorem diagPhase_mem_hierarchy_iff' (k : ℕ) (hk : 1 ≤ k) (lam : ℂ) :
    diagPhase lam ∈ hierarchy 1 k ↔ lam ^ (2 ^ k) = 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine ⟨fun h => ?_, mem_of_pow_aux j⟩
  cases j with
  | zero => simpa using (diagPhase_mem_pauliGroup_iff lam).1 (mem_hierarchy_one.1 h)
  | succ j => exact pow_of_mem_aux j h

end SemiClifford4Q
