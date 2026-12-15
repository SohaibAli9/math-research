module

public import SemiClifford4Q.Conj
public import SemiClifford4Q.HierarchyDefs

@[expose] public section

/-!
# Elementary closure properties of the Clifford hierarchy

* `𝒫(n)` is closed under products, adjoints and `μ_4` scalars, and consists of unitaries.
* `𝒫(n) ⊆ 𝒞_k(n)` for every `k ≥ 1`.
* `𝒞_k(n)` is closed under left and right multiplication by Paulis, under conjugation by Paulis,
  under `μ_4` scalars, and (for `k ≥ 2`) under all unit scalars.
-/

namespace SemiClifford4Q

open Matrix

variable {n : ℕ}

lemma unit_of_norm_eq_one {c : ℂ} (h : ‖c‖ = 1) : c * star c = 1 := by
  rw [show star c = (starRingEnd ℂ) c from rfl, Complex.mul_conj', h]
  simp

lemma unit_of_pow_eq_one {c : ℂ} {m : ℕ} (h : c ^ m = 1) (hm : m ≠ 0) : c * star c = 1 :=
  unit_of_norm_eq_one (Complex.norm_eq_one_of_pow_eq_one h hm)

lemma mem_hierarchy_one {U : Op n} : U ∈ hierarchy n 1 ↔ U ∈ pauliGroup n := by
  rw [hierarchy]

lemma mem_hierarchy_add_two {U : Op n} {k : ℕ} :
    U ∈ hierarchy n (k + 2) ↔
      U ∈ unitary (Op n) ∧ ∀ P ∈ pauliGroup n, U * P * star U ∈ hierarchy n (k + 1) := by
  rw [hierarchy]
  rfl

lemma pauli_mem_pauliGroup (v : Label n) : pauli n v ∈ pauliGroup n :=
  ⟨1, v, one_pow 4, (one_smul ℂ _).symm⟩

lemma one_mem_pauliGroup : (1 : Op n) ∈ pauliGroup n := by
  rw [← pauli_zero]
  exact pauli_mem_pauliGroup 0

lemma pauliGroup_mul {P Q : Op n} (hP : P ∈ pauliGroup n) (hQ : Q ∈ pauliGroup n) :
    P * Q ∈ pauliGroup n := by
  obtain ⟨c, v, hc, rfl⟩ := hP
  obtain ⟨d, w, hd, rfl⟩ := hQ
  refine ⟨c * d * phase v w, v + w, ?_, ?_⟩
  · rw [mul_pow, mul_pow, hc, hd, phase_pow_four]
    ring
  · rw [smul_mul_smul_comm, pauli_mul, smul_smul]

lemma pauliGroup_smul {c : ℂ} (hc : c ^ 4 = 1) {P : Op n} (hP : P ∈ pauliGroup n) :
    c • P ∈ pauliGroup n := by
  obtain ⟨d, v, hd, rfl⟩ := hP
  exact ⟨c * d, v, by rw [mul_pow, hc, hd, one_mul], by rw [smul_smul]⟩

lemma pauliGroup_star {P : Op n} (hP : P ∈ pauliGroup n) : star P ∈ pauliGroup n := by
  obtain ⟨c, v, hc, rfl⟩ := hP
  refine ⟨star c, v, ?_, ?_⟩
  · rw [← star_pow, hc, star_one]
  · rw [star_smul, pauli_star]

lemma pauliGroup_mem_unitary {P : Op n} (hP : P ∈ pauliGroup n) : P ∈ unitary (Op n) := by
  obtain ⟨c, v, hc, rfl⟩ := hP
  have hu := unit_of_pow_eq_one hc (by norm_num)
  rw [Unitary.mem_iff, star_smul, pauli_star, smul_mul_smul_comm, smul_mul_smul_comm,
    pauli_mul_self, mul_comm (star c) c, hu, one_smul]
  exact ⟨rfl, rfl⟩

lemma pauliGroup_conj {P Q : Op n} (hP : P ∈ pauliGroup n) (hQ : Q ∈ pauliGroup n) :
    P * Q * star P ∈ pauliGroup n :=
  pauliGroup_mul (pauliGroup_mul hP hQ) (pauliGroup_star hP)

lemma hierarchy_mem_unitary {U : Op n} {k : ℕ} (hU : U ∈ hierarchy n (k + 1)) :
    U ∈ unitary (Op n) := by
  cases k with
  | zero => exact pauliGroup_mem_unitary (mem_hierarchy_one.1 hU)
  | succ k => exact (mem_hierarchy_add_two.1 hU).1

/-- `𝒫(n) ⊆ 𝒞_{k+1}(n)`. -/
lemma pauliGroup_subset_hierarchy (k : ℕ) {P : Op n} (hP : P ∈ pauliGroup n) :
    P ∈ hierarchy n (k + 1) := by
  induction k generalizing P with
  | zero => exact mem_hierarchy_one.2 hP
  | succ k ih =>
    exact mem_hierarchy_add_two.2 ⟨pauliGroup_mem_unitary hP, fun Q hQ =>
      ih (pauliGroup_conj hP hQ)⟩

lemma star_conj (P A : Op n) : star (P * A * star P) = P * star A * star P := by
  simp only [star_mul, star_star, mul_assoc]

/-- Conjugation by a Pauli preserves every level of the hierarchy. -/
lemma conj_mem_hierarchy {P : Op n} (hP : P ∈ pauliGroup n) (k : ℕ) {A : Op n}
    (hA : A ∈ hierarchy n (k + 1)) : P * A * star P ∈ hierarchy n (k + 1) := by
  induction k generalizing A with
  | zero => exact mem_hierarchy_one.2 (pauliGroup_conj hP (mem_hierarchy_one.1 hA))
  | succ k ih =>
    obtain ⟨hAu, hAc⟩ := mem_hierarchy_add_two.1 hA
    have hPu := pauliGroup_mem_unitary hP
    refine mem_hierarchy_add_two.2 ⟨?_, fun Q hQ => ?_⟩
    · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hPu hAu) (Unitary.star_mem hPu)
    · have hQ' : star P * Q * P ∈ pauliGroup n := by
        simpa using pauliGroup_conj (pauliGroup_star hP) hQ
      have key : P * A * star P * Q * star (P * A * star P) =
          P * (A * (star P * Q * P) * star A) * star P := by
        rw [star_conj]
        simp only [mul_assoc]
      rw [key]
      exact ih (hAc _ hQ')

lemma mul_pauli_mem_hierarchy {P : Op n} (hP : P ∈ pauliGroup n) (k : ℕ) {A : Op n}
    (hA : A ∈ hierarchy n (k + 1)) : A * P ∈ hierarchy n (k + 1) := by
  cases k with
  | zero => exact mem_hierarchy_one.2 (pauliGroup_mul (mem_hierarchy_one.1 hA) hP)
  | succ k =>
    obtain ⟨hAu, hAc⟩ := mem_hierarchy_add_two.1 hA
    refine mem_hierarchy_add_two.2 ⟨Submonoid.mul_mem _ hAu (pauliGroup_mem_unitary hP),
      fun Q hQ => ?_⟩
    have key : A * P * Q * star (A * P) = A * (P * Q * star P) * star A := by
      simp only [star_mul, mul_assoc]
    rw [key]
    exact hAc _ (pauliGroup_conj hP hQ)

lemma pauli_mul_mem_hierarchy {P : Op n} (hP : P ∈ pauliGroup n) (k : ℕ) {A : Op n}
    (hA : A ∈ hierarchy n (k + 1)) : P * A ∈ hierarchy n (k + 1) := by
  cases k with
  | zero => exact mem_hierarchy_one.2 (pauliGroup_mul hP (mem_hierarchy_one.1 hA))
  | succ k =>
    obtain ⟨hAu, hAc⟩ := mem_hierarchy_add_two.1 hA
    refine mem_hierarchy_add_two.2 ⟨Submonoid.mul_mem _ (pauliGroup_mem_unitary hP) hAu,
      fun Q hQ => ?_⟩
    have key : P * A * Q * star (P * A) = P * (A * Q * star A) * star P := by
      simp only [star_mul, mul_assoc]
    rw [key]
    exact conj_mem_hierarchy hP k (hAc _ hQ)

/-- `𝒞_k(n)`, `k ≥ 2`, is closed under unit scalars. -/
lemma smul_mem_hierarchy_of_unit {c : ℂ} (hc : c * star c = 1) (k : ℕ) {A : Op n}
    (hA : A ∈ hierarchy n (k + 2)) : c • A ∈ hierarchy n (k + 2) := by
  obtain ⟨hAu, hAc⟩ := mem_hierarchy_add_two.1 hA
  refine mem_hierarchy_add_two.2 ⟨?_, fun Q hQ => ?_⟩
  · rw [Unitary.mem_iff] at hAu ⊢
    rw [star_smul, smul_mul_smul_comm, smul_mul_smul_comm, hAu.1, hAu.2, mul_comm (star c) c, hc,
      one_smul]
    exact ⟨rfl, rfl⟩
  · have key : c • A * Q * star (c • A) = A * Q * star A := by
      rw [star_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, hc, one_smul]
    rw [key]
    exact hAc Q hQ

/-- `𝒞_k(n)`, `k ≥ 1`, is closed under `μ_4` scalars. -/
lemma smul_mem_hierarchy_of_pow_four {c : ℂ} (hc : c ^ 4 = 1) (k : ℕ) {A : Op n}
    (hA : A ∈ hierarchy n (k + 1)) : c • A ∈ hierarchy n (k + 1) := by
  cases k with
  | zero => exact mem_hierarchy_one.2 (pauliGroup_smul hc (mem_hierarchy_one.1 hA))
  | succ k => exact smul_mem_hierarchy_of_unit (unit_of_pow_eq_one hc (by norm_num)) k hA

end SemiClifford4Q
