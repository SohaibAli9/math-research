module

public import SemiClifford4Q.Hierarchy

@[expose] public section

/-!
# Pauli rotations `rot(P_p, ν)`: algebraic identities and conjugation of Paulis

* `rot(p, a) rot(p, b) = rot(p, ab)`;
* `P_w rot(p, a) = rot(p, a) P_w` if `ω(w, p) = 0`, and `= a rot(p, ā) P_w` if `ω(w, p) = 1`;
* `rot(p, a) P_v rot(p, a)† = P_v` if `ω(v, p) = 0`, and
  `= Re(a) P_v + (ā - a)/2 · P_p P_v` if `ω(v, p) = 1`.
-/

namespace SemiClifford4Q

open Matrix

variable {n : ℕ}

lemma rot_eq (p : Label n) (ν : ℂ) :
    rot p ν = ((1 + ν) / 2) • (1 : Op n) + ((1 - ν) / 2) • pauli n p := by
  unfold rot
  module

lemma rot_zero_label (ν : ℂ) : rot (0 : Label n) ν = 1 := by
  rw [rot_eq, pauli_zero]
  module

lemma rot_one (p : Label n) : rot p 1 = 1 := by
  rw [rot_eq]
  norm_num

lemma rot_neg_one (p : Label n) : rot p (-1) = pauli n p := by
  rw [rot_eq]
  norm_num

lemma rot_mul_rot (p : Label n) (a b : ℂ) : rot p a * rot p b = rot p (a * b) := by
  rw [rot_eq, rot_eq, rot_eq]
  simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, pauli_mul_self]
  module

lemma star_rot (p : Label n) (a : ℂ) : star (rot p a) = rot p (star a) := by
  rw [rot_eq, rot_eq, star_add, star_smul, star_smul, star_one, pauli_star]
  simp

lemma pauli_comm_of_omega_eq_zero {v w : Label n} (h : omega v w = 0) :
    pauli n v * pauli n w = pauli n w * pauli n v := by
  rw [pauli_comm, h, sgn_zero, one_smul]

lemma pauli_anticomm_of_omega_eq_one {v w : Label n} (h : omega v w = 1) :
    pauli n v * pauli n w = -(pauli n w * pauli n v) := by
  rw [pauli_comm, h, sgn_one, neg_one_smul]

lemma pauli_mul_rot_of_comm {w p : Label n} (h : omega w p = 0) (a : ℂ) :
    pauli n w * rot p a = rot p a * pauli n w := by
  rw [rot_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_one, one_mul, pauli_comm_of_omega_eq_zero h]

lemma star_unit {a : ℂ} (h : a * star a = 1) : star a * star (star a) = 1 := by
  rw [star_star, mul_comm, h]

lemma pauli_mul_rot_of_anticomm {w p : Label n} (h : omega w p = 1) {a : ℂ}
    (ha : a * star a = 1) : pauli n w * rot p a = a • (rot p (star a) * pauli n w) := by
  rw [rot_eq, rot_eq]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  rw [pauli_anticomm_of_omega_eq_one h, smul_add, smul_smul, smul_smul]
  have e1 : a * ((1 + star a) / 2) = (1 + a) / 2 := by linear_combination ha / 2
  have e2 : a * ((1 - star a) / 2) = -((1 - a) / 2) := by linear_combination (-1 / 2 : ℂ) * ha
  rw [e1, e2, neg_smul, smul_neg]

/-- `Re(a) = (a + ā)/2`, the coefficient of `P_v` in `rot P_v rot†` for anticommuting `v`. -/
noncomputable def cr (a : ℂ) : ℂ := (a + star a) / 2

/-- `(ā - a)/2`, the coefficient of `P_p P_v` in `rot P_v rot†` for anticommuting `v`. -/
noncomputable def ci (a : ℂ) : ℂ := (star a - a) / 2

lemma cr_ne_zero {a : ℂ} (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1) : cr a ≠ 0 := by
  intro h
  apply ha4
  have h1 : star a = -a := by unfold cr at h; linear_combination 2 * h
  rw [h1] at ha
  linear_combination (1 - a ^ 2) * ha

lemma ci_ne_zero {a : ℂ} (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1) : ci a ≠ 0 := by
  intro h
  apply ha4
  have h1 : star a = a := by unfold ci at h; linear_combination 2 * h
  rw [h1] at ha
  linear_combination (a ^ 2 + 1) * ha

lemma conj_rot_pauli_of_comm {p v : Label n} (h : omega v p = 0) {a : ℂ} (ha : a * star a = 1) :
    conj (rot p a) (pauli n v) = pauli n v := by
  rw [conj_apply, star_rot, mul_assoc, pauli_mul_rot_of_comm h, ← mul_assoc, rot_mul_rot, ha,
    rot_one, one_mul]

lemma conj_rot_pauli_of_anticomm {p v : Label n} (h : omega v p = 1) {a : ℂ}
    (ha : a * star a = 1) :
    conj (rot p a) (pauli n v) = cr a • pauli n v + (ci a * phase p v) • pauli n (p + v) := by
  rw [conj_apply, star_rot, mul_assoc, pauli_mul_rot_of_anticomm h (star_unit ha), star_star,
    mul_smul_comm, ← mul_assoc, rot_mul_rot, rot_eq]
  simp only [add_mul, smul_mul_assoc, one_mul]
  rw [pauli_mul, smul_add, smul_smul, smul_smul, smul_smul]
  have e1 : star a * ((1 + a * a) / 2) = cr a := by
    unfold cr
    linear_combination (a / 2) * ha
  have e2 : star a * ((1 - a * a) / 2) * phase p v = ci a * phase p v := by
    unfold ci
    linear_combination (-(a * phase p v) / 2) * ha
  rw [e1, e2]

lemma coefL_smul_pauli (u v : Label n) (c : ℂ) :
    coefL u (c • pauli n v) = if u = v then c else 0 := by
  rw [map_smul, coefL_pauli, smul_eq_mul]
  split_ifs <;> simp

lemma conj_mem_of_mapsAlg {V : Op n} {L M : Submodule (ZMod 2) (Label n)} (h : MapsAlg V L M)
    {v : Label n} (hv : v ∈ L) : conj V (pauli n v) ∈ pauliAlg M := by
  rw [← h]
  exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨v, hv, rfl⟩)

lemma mapsAlg_self_of_fix {V : Op n} {L : Submodule (ZMod 2) (Label n)}
    (h : ∀ v ∈ L, conj V (pauli n v) = pauli n v) : MapsAlg V L L := by
  unfold MapsAlg
  rw [pauliAlg_eq_span, map_span_pauli_of_forall id (fun _ => 1) (fun _ _ => one_ne_zero)
    (fun v hv => by rw [h v hv, one_smul, id]), Set.image_id]

end SemiClifford4Q
