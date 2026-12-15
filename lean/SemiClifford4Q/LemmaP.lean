module

public import SemiClifford4Q.Rot

@[expose] public section

/-!
# Lemma P: GSC pairs of `rot(p, a) P_w rot(q, b)†`

REPORT.md, Section 3.5. The statements here hold for every number of qubits `n`.

* Angle-free cases (`p = 0`, `q = 0` or `p ≠ q`, both angles non-Gaussian):
  the pairs are exactly `(L, L)` with `p, q ∈ L` (`lemmaP_angle_free'`); for anticommuting labels there
  are none (`lemmaP_anticomm'`).
* Same label `p = q`: with `ν = a b̄` if `P_w` commutes with `P_p` and `ν = a b` otherwise, the pairs
  are all `(L, L)` if `ν ∈ μ_2`, all `(L, t_p L)` if `ν ∈ μ_4 \ μ_2`, and `(L, L)` with `p ∈ L`
  if `ν ∉ μ_4`.
-/

namespace SemiClifford4Q

open Matrix

variable {n : ℕ}

/-! ### Generic tools -/

lemma mem_of_mapsAlg_coef {V : Op n} {L M : Submodule (ZMod 2) (Label n)} (h : MapsAlg V L M)
    {v : Label n} (hv : v ∈ L) {u : Label n} (hu : coefL u (conj V (pauli n v)) ≠ 0) : u ∈ M :=
  mem_of_coefL_ne_zero (conj_mem_of_mapsAlg h hv) hu

lemma eq_of_le_of_isLagrangian {L M : Submodule (ZMod 2) (Label n)} (hL : IsLagrangian L)
    (hM : IsLagrangian M) (hLM : L ≤ M) : L = M :=
  Submodule.eq_of_le_of_finrank_eq hLM (hL.2.trans hM.2.symm)

lemma mapsAlg_iff_eq {U : Op n} {L L' M : Submodule (ZMod 2) (Label n)} (h0 : MapsAlg U L L') :
    MapsAlg U L M ↔ M = L' :=
  ⟨fun h => (mapsAlg_unique h0 h).symm, fun h => h ▸ h0⟩

lemma mapsAlg_one (L : Submodule (ZMod 2) (Label n)) : MapsAlg (1 : Op n) L L :=
  map_conj_one _

lemma mem_of_add_mem {L : Submodule (ZMod 2) (Label n)} {p v : Label n} (h1 : p + v ∈ L)
    (h2 : v ∈ L) : p ∈ L := by
  have := L.sub_mem h1 h2
  rwa [add_sub_cancel_right] at this

lemma unit_mul {x y : ℂ} (hx : x * star x = 1) (hy : y * star y = 1) :
    x * y * star (x * y) = 1 := by
  rw [star_mul', show x * y * (star x * star y) = (x * star x) * (y * star y) by ring, hx, hy,
    one_mul]

lemma star_pow_four_ne_one {b : ℂ} (hb4 : b ^ 4 ≠ 1) : star b ^ 4 ≠ 1 := by
  intro h
  apply hb4
  rw [← star_star (b ^ 4), star_pow, h, star_one]

/-! ### Label arithmetic in characteristic two -/

lemma ne_zero_of_omega_eq_one {v p : Label n} (h : omega v p = 1) : p ≠ 0 := by
  rintro rfl
  rw [omega_zero_right] at h
  exact zero_ne_one h

lemma add_ne_self {p v : Label n} (hp : p ≠ 0) : p + v ≠ v := by
  intro h
  exact hp (by simpa using h)

lemma ne_add_add {p q v : Label n} (hpq : p ≠ q) : v ≠ p + (q + v) := by
  intro h
  apply hpq
  apply label_eq_of_add_eq_zero
  have : p + q + v = 0 + v := by rw [zero_add, add_assoc]; exact h.symm
  exact add_right_cancel this

/-! ### Pauli coefficients of `rot(p, a) P_v rot(p, a)†` -/

section Coef

variable {a : ℂ}

lemma coefL_conj_rot_self (p v : Label n) (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1) :
    coefL v (conj (rot p a) (pauli n v)) ≠ 0 := by
  rcases zmod2_cases (omega v p) with h | h
  · rw [conj_rot_pauli_of_comm h ha, coefL_pauli, ite_eq_left rfl]
    exact one_ne_zero
  · rw [conj_rot_pauli_of_anticomm h ha, map_add, coefL_smul_pauli, coefL_smul_pauli, ite_eq_left rfl,
      ite_eq_right (add_ne_self (ne_zero_of_omega_eq_one h)).symm, add_zero]
    exact cr_ne_zero ha ha4

lemma coefL_conj_rot_add {p v : Label n} (h : omega v p = 1) (ha : a * star a = 1)
    (ha4 : a ^ 4 ≠ 1) : coefL (p + v) (conj (rot p a) (pauli n v)) ≠ 0 := by
  rw [conj_rot_pauli_of_anticomm h ha, map_add, coefL_smul_pauli, coefL_smul_pauli,
    ite_eq_right (add_ne_self (ne_zero_of_omega_eq_one h)), ite_eq_left rfl, zero_add]
  exact mul_ne_zero (ci_ne_zero ha ha4) (phase_ne_zero p v)

lemma coefL_conj_rot_eq_zero {p v u : Label n} (h1 : u ≠ v) (h2 : u ≠ p + v)
    (ha : a * star a = 1) : coefL u (conj (rot p a) (pauli n v)) = 0 := by
  rcases zmod2_cases (omega v p) with h | h
  · rw [conj_rot_pauli_of_comm h ha, coefL_pauli, ite_eq_right h1]
  · rw [conj_rot_pauli_of_anticomm h ha, map_add, coefL_smul_pauli, coefL_smul_pauli, ite_eq_right h1,
      ite_eq_right h2, add_zero]

end Coef

/-! ### One non-Gaussian rotation -/

/-- A rotation `rot(p, a)` with `a ∉ μ_4` has exactly the GSC pairs `(L, L)` with `p ∈ L`. -/
theorem mapsAlg_rot_iff {p : Label n} {a : ℂ} (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1)
    {L M : Submodule (ZMod 2) (Label n)} (hL : IsLagrangian L) (hM : IsLagrangian M) :
    MapsAlg (rot p a) L M ↔ p ∈ L ∧ M = L := by
  constructor
  · intro h
    have hEq := eq_of_le_of_isLagrangian hL hM fun v hv =>
      mem_of_mapsAlg_coef h hv (coefL_conj_rot_self p v ha ha4)
    refine ⟨?_, hEq.symm⟩
    by_contra hp
    obtain ⟨v, hv, hvp⟩ := exists_omega_eq_one hL hp
    have h1 := mem_of_mapsAlg_coef h hv (coefL_conj_rot_add hvp ha ha4)
    rw [← hEq] at h1
    exact hp (mem_of_add_mem h1 hv)
  · rintro ⟨hp, rfl⟩
    exact mapsAlg_self_of_fix fun v hv => conj_rot_pauli_of_comm (hL.1 v hv p hp) ha

/-! ### Two non-Gaussian rotations about distinct nonzero labels -/

section TwoRot

variable {p q : Label n} {a b : ℂ}

lemma conj_rot_rot_of_comm {v : Label n} (h : omega v q = 0) (hb : b * star b = 1) :
    conj (rot p a * rot q b) (pauli n v) = conj (rot p a) (pauli n v) := by
  rw [conj_mul, LinearMap.comp_apply, conj_rot_pauli_of_comm h hb]

lemma conj_rot_rot_of_anticomm {v : Label n} (h : omega v q = 1) (hb : b * star b = 1) :
    conj (rot p a * rot q b) (pauli n v) =
      cr b • conj (rot p a) (pauli n v) + (ci b * phase q v) • conj (rot p a) (pauli n (q + v)) := by
  rw [conj_mul, LinearMap.comp_apply, conj_rot_pauli_of_anticomm h hb, map_add, map_smul, map_smul]

variable (hq : q ≠ 0) (hpq : p ≠ q) (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1)
  (hb : b * star b = 1) (hb4 : b ^ 4 ≠ 1)
include hq hpq ha ha4 hb hb4

lemma coefL_conj_rot_rot_self (v : Label n) :
    coefL v (conj (rot p a * rot q b) (pauli n v)) ≠ 0 := by
  rcases zmod2_cases (omega v q) with h | h
  · rw [conj_rot_rot_of_comm h hb]
    exact coefL_conj_rot_self p v ha ha4
  · rw [conj_rot_rot_of_anticomm h hb, map_add, map_smul, map_smul,
      coefL_conj_rot_eq_zero (add_ne_self hq).symm (ne_add_add hpq) ha, smul_zero, add_zero,
      smul_eq_mul]
    exact mul_ne_zero (cr_ne_zero hb hb4) (coefL_conj_rot_self p v ha ha4)

lemma coefL_conj_rot_rot_left {v : Label n} (hvp : omega v p = 1) :
    coefL (p + v) (conj (rot p a * rot q b) (pauli n v)) ≠ 0 := by
  rcases zmod2_cases (omega v q) with h | h
  · rw [conj_rot_rot_of_comm h hb]
    exact coefL_conj_rot_add hvp ha ha4
  · have e1 : p + v ≠ q + v := fun e => hpq (add_right_cancel e)
    have e2 : p + v ≠ p + (q + v) := fun e => add_ne_self hq (add_left_cancel e).symm
    rw [conj_rot_rot_of_anticomm h hb, map_add, map_smul, map_smul,
      coefL_conj_rot_eq_zero e1 e2 ha, smul_zero, add_zero, smul_eq_mul]
    exact mul_ne_zero (cr_ne_zero hb hb4) (coefL_conj_rot_add hvp ha ha4)

lemma coefL_conj_rot_rot_right {v : Label n} (hvq : omega v q = 1) :
    coefL (q + v) (conj (rot p a * rot q b) (pauli n v)) ≠ 0 := by
  have e1 : q + v ≠ v := add_ne_self hq
  have e2 : q + v ≠ p + v := fun e => hpq (add_right_cancel e).symm
  rw [conj_rot_rot_of_anticomm hvq hb, map_add, map_smul, map_smul,
    coefL_conj_rot_eq_zero e1 e2 ha, smul_zero, zero_add, smul_eq_mul]
  exact mul_ne_zero (mul_ne_zero (ci_ne_zero hb hb4) (phase_ne_zero q v))
    (coefL_conj_rot_self p (q + v) ha ha4)

/-- Two non-Gaussian rotations about distinct nonzero labels: every GSC pair is `(L, L)` with
`p, q ∈ L`. -/
theorem mapsAlg_rot_mul_rot {L M : Submodule (ZMod 2) (Label n)} (hL : IsLagrangian L)
    (hM : IsLagrangian M) (h : MapsAlg (rot p a * rot q b) L M) : p ∈ L ∧ q ∈ L ∧ M = L := by
  have hEq := eq_of_le_of_isLagrangian hL hM fun v hv =>
    mem_of_mapsAlg_coef h hv (coefL_conj_rot_rot_self hq hpq ha ha4 hb hb4 v)
  refine ⟨?_, ?_, hEq.symm⟩
  · by_contra hpL
    obtain ⟨v, hv, hvp⟩ := exists_omega_eq_one hL hpL
    have h1 := mem_of_mapsAlg_coef h hv (coefL_conj_rot_rot_left hq hpq ha ha4 hb hb4 hvp)
    rw [← hEq] at h1
    exact hpL (mem_of_add_mem h1 hv)
  · by_contra hqL
    obtain ⟨v, hv, hvq⟩ := exists_omega_eq_one hL hqL
    have h1 := mem_of_mapsAlg_coef h hv (coefL_conj_rot_rot_right hq hpq ha ha4 hb hb4 hvq)
    rw [← hEq] at h1
    exact hqL (mem_of_add_mem h1 hv)

end TwoRot

lemma mapsAlg_rot_mul_rot_self {p q : Label n} {a b : ℂ} (ha : a * star a = 1)
    (hb : b * star b = 1) {L : Submodule (ZMod 2) (Label n)} (hL : IsLagrangian L) (hp : p ∈ L)
    (hq : q ∈ L) : MapsAlg (rot p a * rot q b) L L :=
  mapsAlg_self_of_fix fun v hv => by
    rw [conj_rot_rot_of_comm (hL.1 v hv q hq) hb, conj_rot_pauli_of_comm (hL.1 v hv p hp) ha]

/-! ### Moving the Pauli through the right rotation -/

/-- `rot(p, a) P_w rot(q, b)† = c · rot(p, a) rot(q, β) P_w` with `|c| = 1`, where `β = b̄` if `P_w`
commutes with `P_q` and `β = b` otherwise. -/
lemma mapsAlg_lemmaP_iff (p q w : Label n) (a : ℂ) {b : ℂ} (hb : b * star b = 1)
    (L M : Submodule (ZMod 2) (Label n)) :
    MapsAlg (rot p a * pauli n w * star (rot q b)) L M ↔
      MapsAlg (rot p a * rot q (if omega w q = 0 then star b else b)) L M := by
  rcases zmod2_cases (omega w q) with h | h
  · rw [ite_eq_left h, star_rot, mul_assoc, pauli_mul_rot_of_comm h, ← mul_assoc,
      mapsAlg_mul_pauli_iff]
  · rw [ite_eq_right (by rw [h]; exact one_ne_zero), star_rot, mul_assoc,
      pauli_mul_rot_of_anticomm h (star_unit hb), star_star, mul_smul_comm,
      mapsAlg_smul_iff _ (star_unit hb), ← mul_assoc, mapsAlg_mul_pauli_iff]

lemma mem_gscPairs_iff (U : Op n) (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs U ↔ IsLagrangian L ∧ IsLagrangian M ∧ MapsAlg U L M := Iff.rfl

/-! ### Lemma P -/

/-- **Lemma P, angle-free part.** If `p = 0`, `q = 0` or `p ≠ q`, and both angles are
non-Gaussian, the GSC pairs of `rot(p, a) P_w rot(q, b)†` are exactly the pairs `(L, L)` with
`p, q ∈ L`; they do not depend on the angles. -/
theorem lemmaP_angle_free' {p q w : Label n} (hpq : p = 0 ∨ q = 0 ∨ p ≠ q) {a b : ℂ}
    (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1) (hb : b * star b = 1) (hb4 : b ^ 4 ≠ 1)
    (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot q b)) ↔
      IsLagrangian L ∧ p ∈ L ∧ q ∈ L ∧ M = L := by
  rw [mem_gscPairs_iff, mapsAlg_lemmaP_iff p q w a hb]
  set β := if omega w q = 0 then star b else b with hβ
  have hβu : β * star β = 1 := by
    rw [hβ]
    split_ifs
    · exact star_unit hb
    · exact hb
  have hβ4 : β ^ 4 ≠ 1 := by
    rw [hβ]
    split_ifs
    · exact star_pow_four_ne_one hb4
    · exact hb4
  constructor
  · rintro ⟨hL, hM, h⟩
    by_cases hq0 : q = 0
    · subst hq0
      rw [rot_zero_label, mul_one, mapsAlg_rot_iff ha ha4 hL hM] at h
      exact ⟨hL, h.1, L.zero_mem, h.2⟩
    have hne : p ≠ q := by
      rintro rfl
      rcases hpq with h | h | h
      exacts [hq0 h, hq0 h, h rfl]
    exact ⟨hL, mapsAlg_rot_mul_rot hq0 hne ha ha4 hβu hβ4 hL hM h⟩
  · rintro ⟨hL, hp, hq, rfl⟩
    exact ⟨hL, hL, mapsAlg_rot_mul_rot_self ha hβu hL hp hq⟩

/-- **Lemma P, anticommuting labels.** If `P_p` and `P_q` anticommute and both angles are
non-Gaussian, `rot(p, a) P_w rot(q, b)†` has no GSC pair at all. -/
theorem lemmaP_anticomm' {p q w : Label n} (h : omega p q = 1) {a b : ℂ} (ha : a * star a = 1)
    (ha4 : a ^ 4 ≠ 1) (hb : b * star b = 1) (hb4 : b ^ 4 ≠ 1) :
    gscPairs (rot p a * pauli n w * star (rot q b)) = ∅ := by
  have hpq : p ≠ q := by
    rintro rfl
    rw [omega_self] at h
    exact zero_ne_one h
  refine Set.eq_empty_iff_forall_notMem.2 fun ⟨L, M⟩ hLM => ?_
  obtain ⟨hL, hp, hq, -⟩ := (lemmaP_angle_free' (Or.inr (Or.inr hpq)) ha ha4 hb hb4 L M).1 hLM
  rw [hL.1 p hp q hq] at h
  exact zero_ne_one h

section SameLabel

variable {p w : Label n} {a b ν : ℂ}

lemma mapsAlg_lemmaP_same_iff (hb : b * star b = 1)
    (hν : ν = if omega w p = 0 then a * star b else a * b) (L M : Submodule (ZMod 2) (Label n)) :
    MapsAlg (rot p a * pauli n w * star (rot p b)) L M ↔ MapsAlg (rot p ν) L M := by
  rw [mapsAlg_lemmaP_iff p p w a hb, rot_mul_rot, mul_ite, ← hν]

lemma unit_nu (ha : a * star a = 1) (hb : b * star b = 1)
    (hν : ν = if omega w p = 0 then a * star b else a * b) : ν * star ν = 1 := by
  rw [hν]
  split_ifs
  · exact unit_mul ha (star_unit hb)
  · exact unit_mul ha hb

/-- **Lemma P, same label, `ν ∈ μ_2`:** the GSC pairs are all `(L, L)`. -/
theorem lemmaP_same_label_mu2' (hb : b * star b = 1)
    (hν : ν = if omega w p = 0 then a * star b else a * b) (hν2 : ν ^ 2 = 1)
    (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot p b)) ↔ IsLagrangian L ∧ M = L := by
  rw [mem_gscPairs_iff, mapsAlg_lemmaP_same_iff hb hν]
  have key : MapsAlg (rot p ν) L M ↔ M = L := by
    have h0 : (ν - 1) * (ν + 1) = 0 := by linear_combination hν2
    rcases mul_eq_zero.1 h0 with h | h
    · rw [show ν = 1 by linear_combination h, rot_one]
      exact mapsAlg_iff_eq (mapsAlg_one L)
    · rw [show ν = -1 by linear_combination h, rot_neg_one]
      exact mapsAlg_iff_eq (mapsAlg_pauli p L)
  rw [key]
  constructor
  · rintro ⟨hL, -, h⟩
    exact ⟨hL, h⟩
  · rintro ⟨hL, rfl⟩
    exact ⟨hL, hL, rfl⟩

lemma ci_ne_zero_of_sq_eq_neg_one (hu : ν * star ν = 1) (hν2 : ν ^ 2 = -1) : ci ν ≠ 0 := by
  intro h
  have h1 : star ν = ν := by unfold ci at h; linear_combination 2 * h
  rw [h1] at hu
  have h2 : (2 : ℂ) = 0 := by linear_combination hν2 - hu
  norm_num at h2

lemma conj_rot_pauli_of_sq_eq_neg_one (hu : ν * star ν = 1) (hν2 : ν ^ 2 = -1) (v : Label n) :
    conj (rot p ν) (pauli n v) =
      (if omega v p = 0 then 1 else ci ν * phase p v) • pauli n (transvection p v) := by
  rcases zmod2_cases (omega v p) with h | h
  · rw [conj_rot_pauli_of_comm h hu, ite_eq_left h, one_smul, transvection, h, zero_smul, add_zero]
  · have hcr : cr ν = 0 := by
      unfold cr
      linear_combination (star ν / 2) * hν2 - (ν / 2) * hu
    rw [conj_rot_pauli_of_anticomm h hu, ite_eq_right (by rw [h]; exact one_ne_zero), hcr, zero_smul,
      zero_add, transvection, h, one_smul, add_comm]

/-- **Lemma P, same label, `ν ∈ μ_4 \ μ_2`:** the GSC pairs are all `(L, t_p L)`, where `t_p` is
the transvection `v ↦ v + ω(v, p) p`. -/
theorem lemmaP_same_label_mu4' (ha : a * star a = 1) (hb : b * star b = 1)
    (hν : ν = if omega w p = 0 then a * star b else a * b) (hν2 : ν ^ 2 = -1)
    (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot p b)) ↔
      IsLagrangian L ∧ (M : Set (Label n)) = transvection p '' (L : Set (Label n)) := by
  rw [mem_gscPairs_iff, mapsAlg_lemmaP_same_iff hb hν]
  have hu := unit_nu ha hb hν
  have h0 : MapsAlg (rot p ν) L (L.map (transvectionL p)) := by
    unfold MapsAlg
    rw [pauliAlg_eq_span, pauliAlg_eq_span, coe_map_transvectionL]
    refine map_span_pauli_of_forall (transvection p)
      (fun v => if omega v p = 0 then 1 else ci ν * phase p v) (fun v _ => ?_)
      (fun v _ => conj_rot_pauli_of_sq_eq_neg_one hu hν2 v)
    split_ifs
    · exact one_ne_zero
    · exact mul_ne_zero (ci_ne_zero_of_sq_eq_neg_one hu hν2) (phase_ne_zero p v)
  have hcoe : (M : Set (Label n)) = transvection p '' (L : Set (Label n)) ↔
      M = L.map (transvectionL p) := by
    rw [← coe_map_transvectionL]
    exact SetLike.coe_set_eq
  rw [mapsAlg_iff_eq h0, hcoe]
  constructor
  · rintro ⟨hL, -, h⟩
    exact ⟨hL, h⟩
  · rintro ⟨hL, rfl⟩
    exact ⟨hL, isLagrangian_map_transvection p hL, rfl⟩

/-- **Lemma P, same label, `ν ∉ μ_4`:** the GSC pairs are the `(L, L)` with `p ∈ L`. -/
theorem lemmaP_same_label_generic' (ha : a * star a = 1) (hb : b * star b = 1)
    (hν : ν = if omega w p = 0 then a * star b else a * b) (hν4 : ν ^ 4 ≠ 1)
    (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot p b)) ↔
      IsLagrangian L ∧ p ∈ L ∧ M = L := by
  rw [mem_gscPairs_iff, mapsAlg_lemmaP_same_iff hb hν]
  have hu := unit_nu ha hb hν
  constructor
  · rintro ⟨hL, hM, h⟩
    exact ⟨hL, (mapsAlg_rot_iff hu hν4 hL hM).1 h⟩
  · rintro ⟨hL, hp, rfl⟩
    exact ⟨hL, hL, (mapsAlg_rot_iff hu hν4 hL hL).2 ⟨hp, rfl⟩⟩

end SameLabel

end SemiClifford4Q
