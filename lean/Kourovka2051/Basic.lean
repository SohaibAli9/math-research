module

public import Mathlib

@[expose] public section

/-!
# Kourovka 20.51: basic definitions and a semidirect product class formula

`Realizable t` says that `t` is the number of conjugacy classes of a finite nonabelian group of
odd order. The main lemma of this file counts commuting pairs in `ZMod s ⋊ Q`, where `Q` acts
through a character `χ : Q →* (ZMod s)ˣ` such that `χ q - 1` is a unit whenever `χ q ≠ 1`.
-/

set_option linter.unusedSectionVars false

namespace Kourovka2051

open Finset

/-- `t` is the number of conjugacy classes of a finite nonabelian group of odd order. -/
def Realizable (t : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t

variable {s : ℕ}

/-- Multiplication by a unit, as an automorphism of `Multiplicative (ZMod s)`. -/
def mulUnitAut : (ZMod s)ˣ →* MulAut (Multiplicative (ZMod s)) where
  toFun v :=
    { toFun := fun x => Multiplicative.ofAdd ((v : ZMod s) * Multiplicative.toAdd x)
      invFun := fun x =>
        Multiplicative.ofAdd (((v⁻¹ : (ZMod s)ˣ) : ZMod s) * Multiplicative.toAdd x)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp [mul_add] }
  map_one' := by ext x; simp
  map_mul' := fun v w => by ext x; simp [mul_assoc]

@[simp] lemma mulUnitAut_apply (v : (ZMod s)ˣ) (x : Multiplicative (ZMod s)) :
    mulUnitAut v x = Multiplicative.ofAdd ((v : ZMod s) * Multiplicative.toAdd x) := rfl

/-- Solutions of `u * y' = v * y` when each of `u`, `v` is zero or a unit. -/
lemma card_sol [NeZero s] (u v : ZMod s) (hu : u = 0 ∨ IsUnit u) (hv : v = 0 ∨ IsUnit v) :
    Nat.card {p : ZMod s × ZMod s // u * p.2 = v * p.1} =
      if u = 0 ∧ v = 0 then s ^ 2 else s := by
  by_cases h0 : u = 0 ∧ v = 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd h0 h)]
    obtain ⟨rfl, rfl⟩ := h0
    simp only [zero_mul, Nat.card_eq_fintype_card, Fintype.card_subtype_true, Fintype.card_prod,
      ZMod.card, sq]
  rw [ite_eq_right_iff.mpr (fun h => absurd h h0)]
  rcases hu with rfl | ⟨u', rfl⟩
  · rcases hv with rfl | ⟨v', rfl⟩
    · exact absurd ⟨rfl, rfl⟩ h0
    · have e : {p : ZMod s × ZMod s // 0 * p.2 = (v' : ZMod s) * p.1} ≃ ZMod s :=
        { toFun := fun p => p.1.2
          invFun := fun y => ⟨(0, y), by simp⟩
          left_inv := by
            rintro ⟨⟨a, b⟩, hp⟩
            have ha : a = 0 := by
              have := congrArg (fun z => ((v'⁻¹ : (ZMod s)ˣ) : ZMod s) * z) hp
              simpa [← mul_assoc] using this.symm
            subst ha; rfl
          right_inv := fun y => rfl }
      rw [Nat.card_congr e, Nat.card_zmod]
  · have e : {p : ZMod s × ZMod s // (u' : ZMod s) * p.2 = v * p.1} ≃ ZMod s :=
      { toFun := fun p => p.1.1
        invFun := fun y => ⟨(y, ((u'⁻¹ : (ZMod s)ˣ) : ZMod s) * (v * y)), by simp [← mul_assoc]⟩
        left_inv := by
          rintro ⟨⟨a, b⟩, hp⟩
          apply Subtype.ext
          simp only [Prod.mk.injEq, true_and]
          rw [← hp, ← mul_assoc, Units.inv_mul, one_mul]
        right_inv := fun y => rfl }
    rw [Nat.card_congr e, Nat.card_zmod]

section Semidirect

variable {Q : Type*} [Group Q] [Finite Q]

/-- The semidirect product `ZMod s ⋊ Q` for a character `χ : Q →* (ZMod s)ˣ`. -/
abbrev SD (s : ℕ) (χ : Q →* (ZMod s)ˣ) :=
  Multiplicative (ZMod s) ⋊[mulUnitAut.comp χ] Q

lemma sd_commute_iff (χ : Q →* (ZMod s)ˣ) (x y : SD s χ) :
    Commute x y ↔ Commute x.2 y.2 ∧
      ((χ x.2 : ZMod s) - 1) * Multiplicative.toAdd y.1 =
        ((χ y.2 : ZMod s) - 1) * Multiplicative.toAdd x.1 := by
  obtain ⟨n, g⟩ := x
  obtain ⟨n', g'⟩ := y
  simp only [Commute, SemiconjBy, SemidirectProduct.ext_iff, SemidirectProduct.mul_left,
    SemidirectProduct.mul_right, MonoidHom.coe_comp, Function.comp_apply, mulUnitAut_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    have := congrArg Multiplicative.toAdd h1
    simp only [toAdd_mul, toAdd_ofAdd] at this
    linear_combination this
  · rintro ⟨h2, h1⟩
    refine ⟨?_, h2⟩
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    linear_combination h1

/-- Commuting pairs of `ZMod s ⋊ Q`. -/
theorem card_commute_sd [NeZero s] (χ : Q →* (ZMod s)ˣ)
    (hχ : ∀ q, χ q = 1 ∨ IsUnit ((χ q : ZMod s) - 1)) :
    Nat.card {p : SD s χ × SD s χ // Commute p.1 p.2} =
      s * Nat.card {p : Q × Q // Commute p.1 p.2} +
        (s ^ 2 - s) * Nat.card {p : Q × Q // Commute p.1 p.2 ∧ χ p.1 = 1 ∧ χ p.2 = 1} := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  have hz : ∀ q, (χ q : ZMod s) - 1 = 0 ∨ IsUnit ((χ q : ZMod s) - 1) := by
    intro q
    rcases hχ q with h | h
    · left; simp [h]
    · right; exact h
  have hz' : ∀ q, (χ q : ZMod s) - 1 = 0 ↔ χ q = 1 := by
    intro q
    rw [sub_eq_zero]
    constructor
    · intro h; exact Units.ext (by simpa using h)
    · intro h; simp [h]
  let e : {p : SD s χ × SD s χ // Commute p.1 p.2} ≃
      Σ q : {q : Q × Q // Commute q.1 q.2},
        {y : ZMod s × ZMod s // ((χ q.1.1 : ZMod s) - 1) * y.2 = ((χ q.1.2 : ZMod s) - 1) * y.1} :=
    { toFun := fun p => ⟨⟨(p.1.1.2, p.1.2.2), ((sd_commute_iff χ _ _).1 p.2).1⟩,
        ⟨(Multiplicative.toAdd p.1.1.1, Multiplicative.toAdd p.1.2.1),
          ((sd_commute_iff χ _ _).1 p.2).2⟩⟩
      invFun := fun q => ⟨(⟨Multiplicative.ofAdd q.2.1.1, q.1.1.1⟩,
          ⟨Multiplicative.ofAdd q.2.1.2, q.1.1.2⟩),
          (sd_commute_iff χ _ _).2 ⟨q.1.2, by simpa using q.2.2⟩⟩
      left_inv := fun p => by rfl
      right_inv := fun q => by rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  rw [Finset.sum_congr rfl (fun q _ => card_sol _ _ (hz q.1.1) (hz q.1.2))]
  have hs : s ≤ s ^ 2 := by
    rcases Nat.eq_zero_or_pos s with h | h
    · simp [h]
    · exact Nat.le_self_pow (by norm_num) s
  have hsplit : ∀ q : {q : Q × Q // Commute q.1 q.2},
      (if (χ q.1.1 : ZMod s) - 1 = 0 ∧ (χ q.1.2 : ZMod s) - 1 = 0 then s ^ 2 else s) =
        s + (s ^ 2 - s) * (if χ q.1.1 = 1 ∧ χ q.1.2 = 1 then 1 else 0) := by
    intro q
    simp only [hz']
    split_ifs <;> omega
  rw [Finset.sum_congr rfl (fun q _ => hsplit q), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card _) s,
    ← Nat.card_eq_fintype_card]
  congr 2
  rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨q.2, hq⟩
  · intro a _ b _ h; exact Subtype.ext h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨⟨p, hp.1⟩, by simpa using hp.2, rfl⟩

/-- Class number of `ZMod s ⋊ Q`, multiplied by the order. -/
theorem classNum_sd_mul [NeZero s] (χ : Q →* (ZMod s)ˣ)
    (hχ : ∀ q, χ q = 1 ∨ IsUnit ((χ q : ZMod s) - 1)) :
    Nat.card (ConjClasses (SD s χ)) * (s * Nat.card Q) =
      s * Nat.card {p : Q × Q // Commute p.1 p.2} +
        (s ^ 2 - s) * Nat.card {p : Q × Q // Commute p.1 p.2 ∧ χ p.1 = 1 ∧ χ p.2 = 1} := by
  rw [← card_commute_sd χ hχ, card_comm_eq_card_conjClasses_mul_card (SD s χ),
    SemidirectProduct.card]
  congr 2
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

lemma sd_odd_card [NeZero s] (χ : Q →* (ZMod s)ˣ) (hs : Odd s) (hQ : Odd (Nat.card Q)) :
    Odd (Nat.card (SD s χ)) := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact hs.mul hQ

/-- `ZMod s ⋊ Q` is nonabelian as soon as some `χ q ≠ 1` and `s > 1`. -/
lemma sd_nonabelian [NeZero s] (hs1 : 1 < s) (χ : Q →* (ZMod s)ˣ) (q : Q)
    (hq : IsUnit ((χ q : ZMod s) - 1)) :
    ∃ a b : SD s χ, a * b ≠ b * a := by
  have : Fact (1 < s) := ⟨hs1⟩
  refine ⟨⟨Multiplicative.ofAdd 1, 1⟩, ⟨1, q⟩, fun h => ?_⟩
  have h' : Commute (⟨Multiplicative.ofAdd 1, 1⟩ : SD s χ) ⟨1, q⟩ := h
  rw [sd_commute_iff] at h'
  have h2 := h'.2
  simp only [map_one, Units.val_one, sub_self, toAdd_one, mul_zero, toAdd_ofAdd,
    mul_one] at h2
  rw [← h2] at hq
  exact not_isUnit_zero hq

end Semidirect

end Kourovka2051
