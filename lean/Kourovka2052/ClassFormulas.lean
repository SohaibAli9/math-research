module

public import Kourovka2052.Spec
public import Mathlib.GroupTheory.CommutingProbability
public import Mathlib.GroupTheory.Frattini
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

namespace Kourovka2052

universe u

open Subgroup

/-!
# Section 2 and Section 3: Class Number Formulas, Arrow Lemma, and Normal Sylow Dichotomy

This file formalizes Sections 2 and 3 (plus Eq. (9) of Section 5.1 and the automorphism
bounds of Section 5.3) of the disproof of Kourovka Notebook Problem 20.52.
-/

/-! ## Section 0: Preliminaries and Section Bounds -/

section Prelims

@[instance_reducible]
def commGroupOfIsMulCommutative {G : Type*} [Group G] (h : IsMulCommutative G) : CommGroup G :=
  { ‹Group G› with mul_comm := h.is_comm.comm }

lemma commPairs_eq_card_mul_classNum (G : Type*) [Group G] [Finite G] :
    commPairs G = Nat.card G * classNum G := by
  unfold commPairs classNum
  rw [mul_comm, ← card_comm_eq_card_conjClasses_mul_card]
  rfl

lemma cf_classNum_pos (G : Type*) [Group G] [Finite G] : 0 < classNum G := by
  unfold classNum
  exact Nat.card_pos

lemma one_lt_card_iff_ne_bot {G : Type*} [Group G] [Finite G] {K : Subgroup G} :
    1 < Nat.card K ↔ K ≠ ⊥ := by
  rw [ne_eq, ← Subgroup.card_eq_one]
  have hpos : 0 < Nat.card K := Nat.card_pos
  omega

lemma cf_classNum_eq_card_of_comm (G : Type*) [Group G] [Finite G] [IsMulCommutative G] :
    classNum G = Nat.card G := by
  have h1 := commPairs_eq_card_mul_classNum G
  have h2 : commPairs G = Nat.card G * Nat.card G := by
    unfold commPairs
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact
      { toFun := Subtype.val
        invFun := fun p => ⟨p, mul_comm' p.1 p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hpos : 0 < Nat.card G := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans h2)

lemma conjClasses_map_mk {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G) :
    ConjClasses.map f (ConjClasses.mk g) = ConjClasses.mk (f g) := rfl

lemma conjClasses_surj {G : Type*} [Group G] (c : ConjClasses G) :
    ∃ g : G, ConjClasses.mk g = c :=
  Quotient.exists_rep c

lemma classNum_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    classNum G = classNum H := by
  unfold classNum
  exact Nat.card_congr
    { toFun := ConjClasses.map e.toMonoidHom
      invFun := ConjClasses.map e.symm.toMonoidHom
      left_inv := fun c => by
        refine Quotient.inductionOn c (fun g => ?_)
        change ConjClasses.map e.symm.toMonoidHom (ConjClasses.map e.toMonoidHom (ConjClasses.mk g)) =
          ConjClasses.mk g
        rw [conjClasses_map_mk, conjClasses_map_mk]
        simp
      right_inv := fun c => by
        refine Quotient.inductionOn c (fun h => ?_)
        change ConjClasses.map e.toMonoidHom (ConjClasses.map e.symm.toMonoidHom (ConjClasses.mk h)) =
          ConjClasses.mk h
        rw [conjClasses_map_mk, conjClasses_map_mk]
        simp }

/-- Section bound for quotients: `k(X) * |X / N| ≤ k(X / N) * |X|`. -/
lemma classNum_quotient_bound {X : Type*} [Group X] [Finite X] (N : Subgroup X) [N.Normal] :
    classNum X * Nat.card (X ⧸ N) ≤ classNum (X ⧸ N) * Nat.card X := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype (X ⧸ N) := Fintype.ofFinite (X ⧸ N)
  have : Fintype N := Fintype.ofFinite N
  have hcomm : commPairs X ≤ commPairs (X ⧸ N) * (Nat.card N) ^ 2 := by
    let π := QuotientGroup.mk' N
    let f : { p : X × X // p.1 * p.2 = p.2 * p.1 } →
        { q : (X ⧸ N) × (X ⧸ N) // q.1 * q.2 = q.2 * q.1 } :=
      fun p => ⟨(π p.1.1, π p.1.2), by rw [← map_mul, ← map_mul, p.2]⟩
    have hfib : ∀ q, Fintype.card { p // f p = q } ≤ Fintype.card (N × N) := by
      intro q
      by_cases hne : Nonempty { p // f p = q }
      · obtain ⟨⟨⟨⟨x₀, y₀⟩, _⟩, hq₀⟩⟩ := hne
        have hinj : Function.Injective (fun p : { p // f p = q } =>
            ((⟨x₀⁻¹ * p.1.1.1, by
                have h1 : (x₀ : X ⧸ N) = (p.1.1.1 : X ⧸ N) :=
                  congrArg (fun z => z.1.1) (hq₀.trans p.2.symm)
                exact QuotientGroup.eq.mp h1⟩ : N),
             (⟨y₀⁻¹ * p.1.1.2, by
                have h2 : (y₀ : X ⧸ N) = (p.1.1.2 : X ⧸ N) :=
                  congrArg (fun z => z.1.2) (hq₀.trans p.2.symm)
                exact QuotientGroup.eq.mp h2⟩ : N))) := by
          intro a b hab
          have h1 : x₀⁻¹ * a.1.1.1 = x₀⁻¹ * b.1.1.1 := congrArg (fun z => z.1.1) hab
          have h2 : y₀⁻¹ * a.1.1.2 = y₀⁻¹ * b.1.1.2 := congrArg (fun z => z.2.1) hab
          ext
          · exact mul_left_cancel h1
          · exact mul_left_cancel h2
        exact Fintype.card_le_of_injective _ hinj
      · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
        exact Nat.zero_le _
    unfold commPairs
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc Fintype.card { p : X × X // p.1 * p.2 = p.2 * p.1 }
        = ∑ q, Fintype.card { p // f p = q } := by
          rw [← Fintype.card_sigma]
          exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
      _ ≤ ∑ _q : { q : (X ⧸ N) × (X ⧸ N) // q.1 * q.2 = q.2 * q.1 }, Fintype.card (N × N) :=
          Finset.sum_le_sum (fun q _ => hfib q)
      _ = Fintype.card { q : (X ⧸ N) × (X ⧸ N) // q.1 * q.2 = q.2 * q.1 } * (Fintype.card N) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, sq]
  rw [commPairs_eq_card_mul_classNum, commPairs_eq_card_mul_classNum] at hcomm
  have hlag : Nat.card X = Nat.card (X ⧸ N) * Nat.card N := by
    rw [mul_comm, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have h1 : Nat.card N * (classNum X * Nat.card (X ⧸ N)) ≤
      Nat.card N * (classNum (X ⧸ N) * Nat.card X) := by
    calc Nat.card N * (classNum X * Nat.card (X ⧸ N))
        = Nat.card X * classNum X := by rw [hlag]; ring
      _ ≤ Nat.card (X ⧸ N) * classNum (X ⧸ N) * (Nat.card N) ^ 2 := hcomm
      _ = Nat.card N * (classNum (X ⧸ N) * (Nat.card (X ⧸ N) * Nat.card N)) := by ring
      _ = Nat.card N * (classNum (X ⧸ N) * Nat.card X) := by rw [← hlag]
  exact Nat.le_of_mul_le_mul_left h1 hNpos

/-- Section bound for subgroups: `k(X) * |Y| ≤ k(Y) * |X|`. -/
lemma classNum_subgroup_bound {X : Type*} [Group X] [Finite X] (Y : Subgroup X) :
    classNum X * Nat.card Y ≤ classNum Y * Nat.card X := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  have hrel : ∀ x : X,
      Fintype.card { z : X // x * z = z * x } ≤
        Y.index * Fintype.card { y : Y // x * y.1 = y.1 * x } := by
    intro x
    let C : Subgroup X := Subgroup.centralizer {x}
    have hC1 : Fintype.card { z : X // x * z = z * x } = Nat.card C := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_congr
      exact
        { toFun := fun z => ⟨z.1, by
            show z.1 ∈ Subgroup.centralizer {x}
            rw [Subgroup.mem_centralizer_iff]
            intro m hm
            rw [Set.mem_singleton_iff.mp hm]
            exact z.2⟩
          invFun := fun z => ⟨z.1,
            Subgroup.mem_centralizer_iff.mp z.2 x (Set.mem_singleton x)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hC2 : Fintype.card { y : Y // x * y.1 = y.1 * x } = Nat.card (C ⊓ Y : Subgroup X) := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_congr
      exact
        { toFun := fun y => ⟨y.1.1, ⟨by
            show y.1.1 ∈ Subgroup.centralizer {x}
            rw [Subgroup.mem_centralizer_iff]
            intro m hm
            rw [Set.mem_singleton_iff.mp hm]
            exact y.2, y.1.2⟩⟩
          invFun := fun y => ⟨⟨y.1, y.2.2⟩,
            Subgroup.mem_centralizer_iff.mp y.2.1 x (Set.mem_singleton x)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hC1, hC2]
    have hidx : (Y.subgroupOf C).index ≤ Y.index := by
      change Y.relIndex C ≤ Y.index
      rw [← Y.relIndex_top_right]
      exact Subgroup.relIndex_le_of_le_right le_top (by
        rw [Y.relIndex_top_right]
        exact Subgroup.index_ne_zero_of_finite)
    have hcard : Nat.card (Y.subgroupOf C) = Nat.card (C ⊓ Y : Subgroup X) := by
      apply Nat.card_congr
      exact
        { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
          invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    calc Nat.card C = Nat.card (Y.subgroupOf C) * (Y.subgroupOf C).index :=
          (Subgroup.card_mul_index (Y.subgroupOf C)).symm
      _ = (Y.subgroupOf C).index * Nat.card (C ⊓ Y : Subgroup X) := by rw [mul_comm, hcard]
      _ ≤ Y.index * Nat.card (C ⊓ Y : Subgroup X) := Nat.mul_le_mul_right _ hidx
  have hsum1 : commPairs X = ∑ x : X, Fintype.card { z : X // x * z = z * x } := by
    unfold commPairs
    rw [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
    apply Fintype.card_congr
    exact
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsum2 : ∑ x : X, Fintype.card { y : Y // x * y.1 = y.1 * x } =
      ∑ y : Y, Fintype.card { x : X // y.1 * x = x * y.1 } := by
    rw [← Fintype.card_sigma, ← Fintype.card_sigma]
    apply Fintype.card_congr
    exact
      { toFun := fun p => ⟨p.2.1, ⟨p.1, p.2.2.symm⟩⟩
        invFun := fun p => ⟨p.2.1, ⟨p.1, p.2.2.symm⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsum3 : commPairs Y = ∑ y : Y, Fintype.card { z : Y // y.1 * z.1 = z.1 * y.1 } := by
    unfold commPairs
    rw [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
    apply Fintype.card_congr
    exact
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, congrArg Subtype.val p.2⟩⟩
        invFun := fun p => ⟨(p.1, p.2.1), Subtype.ext p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcomm : commPairs X ≤ Y.index ^ 2 * commPairs Y := by
    calc commPairs X
        = ∑ x : X, Fintype.card { z : X // x * z = z * x } := hsum1
      _ ≤ ∑ x : X, Y.index * Fintype.card { y : Y // x * y.1 = y.1 * x } :=
          Finset.sum_le_sum (fun x _ => hrel x)
      _ = Y.index * ∑ x : X, Fintype.card { y : Y // x * y.1 = y.1 * x } := by
          rw [Finset.mul_sum]
      _ = Y.index * ∑ y : Y, Fintype.card { x : X // y.1 * x = x * y.1 } := by rw [hsum2]
      _ ≤ Y.index * ∑ y : Y, Y.index * Fintype.card { z : Y // y.1 * z.1 = z.1 * y.1 } :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun y _ => hrel y.1))
      _ = Y.index ^ 2 * commPairs Y := by rw [← Finset.mul_sum, ← hsum3, ← mul_assoc, sq]
  rw [commPairs_eq_card_mul_classNum, commPairs_eq_card_mul_classNum] at hcomm
  have hlag : Nat.card X = Nat.card Y * Y.index := (Subgroup.card_mul_index Y).symm
  have hipos : 0 < Y.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have h1 : Y.index * (classNum X * Nat.card Y) ≤ Y.index * (classNum Y * Nat.card X) := by
    calc Y.index * (classNum X * Nat.card Y)
        = Nat.card X * classNum X := by rw [hlag]; ring
      _ ≤ Y.index ^ 2 * (Nat.card Y * classNum Y) := hcomm
      _ = Y.index * (classNum Y * (Nat.card Y * Y.index)) := by ring
      _ = Y.index * (classNum Y * Nat.card X) := by rw [← hlag]
  exact Nat.le_of_mul_le_mul_left h1 hipos

end Prelims

/-! ## Section 1: Arrow Predicate and Prime-Order Automorphism Congruence -/

section ArrowDef

/-- Arrow predicate `p → q` for order `t` and class-number lower bound `a` (Section 2, Eq. (2)). -/
def HasArrow (t a p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ∣ t ∧ q ∣ t ∧ p ≠ q ∧
    ∃ i ≥ 1, q ^ i ∣ t ∧ p ∣ q ^ i - 1 ∧ a * p ^ 2 * q ^ i ≤ t * (q ^ i + p ^ 2 - 1)

/-- Computable Boolean decision procedure for `HasArrow t a p q`. -/
def hasArrowBool (t a p q : ℕ) : Bool :=
  if t == 0 then
    decide p.Prime && decide q.Prime && (p != q) && (a == 0)
  else
    decide p.Prime && decide q.Prime && (t % p == 0) && (t % q == 0) && (p != q) &&
      (List.range (Nat.log q t)).any fun k =>
        let qi := q ^ (k + 1)
        (t % qi == 0) && ((qi - 1) % p == 0) && decide (a * p ^ 2 * qi ≤ t * (qi + p ^ 2 - 1))

theorem hasArrowBool_iff (t a p q : ℕ) : hasArrowBool t a p q = true ↔ HasArrow t a p q := by
  unfold hasArrowBool HasArrow
  by_cases ht : t = 0
  · subst ht
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      beq_iff_eq, dvd_zero, zero_mul, Nat.le_zero, mul_eq_zero, true_and]
    constructor
    · rintro ⟨⟨⟨hp, hq⟩, hne⟩, rfl⟩
      refine ⟨hp, hq, hne, p - 1, Nat.sub_pos_of_lt hp.one_lt, ?_, Or.inl (Or.inl rfl)⟩
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hne.symm
      have hflt : q ^ (p - 1) ≡ 1 [MOD p] := by
        rw [← Nat.totient_prime hp]
        exact Nat.ModEq.pow_totient hcop
      have h1 : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hq.pos
      exact (Nat.modEq_iff_dvd' h1).mp hflt.symm
    · rintro ⟨hp, hq, hne, i, _, _, ha⟩
      refine ⟨⟨⟨hp, hq⟩, hne⟩, ?_⟩
      rcases ha with (rfl | hp0) | hq0
      · rfl
      · exact absurd hp0 (pow_ne_zero 2 hp.ne_zero)
      · exact absurd hq0 (pow_ne_zero i hq.ne_zero)
  · simp only [beq_iff_eq, ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      List.any_eq_true, List.mem_range, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨⟨⟨⟨⟨hp, hq⟩, hpt⟩, hqt⟩, hne⟩, k, _, ⟨hqi, hpqi⟩, hineq⟩
      exact ⟨hp, hq, hpt, hqt, hne, k + 1, Nat.succ_pos k, hqi, hpqi, hineq⟩
    · rintro ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hpqi, hineq⟩
      refine ⟨⟨⟨⟨⟨hp, hq⟩, hpt⟩, hqt⟩, hne⟩, i - 1, ?_, ?_⟩
      · have hle : q ^ i ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) (Nat.dvd_iff_mod_eq_zero.mpr hqi)
        have hlog : i ≤ Nat.log q t := Nat.le_log_of_pow_le hq.one_lt hle
        omega
      · rw [Nat.sub_add_cancel hi]
        exact ⟨⟨hqi, hpqi⟩, hineq⟩

/-- Subgroup of elements fixed by a group automorphism `φ : MulAut Y`. -/
def fixedByAut {Y : Type*} [Group Y] (φ : MulAut Y) : Subgroup Y where
  carrier := { y : Y | φ y = y }
  mul_mem' := fun {a b} ha hb => by
    change φ (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one φ
  inv_mem' := fun {a} ha => by
    change φ a⁻¹ = a⁻¹
    rw [map_inv, ha]

lemma card_fixedByAut_dvd {Y : Type*} [Group Y] [Finite Y] (φ : MulAut Y) :
    Nat.card (fixedByAut φ) ∣ Nat.card Y :=
  Subgroup.card_subgroup_dvd_card (fixedByAut φ)

/-- Prime-order automorphism fixed-subgroup congruence: if `φ ^ r = 1` for prime `r`,
then `|Fix(φ)| ≡ |Y| (mod r)`. -/
theorem card_fixedByAut_modEq {Y : Type*} [Group Y] [Finite Y] {r : ℕ} (hr : r.Prime)
    (φ : MulAut Y) (hφ : φ ^ r = 1) :
    Nat.card (fixedByAut φ) ≡ Nat.card Y [MOD r] := by
  have : Fact r.Prime := ⟨hr⟩
  let C := Subgroup.zpowers φ
  have hC_pgroup : IsPGroup r C := by
    rw [isPGroup_iff_pow_pow_eq_one]
    rintro ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨1, Subtype.ext ?_⟩
    change (φ ^ k) ^ (r ^ 1) = 1
    rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm k (r : ℤ), zpow_mul, zpow_natCast, hφ, one_zpow]
  let : MulAction C Y :=
    { smul := fun g y => g.1 y
      one_smul := fun y => rfl
      mul_smul := fun g h y => rfl }
  have hmod := hC_pgroup.card_modEq_card_fixedPoints Y
  have hfix : Nat.card (MulAction.fixedPoints C Y) = Nat.card (fixedByAut φ) := by
    apply Nat.card_congr
    exact
      { toFun := fun y => ⟨y.1, y.2 ⟨φ, Subgroup.mem_zpowers φ⟩⟩
        invFun := fun y => ⟨y.1, by
          rintro ⟨g, hg⟩
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          change (φ ^ k) y.1 = y.1
          have hy : φ y.1 = y.1 := y.2
          have hyinv : φ⁻¹ y.1 = y.1 := by
            have := congrArg (fun z => (φ⁻¹ : MulAut Y) z) hy
            simpa using this.symm
          clear hg
          induction k with
          | zero => rfl
          | succ n ih =>
            rw [zpow_add_one, MulAut.mul_apply, hy, ih]
          | pred n ih =>
            rw [zpow_sub_one, MulAut.mul_apply, hyinv, ih]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hfix]
  exact hmod.symm

lemma card_fixedByAut_lt_of_ne_one {Y : Type*} [Group Y] [Finite Y]
    (φ : MulAut Y) (hφ : φ ≠ 1) :
    Nat.card (fixedByAut φ) < Nat.card Y := by
  have hne : fixedByAut φ ≠ ⊤ := by
    intro htop
    apply hφ
    ext y
    have hy : y ∈ fixedByAut φ := htop.symm ▸ Subgroup.mem_top y
    exact hy
  have hlt : 1 < (fixedByAut φ).index := Subgroup.one_lt_index_of_ne_top hne
  have hlag := Subgroup.card_mul_index (fixedByAut φ)
  have hpos : 0 < Nat.card (fixedByAut φ) := Nat.card_pos
  nlinarith

end ArrowDef

/-! ## Section 2 (Part A): Frattini `q`-Group Automorphism Lemma and `GL_j(p)` Bound -/

section FrattiniGL

/-- Every maximal subgroup of a finite `q`-group is normal of index `q`. -/
lemma isCoatom_normal_and_index_eq {Q : Type*} [Group Q] [Finite Q] {q : ℕ}
    (hq : q.Prime) (hQ : IsPGroup q Q) {M : Subgroup Q} (hM : IsCoatom M) :
    M.Normal ∧ M.index = q := by
  have : Fact q.Prime := ⟨hq⟩
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hMnorm : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  refine ⟨hMnorm, ?_⟩
  have hQquot : IsPGroup q (Q ⧸ M) := hQ.to_quotient M
  have hnt : Nontrivial (Q ⧸ M) := by
    rw [nontrivial_iff_exists_ne (1 : Q ⧸ M)]
    obtain ⟨g, hg⟩ : ∃ g : Q, g ∉ M := by
      by_contra h
      push Not at h
      exact hM.1 (eq_top_iff.mpr (fun x _ => h x))
    exact ⟨QuotientGroup.mk g, fun h1 => hg ((QuotientGroup.eq_one_iff g).mp h1)⟩
  have hno_sub : ∀ K : Subgroup (Q ⧸ M), K = ⊥ ∨ K = ⊤ := by
    intro K
    by_cases hK : K = ⊤
    · exact Or.inr hK
    · left
      have hcomap_lt : K.comap (QuotientGroup.mk' M) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hK
        have := congrArg (Subgroup.map (QuotientGroup.mk' M)) htop
        rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M),
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)] at this
        exact this
      have hle : M ≤ K.comap (QuotientGroup.mk' M) := by
        intro x hx
        change QuotientGroup.mk' M x ∈ K
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
        exact K.one_mem
      have heq : M = K.comap (QuotientGroup.mk' M) := by
        by_contra hne
        exact hcomap_lt.ne (hM.2 _ (lt_of_le_of_ne hle hne))
      have := congrArg (Subgroup.map (QuotientGroup.mk' M)) heq.symm
      rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M)] at this
      rw [this, eq_bot_iff]
      rintro y ⟨x, hx, rfl⟩
      rw [QuotientGroup.mk'_apply]
      exact (QuotientGroup.eq_one_iff x).mpr hx
  obtain ⟨x, hx⟩ := exists_ne (1 : Q ⧸ M)
  have hz : Subgroup.zpowers x = ⊤ := (hno_sub _).resolve_left (by
    intro hbot
    apply hx
    have : x ∈ (⊥ : Subgroup (Q ⧸ M)) := hbot ▸ Subgroup.mem_zpowers x
    exact Subgroup.mem_bot.mp this)
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hQquot x
  have hk1 : k = 1 := by
    by_cases hk0 : k = 0
    · exfalso; rw [hk0, pow_zero] at hk; exact hx (orderOf_eq_one_iff.mp hk)
    · by_contra hk_ne
      have hk2 : 2 ≤ k := by omega
      have hpow_ne1 : x ^ q ≠ 1 := by
        intro h1
        have hdvd : orderOf x ∣ q := orderOf_dvd_of_pow_eq_one h1
        rw [hk] at hdvd
        have hle := Nat.le_of_dvd hq.pos hdvd
        have hlt2 : q < q ^ k := by
          calc q = q ^ 1 := (pow_one q).symm
            _ < q ^ k := Nat.pow_lt_pow_right hq.one_lt (by omega)
        omega
      have hz2 : Subgroup.zpowers (x ^ q) = ⊤ := (hno_sub _).resolve_left (by
        intro hbot
        apply hpow_ne1
        exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers (x ^ q)))
      have hcard_eq : Nat.card (Subgroup.zpowers (x ^ q)) = Nat.card (Subgroup.zpowers x) := by
        rw [hz2, hz]
      rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, hk] at hcard_eq
      have hg : Nat.gcd (q ^ k) q = q := Nat.gcd_eq_right (dvd_pow_self q hk0)
      rw [hg] at hcard_eq
      have hdiv : q ^ k / q < q ^ k := Nat.div_lt_self (pow_pos hq.pos k) hq.one_lt
      omega
  rw [Subgroup.index_eq_card, ← Subgroup.card_top, ← hz, Nat.card_zpowers, hk, hk1, pow_one]

/-- The Frattini quotient `Q ⧸ frattini Q` of a finite `q`-group is commutative and has
exponent dividing `q`. -/
lemma frattini_quotient_comm_and_pow_eq_one {Q : Type*} [Group Q] [Finite Q] {q : ℕ}
    (hq : q.Prime) (hQ : IsPGroup q Q) :
    IsMulCommutative (Q ⧸ frattini Q) ∧ ∀ x : Q ⧸ frattini Q, x ^ q = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hcomm_mem : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ frattini Q := by
    intro a b
    rw [frattini, Order.radical]
    simp only [Subgroup.mem_iInf]
    intro M hM
    obtain ⟨hMnorm, hMidx⟩ := isCoatom_normal_and_index_eq hq hQ hM
    have : M.Normal := hMnorm
    have hcard : Nat.card (Q ⧸ M) = q := by rwa [← Subgroup.index_eq_card]
    have : IsCyclic (Q ⧸ M) := isCyclic_of_prime_card hcard
    have hmul : ∀ u v : Q ⧸ M, u * v = v * u := fun u v => mul_comm' u v
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hmul (QuotientGroup.mk a) (QuotientGroup.mk b)]
    group
  have hpow_mem : ∀ a : Q, a ^ q ∈ frattini Q := by
    intro a
    rw [frattini, Order.radical]
    simp only [Subgroup.mem_iInf]
    intro M hM
    obtain ⟨hMnorm, hMidx⟩ := isCoatom_normal_and_index_eq hq hQ hM
    have : M.Normal := hMnorm
    have : Fintype (Q ⧸ M) := Fintype.ofFinite (Q ⧸ M)
    have hcard : Fintype.card (Q ⧸ M) = q := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
      exact hMidx
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard]
    exact pow_card_eq_one
  constructor
  · refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    have h1 : (QuotientGroup.mk a : Q ⧸ frattini Q) * QuotientGroup.mk b *
        (QuotientGroup.mk a)⁻¹ * (QuotientGroup.mk b)⁻¹ = 1 := by
      simp only [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
      exact hcomm_mem a b
    calc (QuotientGroup.mk a : Q ⧸ frattini Q) * QuotientGroup.mk b
        = ((QuotientGroup.mk a : Q ⧸ frattini Q) * QuotientGroup.mk b *
            (QuotientGroup.mk a)⁻¹ * (QuotientGroup.mk b)⁻¹) *
            (QuotientGroup.mk b * QuotientGroup.mk a) := by group
      _ = QuotientGroup.mk b * QuotientGroup.mk a := by rw [h1, one_mul]
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hpow_mem a

/-- Canonical homomorphism `MulAut Q →* MulAut (Q ⧸ frattini Q)` induced by the
characteristicity of `frattini Q`. -/
def autToFrattiniQuot (Q : Type*) [Group Q] : MulAut Q →* MulAut (Q ⧸ frattini Q) where
  toFun φ :=
    QuotientGroup.congr (frattini Q) (frattini Q) φ
      (Subgroup.characteristic_iff_map_eq.mp (inferInstance : (frattini Q).Characteristic) φ)
  map_one' := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    simp [QuotientGroup.congr]
  map_mul' φ ψ := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    simp [QuotientGroup.congr]

lemma autToFrattiniQuot_apply_mk {Q : Type*} [Group Q] (φ : MulAut Q) (a : Q) :
    autToFrattiniQuot Q φ (QuotientGroup.mk a) = QuotientGroup.mk (φ a) := by
  simp [autToFrattiniQuot, QuotientGroup.congr]

/-- The kernel of `MulAut Q →* MulAut (Q ⧸ frattini Q)` for a finite `q`-group `Q`
is itself a `q`-group. -/
theorem isPGroup_ker_autToFrattiniQuot {Q : Type*} [Group Q] [Finite Q] {q : ℕ}
    (hq : q.Prime) (hQ : IsPGroup q Q) :
    IsPGroup q (autToFrattiniQuot Q).ker := by
  have : Fact q.Prime := ⟨hq⟩
  let π := QuotientGroup.mk' (frattini Q)
  let S := { f : (Q ⧸ frattini Q) → Q // ∀ x, π (f x) = x }
  have hS_card : Nat.card S = (Nat.card (frattini Q)) ^ Nat.card (Q ⧸ frattini Q) := by
    have : Fintype (Q ⧸ frattini Q) := Fintype.ofFinite _
    have : Fintype (frattini Q) := Fintype.ofFinite _
    choose sec hsec using QuotientGroup.mk'_surjective (frattini Q)
    have heq : S ≃ ((Q ⧸ frattini Q) → frattini Q) :=
      { toFun := fun f x => ⟨(sec x)⁻¹ * f.1 x, by
          have h1 : (sec x : Q ⧸ frattini Q) = (f.1 x : Q ⧸ frattini Q) :=
            (hsec x).trans (f.2 x).symm
          exact QuotientGroup.eq.mp h1⟩
        invFun := fun g => ⟨fun x => sec x * (g x).1, fun x => by
          rw [map_mul, hsec x, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff _).mpr (g x).2, mul_one]⟩
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext x; simp }
    rw [Nat.card_congr heq, Nat.card_fun]
  let K := (autToFrattiniQuot Q).ker
  let : MulAction K S :=
    { smul := fun φ f => ⟨fun x => φ.1 (f.1 x), fun x => by
        have hker : autToFrattiniQuot Q φ.1 = 1 := φ.2
        have h1 : autToFrattiniQuot Q φ.1 (QuotientGroup.mk (f.1 x)) = QuotientGroup.mk (f.1 x) := by
          rw [hker]; rfl
        rw [autToFrattiniQuot_apply_mk] at h1
        change QuotientGroup.mk (φ.1 (f.1 x)) = x
        rw [h1]
        exact f.2 x⟩
      one_smul := fun f => by ext x; rfl
      mul_smul := fun φ ψ f => by ext x; rfl }
  have hfree : ∀ (f : S) (φ : K), φ • f = f → φ = 1 := by
    intro f φ hfix
    have hsup : Subgroup.closure (Set.range f.1) ⊔ frattini Q = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have hmem : (f.1 (π a))⁻¹ * a ∈ frattini Q :=
        QuotientGroup.eq.mp (f.2 (π a))
      have ha : a = f.1 (π a) * ((f.1 (π a))⁻¹ * a) := by group
      rw [ha]
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨π a, rfl⟩))
        (Subgroup.mem_sup_right hmem)
    have hgen : Subgroup.closure (Set.range f.1) = ⊤ := frattini_nongenerating hsup
    ext a
    have ha : a ∈ Subgroup.closure (Set.range f.1) := hgen.symm ▸ Subgroup.mem_top a
    refine Subgroup.closure_induction ?_ (map_one φ.1) (fun x y _ _ hx hy => by
      simp [map_mul, hx, hy]) (fun x _ hx => by simp [map_inv, hx]) ha
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val hfix) x
  have hK_dvd_S : Nat.card K ∣ Nat.card S := by
    classical
    have : Fintype S := Fintype.ofFinite S
    have : Fintype K := Fintype.ofFinite K
    have horb : ∀ f : S, Fintype.card (MulAction.orbit K f) = Fintype.card K := by
      intro f
      have hst := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K f
      have hstab : Fintype.card (MulAction.stabilizer K f) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨1, one_mem _⟩, fun ⟨φ, hφ⟩ => Subtype.ext (hfree f φ hφ)⟩
      rw [hstab, mul_one] at hst
      exact hst
    let qmap : S → MulAction.orbitRel.Quotient K S := Quotient.mk''
    have hfib : ∀ ω : MulAction.orbitRel.Quotient K S,
        Fintype.card { f : S // qmap f = ω } = Fintype.card K := by
      intro ω
      rw [← horb (Quotient.out ω)]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨f, hf⟩ => ⟨f, by
            have hrel : (MulAction.orbitRel K S) f (Quotient.out ω) :=
              Quotient.exact' (hf.trans (Quotient.out_eq' ω).symm)
            exact (MulAction.orbitRel_apply.mp hrel)⟩
          invFun := fun ⟨f, hf⟩ => ⟨f, by
            have hrel : (MulAction.orbitRel K S) f (Quotient.out ω) :=
              MulAction.orbitRel_apply.mpr hf
            exact (Quotient.sound' hrel).trans (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsum : Fintype.card S =
        ∑ ω : MulAction.orbitRel.Quotient K S, Fintype.card { f : S // qmap f = ω } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv qmap).symm
    rw [hsum]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left _ _
  have hPhi_pgroup : IsPGroup q (frattini Q) := hQ.to_subgroup (frattini Q)
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hPhi_pgroup
  rw [hS_card, hm, ← pow_mul] at hK_dvd_S
  exact IsPGroup.of_card_dvd_pow hK_dvd_S

/-- Elementary abelian `p`-group `ZMod p`-module structure on `Additive A`. -/
@[instance_reducible]
def zmodModuleOfExpPrime {A : Type*} [CommGroup A] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ a : A, a ^ p = 1) : Module (ZMod p) (Additive A) where
  smul c x := c.val • x
  one_smul x := by
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    change (1 : ZMod p).val • x = x
    rw [ZMod.val_one, one_nsmul]
  mul_smul c d x := by
    have : NeZero p := ⟨hp.ne_zero⟩
    change (c * d).val • x = c.val • (d.val • x)
    rw [← mul_nsmul', ZMod.val_mul]
    have hmod : (c.val * d.val) % p + p * ((c.val * d.val) / p) = c.val * d.val :=
      Nat.mod_add_div _ _
    have hpx : ∀ y : Additive A, p • y = 0 := fun y => hexp y.toMul
    calc ((c.val * d.val) % p) • x
        = ((c.val * d.val) % p) • x + ((c.val * d.val) / p) • (p • x) := by
          rw [hpx, smul_zero, add_zero]
      _ = ((c.val * d.val) % p + p * ((c.val * d.val) / p)) • x := by
          rw [← mul_nsmul', ← add_nsmul, mul_comm ((c.val * d.val) / p) p]
      _ = (c.val * d.val) • x := by rw [hmod]
  smul_zero c := nsmul_zero c.val
  smul_add c x y := nsmul_add x y c.val
  add_smul c d x := by
    have : NeZero p := ⟨hp.ne_zero⟩
    change (c + d).val • x = c.val • x + d.val • x
    rw [← add_nsmul, ZMod.val_add]
    have hmod : (c.val + d.val) % p + p * ((c.val + d.val) / p) = c.val + d.val :=
      Nat.mod_add_div _ _
    have hpx : ∀ y : Additive A, p • y = 0 := fun y => hexp y.toMul
    calc ((c.val + d.val) % p) • x
        = ((c.val + d.val) % p) • x + ((c.val + d.val) / p) • (p • x) := by
          rw [hpx, smul_zero, add_zero]
      _ = ((c.val + d.val) % p + p * ((c.val + d.val) / p)) • x := by
          rw [← mul_nsmul', ← add_nsmul, mul_comm ((c.val + d.val) / p) p]
      _ = (c.val + d.val) • x := by rw [hmod]
  zero_smul x := by
    change (0 : ZMod p).val • x = 0
    simp

/-- `GL_j(p)` order bound for a coprime `r`-group acting faithfully on a finite `p`-group `Q`
of order `p ^ m` (Section 5.3 observation). -/
theorem card_dvd_prod_prime_pow_sub_one_of_faithful_isPGroup
    {Q R : Type*} [Group Q] [Finite Q] [Group R] [Finite R]
    {p r m : ℕ} (hp : p.Prime) (hr : r.Prime) (hneq : r ≠ p)
    (hQcard : Nat.card Q = p ^ m) (hR : IsPGroup r R)
    (ρ : R →* MulAut Q) (hρ : Function.Injective ρ) :
    ∃ j ≤ m, Nat.card (Q ⧸ frattini Q) = p ^ j ∧
      Nat.card R ∣ ∏ i ∈ Finset.Icc 1 j, (p ^ i - 1) ∧
      Nat.card R ∣ ∏ i ∈ Finset.Icc 1 m, (p ^ i - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have hQ : IsPGroup p Q := IsPGroup.of_card hQcard
  obtain ⟨hcomm, hpow⟩ := frattini_quotient_comm_and_pow_eq_one hp hQ
  let : CommGroup (Q ⧸ frattini Q) := commGroupOfIsMulCommutative hcomm
  let : Module (ZMod p) (Additive (Q ⧸ frattini Q)) := zmodModuleOfExpPrime hp hpow
  let ψ : R →* MulAut (Q ⧸ frattini Q) := (autToFrattiniQuot Q).comp ρ
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hker : ρ x ∈ (autToFrattiniQuot Q).ker := hx
    have hp_ord : ∃ k, orderOf (⟨ρ x, hker⟩ : (autToFrattiniQuot Q).ker) = p ^ k :=
      IsPGroup.iff_orderOf.mp (isPGroup_ker_autToFrattiniQuot hp hQ) ⟨ρ x, hker⟩
    have hr_ord : ∃ l, orderOf x = r ^ l := IsPGroup.iff_orderOf.mp hR x
    obtain ⟨k, hk⟩ := hp_ord
    obtain ⟨l, hl⟩ := hr_ord
    rw [Subgroup.orderOf_mk] at hk
    have hord_eq : orderOf (ρ x) = orderOf x := orderOf_injective ρ hρ x
    rw [hord_eq, hl] at hk
    have hl0 : l = 0 := by
      by_contra hne
      have hdvd : r ∣ p ^ k := hk ▸ dvd_pow_self r hne
      exact hneq ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdvd))
    rw [hl0, pow_zero] at hl
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hl)
  let V := Additive (Q ⧸ frattini Q)
  have : Finite V := inferInstanceAs (Finite (Q ⧸ frattini Q))
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let j := Module.finrank (ZMod p) V
  let b : Module.Basis (Fin j) (ZMod p) V := Module.finBasis (ZMod p) V
  have hVcard : Nat.card (Q ⧸ frattini Q) = p ^ j := by
    have h1 : Nat.card V = Nat.card (Fin j → ZMod p) := Nat.card_congr b.equivFun.toEquiv
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h1
    exact h1
  have hjm : j ≤ m := by
    have hdvd : Nat.card (Q ⧸ frattini Q) ∣ Nat.card Q := Subgroup.card_quotient_dvd_card (frattini Q)
    rw [hVcard, hQcard] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  let toLinEquiv : MulAut (Q ⧸ frattini Q) →* (V ≃ₗ[ZMod p] V) :=
    { toFun := fun φ =>
        { toFun := fun v => Additive.ofMul (φ v.toMul)
          invFun := fun v => Additive.ofMul (φ.symm v.toMul)
          left_inv := fun v => by simp
          right_inv := fun v => by simp
          map_add' := fun u v => by
            change Additive.ofMul (φ (u.toMul * v.toMul)) =
              Additive.ofMul (φ u.toMul * φ v.toMul)
            rw [map_mul]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            have hsmul : ∀ (a : ZMod p) (w : V), a • w = a.val • w := fun _ _ => rfl
            rw [hsmul, hsmul]
            change Additive.ofMul (φ (Additive.toMul (c.val • v))) =
              c.val • Additive.ofMul (φ (Additive.toMul v))
            rw [toMul_nsmul, map_pow]
            rfl }
      map_one' := by ext v; rfl
      map_mul' := fun φ ψ => by ext v; rfl }
  let toGL : MulAut (Q ⧸ frattini Q) →* Matrix.GeneralLinearGroup (Fin j) (ZMod p) :=
    (Matrix.GeneralLinearGroup.toLin' b).symm.toMonoidHom.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.toMonoidHom.comp toLinEquiv)
  have htoGL_inj : Function.Injective toGL := by
    refine ((Matrix.GeneralLinearGroup.toLin' b).symm.injective.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.injective.comp ?_))
    intro φ₁ φ₂ h
    ext x
    have := LinearEquiv.congr_fun h (Additive.ofMul x)
    exact this
  let emb : R →* Matrix.GeneralLinearGroup (Fin j) (ZMod p) := toGL.comp ψ
  have hemb_inj : Function.Injective emb := htoGL_inj.comp hψ_inj
  have hdvd_GL : Nat.card R ∣ Nat.card (Matrix.GeneralLinearGroup (Fin j) (ZMod p)) := by
    have hcard_range : Nat.card emb.range = Nat.card R :=
      Nat.card_congr (MulEquiv.ofBijective emb.rangeRestrict
        ⟨fun a b h => hemb_inj (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩).symm.toEquiv
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card emb.range
  have hGLcard : Nat.card (Matrix.GeneralLinearGroup (Fin j) (ZMod p)) =
      (∏ k : Fin j, p ^ (k : ℕ)) * (∏ i ∈ Finset.Icc 1 j, (p ^ i - 1)) := by
    rw [Matrix.card_GL_field (𝔽 := ZMod p) j]
    simp only [ZMod.card p]
    have hfac : ∀ k : Fin j, p ^ j - p ^ (k : ℕ) = p ^ (k : ℕ) * (p ^ (j - k) - 1) := by
      intro k
      rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt k.2)]
    simp_rw [hfac, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_bij (fun (k : Fin j) _ => j - (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; ext; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      exact ⟨⟨j - i, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro k _; rfl
  rw [hGLcard] at hdvd_GL
  have hcop : Nat.Coprime (Nat.card R) (∏ k : Fin j, p ^ (k : ℕ)) := by
    obtain ⟨t, ht⟩ := IsPGroup.iff_card.mp hR
    rw [ht]
    exact Nat.Coprime.prod_right fun k _ =>
      ((Nat.coprime_primes hr hp).mpr hneq).pow t k
  have hdvd_j : Nat.card R ∣ ∏ i ∈ Finset.Icc 1 j, (p ^ i - 1) :=
    hcop.dvd_of_dvd_mul_left hdvd_GL
  have hdvd_m : Nat.card R ∣ ∏ i ∈ Finset.Icc 1 m, (p ^ i - 1) :=
    dvd_trans hdvd_j (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hjm))
  exact ⟨j, hjm, hVcard, hdvd_j, hdvd_m⟩

end FrattiniGL

/-! ## Section 3.1: Cyclic Quotients, Jordan Totient `J_2`, and Coprime Fixed-Class Bijection -/

section CyclicQuotients

/-- Second Jordan totient `J_2(e)`: the number of ordered pairs `(a, b) ∈ {0, ..., e-1}^2`
with `gcd(a, b, e) = 1`. Equals `e^2 * ∏_{ℓ | e} (1 - ℓ^{-2})`. -/
def jordanTotient2 (e : ℕ) : ℕ :=
  ((Finset.range e ×ˢ Finset.range e).filter (fun p => Nat.gcd (Nat.gcd p.1 p.2) e = 1)).card

lemma jordanTotient2_one : jordanTotient2 1 = 1 := by decide
lemma jordanTotient2_three : jordanTotient2 3 = 8 := by decide
lemma jordanTotient2_nine : jordanTotient2 9 = 72 := by decide

lemma jordanTotient2_prime {p : ℕ} (hp : p.Prime) : jordanTotient2 p = p ^ 2 - 1 := by
  unfold jordanTotient2
  have hsub : ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => Nat.gcd (Nat.gcd x.1 x.2) p = 1)) =
      (Finset.range p ×ˢ Finset.range p).erase (0, 0) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_erase,
      ne_eq, Prod.mk.injEq, not_and]
    constructor
    · rintro ⟨⟨ha, hb⟩, hgcd⟩
      refine ⟨?_, ha, hb⟩
      rintro rfl rfl
      simp [hp.ne_one] at hgcd
    · rintro ⟨hne, ha, hb⟩
      refine ⟨⟨ha, hb⟩, ?_⟩
      rcases hp.eq_one_or_self_of_dvd (Nat.gcd (Nat.gcd a b) p) (Nat.gcd_dvd_right _ _) with h1 | hp_dvd
      · exact h1
      · exfalso
        have hd1 : p ∣ Nat.gcd a b := hp_dvd ▸ Nat.gcd_dvd_left _ _
        have ha0 : a = 0 := Nat.eq_zero_of_dvd_of_lt (dvd_trans hd1 (Nat.gcd_dvd_left a b)) ha
        have hb0 : b = 0 := Nat.eq_zero_of_dvd_of_lt (dvd_trans hd1 (Nat.gcd_dvd_right a b)) hb
        exact hne ha0 hb0
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.pos,
    Finset.mem_range.mpr hp.pos⟩), Finset.card_product, Finset.card_range, sq]

/-- Conjugation by `x : X` as an automorphism of a normal subgroup `Y ◁ X`. -/
def cf_conjAutNormal {X : Type*} [Group X] (Y : Subgroup X) [hY : Y.Normal] (x : X) : MulAut Y where
  toFun y := ⟨x * y.1 * x⁻¹, hY.conj_mem y.1 y.2 x⟩
  invFun y := ⟨x⁻¹ * y.1 * x, by simpa using hY.conj_mem y.1 y.2 x⁻¹⟩
  left_inv y := by ext; change x⁻¹ * (x * y.1 * x⁻¹) * x = y.1; group
  right_inv y := by ext; change x * (x⁻¹ * y.1 * x) * x⁻¹ = y.1; group
  map_mul' a b := by ext; change x * (a.1 * b.1) * x⁻¹ = (x * a.1 * x⁻¹) * (x * b.1 * x⁻¹); group

lemma conjAutNormal_one {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] :
    cf_conjAutNormal Y 1 = 1 := by
  ext y; change 1 * y.1 * 1⁻¹ = y.1; group

lemma conjAutNormal_mul {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (x₁ x₂ : X) :
    cf_conjAutNormal Y (x₁ * x₂) = cf_conjAutNormal Y x₁ * cf_conjAutNormal Y x₂ := by
  ext y; change (x₁ * x₂) * y.1 * (x₁ * x₂)⁻¹ = x₁ * (x₂ * y.1 * x₂⁻¹) * x₁⁻¹; group

/-- Action of `X ⧸ Y` on `ConjClasses Y` induced by conjugation in `X`. -/
def conjClassAct {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] :
    (X ⧸ Y) → ConjClasses Y → ConjClasses Y :=
  Quotient.lift (fun x c => ConjClasses.map (cf_conjAutNormal Y x).toMonoidHom c) (by
    intro x₁ x₂ hrel
    funext c
    refine Quotient.inductionOn c (fun y => ?_)
    change ConjClasses.map (cf_conjAutNormal Y x₁).toMonoidHom (ConjClasses.mk y) =
      ConjClasses.map (cf_conjAutNormal Y x₂).toMonoidHom (ConjClasses.mk y)
    rw [conjClasses_map_mk, conjClasses_map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    have hmem : x₁⁻¹ * x₂ ∈ Y := QuotientGroup.leftRel_apply.mp hrel
    let y₀ : Y := ⟨x₁⁻¹ * x₂, hmem⟩
    let u : Y := cf_conjAutNormal Y x₁ y₀
    refine ⟨u, ?_⟩
    ext
    change (x₁ * (x₁⁻¹ * x₂) * x₁⁻¹) * (x₁ * y.1 * x₁⁻¹) * (x₁ * (x₁⁻¹ * x₂) * x₁⁻¹)⁻¹ =
      x₂ * y.1 * x₂⁻¹
    group)

lemma conjClassAct_mk {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (x : X) (y : Y) :
    conjClassAct Y (QuotientGroup.mk x) (ConjClasses.mk y) =
      ConjClasses.mk (cf_conjAutNormal Y x y) := rfl

lemma conjClassAct_one {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (c : ConjClasses Y) :
    conjClassAct Y 1 c = c := by
  obtain ⟨y, rfl⟩ := conjClasses_surj c
  change conjClassAct Y (QuotientGroup.mk 1) (ConjClasses.mk y) = ConjClasses.mk y
  rw [conjClassAct_mk, conjAutNormal_one]
  rfl

lemma conjClassAct_mul {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal]
    (q₁ q₂ : X ⧸ Y) (c : ConjClasses Y) :
    conjClassAct Y (q₁ * q₂) c = conjClassAct Y q₁ (conjClassAct Y q₂ c) := by
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  obtain ⟨y, rfl⟩ := conjClasses_surj c
  change conjClassAct Y (QuotientGroup.mk (x₁ * x₂)) (ConjClasses.mk y) =
    conjClassAct Y (QuotientGroup.mk x₁) (conjClassAct Y (QuotientGroup.mk x₂) (ConjClasses.mk y))
  rw [conjClassAct_mk, conjClassAct_mk, conjClassAct_mk, conjAutNormal_mul]
  rfl

/-- Number of conjugacy classes of `Y ◁ X` fixed by all elements of `X ⧸ Y` whose order
divides `e` (when `X ⧸ Y` is cyclic of order `d` and `e ∣ d`, these are the classes fixed
by the unique subgroup of order `e`). -/
noncomputable def fixedClassCount {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (e : ℕ) : ℕ :=
  Nat.card { c : ConjClasses Y // ∀ q : X ⧸ Y, q ^ e = 1 → conjClassAct Y q c = c }

lemma fixedClassCount_one {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] :
    fixedClassCount Y 1 = classNum Y := by
  unfold fixedClassCount classNum
  apply Nat.card_congr
  exact
    { toFun := Subtype.val
      invFun := fun c => ⟨c, fun q hq => by rw [pow_one] at hq; rw [hq, conjClassAct_one]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma fixedClassCount_pos {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [Y.Normal] (e : ℕ) :
    1 ≤ fixedClassCount Y e := by
  unfold fixedClassCount
  have : Nonempty { c : ConjClasses Y // ∀ q : X ⧸ Y, q ^ e = 1 → conjClassAct Y q c = c } :=
    ⟨⟨ConjClasses.mk 1, fun q _ => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [conjClassAct_mk, map_one]⟩⟩
  exact Nat.card_pos

lemma fixedClassCount_le_of_dvd {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [Y.Normal]
    {e₁ e₂ : ℕ} (hdvd : e₁ ∣ e₂) :
    fixedClassCount Y e₂ ≤ fixedClassCount Y e₁ := by
  unfold fixedClassCount
  obtain ⟨k, rfl⟩ := hdvd
  exact Nat.card_le_card_of_injective
    (fun c => ⟨c.1, fun q hq => c.2 q (by rw [pow_mul, hq, one_pow])⟩)
    (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))

lemma fixedClassCount_le_classNum {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [Y.Normal]
    (e : ℕ) : fixedClassCount Y e ≤ classNum Y := by
  rw [← fixedClassCount_one Y]
  exact fixedClassCount_le_of_dvd Y (one_dvd e)

/-- If `|X|` is odd, then `fixedClassCount Y e` is odd for every `e`. -/
lemma odd_fixedClassCount_of_odd {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [Y.Normal]
    (hodd : Odd (Nat.card X)) (e : ℕ) : Odd (fixedClassCount Y e) := by
  have hYodd : Odd (Nat.card Y) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card Y)
  let F := { c : ConjClasses Y // ∀ q : X ⧸ Y, q ^ e = 1 → conjClassAct Y q c = c }
  -- Inversion on `ConjClasses Y`
  let invClass : ConjClasses Y → ConjClasses Y :=
    Quotient.lift (fun y : Y => ConjClasses.mk y⁻¹) (by
      intro a b hab
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      obtain ⟨g, rfl⟩ := isConj_iff.mp hab
      exact ⟨g, by group⟩)
  have hinv_mk : ∀ y : Y, invClass (ConjClasses.mk y) = ConjClasses.mk y⁻¹ := fun _ => rfl
  have hinv_inv : ∀ c : ConjClasses Y, invClass (invClass c) = c := fun c => by
    obtain ⟨y, rfl⟩ := conjClasses_surj c
    rw [hinv_mk, hinv_mk, inv_inv]
  have hinv_comm : ∀ (q : X ⧸ Y) (c : ConjClasses Y),
      conjClassAct Y q (invClass c) = invClass (conjClassAct Y q c) := by
    intro q c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := conjClasses_surj c
    rw [hinv_mk, conjClassAct_mk, conjClassAct_mk, hinv_mk, map_inv]
  -- Unique fixed point of `invClass` on `ConjClasses Y` is `⟦1⟧` since `|Y|` is odd.
  have hinv_fix : ∀ c : ConjClasses Y, invClass c = c → c = ConjClasses.mk 1 := by
    intro c hc
    obtain ⟨y, rfl⟩ := conjClasses_surj c
    rw [hinv_mk] at hc
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc)
    have hg1 : g * y * g⁻¹ = y⁻¹ := by
      have h := congrArg Inv.inv hg
      calc g * y * g⁻¹ = (g * y⁻¹ * g⁻¹)⁻¹ := by group
        _ = y⁻¹ := h
    have hg2 : g ^ 2 * y * (g ^ 2)⁻¹ = y := by
      rw [sq]
      calc g * g * y * (g * g)⁻¹ = g * (g * y * g⁻¹) * g⁻¹ := by group
        _ = g * y⁻¹ * g⁻¹ := by rw [hg1]
        _ = y := hg
    have hord_odd : Odd (orderOf g) := hYodd.of_dvd_nat (_root_.orderOf_dvd_natCard g)
    obtain ⟨k, hk⟩ := hord_odd
    have hg_pow : g = (g ^ 2) ^ (k + 1) := by
      have h1 : g ^ (2 * k + 1) = 1 := hk ▸ pow_orderOf_eq_one g
      calc g = g * 1 := (mul_one g).symm
        _ = g * g ^ (2 * k + 1) := by rw [h1]
        _ = g ^ (2 * k + 2) := by rw [← pow_succ']
        _ = g ^ (2 * (k + 1)) := by ring_nf
        _ = (g ^ 2) ^ (k + 1) := by rw [pow_mul]
    have hcomm_g2 : Commute (g ^ 2) y := by
      change g ^ 2 * y = y * g ^ 2
      calc g ^ 2 * y = g ^ 2 * y * (g ^ 2)⁻¹ * g ^ 2 := by group
        _ = y * g ^ 2 := by rw [hg2]
    have hcomm_g : Commute g y := by
      rw [hg_pow]
      exact hcomm_g2.pow_left (k + 1)
    have hy_inv : y⁻¹ = y := by
      calc y⁻¹ = g * y * g⁻¹ := hg1.symm
        _ = y * g * g⁻¹ := by rw [hcomm_g.eq]
        _ = y := by group
    have hy2 : y ^ 2 = 1 := by
      calc y ^ 2 = y⁻¹ * y := by rw [sq, hy_inv]
        _ = 1 := inv_mul_cancel y
    have hy_ord_dvd : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one hy2
    have hy_ord_odd : Odd (orderOf y) := hYodd.of_dvd_nat (_root_.orderOf_dvd_natCard y)
    have hy_ord_1 : orderOf y = 1 := by
      have hle := Nat.le_of_dvd (by norm_num) hy_ord_dvd
      obtain ⟨m, hm⟩ := hy_ord_odd
      omega
    rw [orderOf_eq_one_iff.mp hy_ord_1]
  -- Now let `Multiplicative (ZMod 2)` act on `F` via `invClass`.
  let ι : F → F := fun c => ⟨invClass c.1, fun q hq => by rw [hinv_comm, c.2 q hq]⟩
  have hι_inv : Function.Involutive ι := fun c => Subtype.ext (hinv_inv c.1)
  have hι_fix : ∀ c : F, ι c = c ↔ c.1 = ConjClasses.mk 1 := by
    intro c
    constructor
    · intro h; exact hinv_fix c.1 (congrArg Subtype.val h)
    · intro h
      apply Subtype.ext
      change invClass c.1 = c.1
      rw [h, hinv_mk, inv_one]
  let c₀ : F := ⟨ConjClasses.mk 1, fun q _ => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [conjClassAct_mk, map_one]⟩
  let G2 := Multiplicative (ZMod 2)
  have hG2_pgroup : IsPGroup 2 G2 := IsPGroup.of_card (by
    change Nat.card (ZMod 2) = 2 ^ 1
    rw [Nat.card_zmod, pow_one])
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hzmod2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · left; rfl
    · right; rfl
  let : MulAction G2 F :=
    { smul := fun g c => if (g.toAdd : ZMod 2) = 0 then c else ι c
      one_smul := fun c => by change (if (0 : ZMod 2) = 0 then c else ι c) = c; simp
      mul_smul := fun a b c => by
        change (if a.toAdd + b.toAdd = (0 : ZMod 2) then c else ι c) =
          (if a.toAdd = (0 : ZMod 2) then (if b.toAdd = 0 then c else ι c)
           else ι (if b.toAdd = 0 then c else ι c))
        rcases hzmod2 a.toAdd with ha | ha <;> rcases hzmod2 b.toAdd with hb | hb
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
        · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          simp [ha, hb, h11, hι_inv c] }
  have hmod := hG2_pgroup.card_modEq_card_fixedPoints F
  have hfix_card : Nat.card (MulAction.fixedPoints G2 F) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨c₀, fun g => ?_⟩⟩⟩
    · have ha : a.1 = c₀ := Subtype.ext ((hι_fix a.1).mp (by
        have h1 : (if ((1 : ZMod 2) : ZMod 2) = 0 then a.1 else ι a.1) = a.1 :=
          a.2 (Multiplicative.ofAdd (1 : ZMod 2))
        simpa using h1))
      have hb : b.1 = c₀ := Subtype.ext ((hι_fix b.1).mp (by
        have h1 : (if ((1 : ZMod 2) : ZMod 2) = 0 then b.1 else ι b.1) = b.1 :=
          b.2 (Multiplicative.ofAdd (1 : ZMod 2))
        simpa using h1))
      exact Subtype.ext (ha.trans hb.symm)
    · change (if (g.toAdd : ZMod 2) = 0 then c₀ else ι c₀) = c₀
      split_ifs with h
      · rfl
      · exact (hι_fix c₀).mpr rfl
  rw [hfix_card] at hmod
  exact Nat.odd_iff.mpr hmod

/-- Number of ordered commuting pairs `(x₁, x₂)` in `X` projecting to `(u, v)` in `X ⧸ Y`. -/
noncomputable def fiberCommCount {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal]
    (u v : X ⧸ Y) : ℕ :=
  Nat.card { p : X × X // QuotientGroup.mk p.1 = u ∧ QuotientGroup.mk p.2 = v ∧
    p.1 * p.2 = p.2 * p.1 }

lemma fiberCommCount_swap {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (u v : X ⧸ Y) :
    fiberCommCount Y u v = fiberCommCount Y v u := by
  unfold fiberCommCount
  apply Nat.card_congr
  exact
    { toFun := fun ⟨⟨a, b⟩, ha, hb, h⟩ => ⟨(b, a), hb, ha, h.symm⟩
      invFun := fun ⟨⟨a, b⟩, ha, hb, h⟩ => ⟨(b, a), hb, ha, h.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma fiberCommCount_shear {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal]
    (u v : X ⧸ Y) :
    fiberCommCount Y u v = fiberCommCount Y u (u⁻¹ * v) := by
  unfold fiberCommCount
  apply Nat.card_congr
  exact
    { toFun := fun ⟨⟨a, b⟩, ha, hb, h⟩ =>
        ⟨(a, a⁻¹ * b), ha, by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ha, hb], by
          calc a * (a⁻¹ * b) = b := by group
            _ = a⁻¹ * (a * b) := by group
            _ = a⁻¹ * (b * a) := by rw [h]
            _ = a⁻¹ * b * a := by group⟩
      invFun := fun ⟨⟨a, b⟩, ha, hb, h⟩ =>
        ⟨(a, a * b), ha, by rw [QuotientGroup.mk_mul, ha, hb]; group, by
          calc a * (a * b) = a * (b * a) := by rw [h]
            _ = a * b * a := by group⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp }

lemma fiberCommCount_pow_eq_gcd {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal]
    (g : X ⧸ Y) : ∀ a b : ℕ, fiberCommCount Y (g ^ a) (g ^ b) =
      fiberCommCount Y (g ^ Nat.gcd a b) 1 := by
  intro a b
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    by_cases hb : b = 0
    · subst hb; simp
    · by_cases ha : a = 0
      · subst ha; rw [Nat.gcd_zero_left, fiberCommCount_swap]; simp
      · by_cases hle : a ≤ b
        · have hsub : a + (b - a) < s := by omega
          have h1 : fiberCommCount Y (g ^ a) (g ^ b) =
              fiberCommCount Y (g ^ a) (g ^ (b - a)) := by
            rw [fiberCommCount_shear]
            congr 1
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast]
            congr 1
            omega
          rw [h1, ih (a + (b - a)) hsub a (b - a) rfl]
          congr 2
          rw [Nat.gcd_sub_self_right hle]
        · have hlt : b ≤ a := by omega
          have hsub : b + (a - b) < s := by omega
          rw [fiberCommCount_swap]
          have h1 : fiberCommCount Y (g ^ b) (g ^ a) =
              fiberCommCount Y (g ^ b) (g ^ (a - b)) := by
            rw [fiberCommCount_shear]
            congr 1
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast]
            congr 1
            omega
          rw [h1, ih (b + (a - b)) hsub b (a - b) rfl]
          congr 2
          rw [Nat.gcd_sub_self_right hlt, Nat.gcd_comm]

/-- Key fiber computation: the number of commuting pairs in `X` projecting to `(w, 1)` in `X ⧸ Y`
is `|Y|` times the number of `w`-fixed conjugacy classes of `Y`. -/
lemma fiberCommCount_one_right {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [hY : Y.Normal]
    (w : X ⧸ Y) :
    fiberCommCount Y w 1 = Nat.card Y * Nat.card { c : ConjClasses Y // conjClassAct Y w c = c } := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  have : Fintype (ConjClasses Y) := Fintype.ofFinite (ConjClasses Y)
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective w
  -- Every lift of `mk x₀` is uniquely `z * x₀` (`z ∈ Y`), and every lift of `1` is `y ∈ Y`.
  have heq : { p : X × X // QuotientGroup.mk p.1 = (QuotientGroup.mk x₀ : X ⧸ Y) ∧
      QuotientGroup.mk p.2 = (1 : X ⧸ Y) ∧ p.1 * p.2 = p.2 * p.1 } ≃
      Σ y : Y, { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } :=
    { toFun := fun ⟨⟨a, b⟩, ha, hb, hcomm⟩ =>
        let hy : b ∈ Y := (QuotientGroup.eq_one_iff b).mp hb
        let hz : a * x₀⁻¹ ∈ Y := by
          have h1 : x₀⁻¹ * a ∈ Y := QuotientGroup.eq.mp ha.symm
          have h2 : x₀ * (x₀⁻¹ * a) * x₀⁻¹ ∈ Y := hY.conj_mem _ h1 x₀
          simpa [mul_assoc] using h2
        ⟨⟨b, hy⟩, ⟨⟨a * x₀⁻¹, hz⟩, by
          ext
          change x₀ * b * x₀⁻¹ = (a * x₀⁻¹)⁻¹ * b * (a * x₀⁻¹)
          calc x₀ * b * x₀⁻¹ = x₀ * (a⁻¹ * a * b) * x₀⁻¹ := by group
            _ = x₀ * a⁻¹ * (a * b) * x₀⁻¹ := by group
            _ = x₀ * a⁻¹ * (b * a) * x₀⁻¹ := by rw [hcomm]
            _ = (a * x₀⁻¹)⁻¹ * b * (a * x₀⁻¹) := by group⟩⟩
      invFun := fun ⟨y, ⟨z, hconj⟩⟩ =>
        ⟨(z.1 * x₀, y.1), by
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z.1).mpr z.2, one_mul],
          (QuotientGroup.eq_one_iff y.1).mpr y.2, by
          have hval : x₀ * y.1 * x₀⁻¹ = z.1⁻¹ * y.1 * z.1 := congrArg Subtype.val hconj
          calc z.1 * x₀ * y.1 = z.1 * (x₀ * y.1 * x₀⁻¹) * x₀ := by group
            _ = z.1 * (z.1⁻¹ * y.1 * z.1) * x₀ := by rw [hval]
            _ = y.1 * (z.1 * x₀) := by group⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨y, ⟨z, _⟩⟩ => by ext <;> simp }
  unfold fiberCommCount
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  -- Group the sum over `y : Y` by conjugacy class `c : ConjClasses Y`.
  have hgroup : ∑ y : Y, Fintype.card { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } =
      ∑ c : ConjClasses Y, ∑ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = c),
        Fintype.card { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hgroup]
  have hclass_sum : ∀ c : ConjClasses Y,
      ∑ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = c),
        Fintype.card { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } =
      if conjClassAct Y (QuotientGroup.mk x₀) c = c then Nat.card Y else 0 := by
    intro c
    split_ifs with hfix
    · have hterm : ∀ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = c),
          Fintype.card { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } =
          Fintype.card { z : Y // z * y = y * z } := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hconj_y : IsConj y (cf_conjAutNormal Y x₀ y) := by
          have h1 : ConjClasses.mk (cf_conjAutNormal Y x₀ y) = ConjClasses.mk y := by
            rw [← conjClassAct_mk, hy, hfix]
          exact (ConjClasses.mk_eq_mk_iff_isConj.mp h1).symm
        obtain ⟨z₀, hz₀⟩ := isConj_iff.mp hconj_y
        apply Fintype.card_congr
        exact
          { toFun := fun ⟨z, hz⟩ => ⟨z * z₀, by
              have h1 : z⁻¹ * y * z = z₀ * y * z₀⁻¹ := hz.symm.trans hz₀.symm
              calc z * z₀ * y = z * (z₀ * y * z₀⁻¹) * z₀ := by group
                _ = z * (z⁻¹ * y * z) * z₀ := by rw [← h1]
                _ = y * (z * z₀) := by group⟩
            invFun := fun ⟨w, hw⟩ => ⟨w * z₀⁻¹, by
              rw [← hz₀]
              calc z₀ * y * z₀⁻¹ = z₀ * (w⁻¹ * (w * y)) * z₀⁻¹ := by group
                _ = z₀ * (w⁻¹ * (y * w)) * z₀⁻¹ := by rw [hw]
                _ = (w * z₀⁻¹)⁻¹ * y * (w * z₀⁻¹) := by group⟩
            left_inv := fun ⟨z, _⟩ => by ext; dsimp only; group
            right_inv := fun ⟨w, _⟩ => by ext; dsimp only; group }
      rw [Finset.sum_congr rfl hterm]
      obtain ⟨y₀, rfl⟩ := conjClasses_surj c
      have horb : ∀ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = ConjClasses.mk y₀),
          Fintype.card { z : Y // z * y = y * z } *
            (Finset.univ.filter (fun y : Y => ConjClasses.mk y = ConjClasses.mk y₀)).card =
          Fintype.card Y := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        let conjAct : MulAction Y Y :=
          { smul := fun g a => g * a * g⁻¹
            one_smul := fun a => by change 1 * a * 1⁻¹ = a; group
            mul_smul := fun g h a => by change (g * h) * a * (g * h)⁻¹ = g * (h * a * h⁻¹) * g⁻¹; group }
        have hst := @MulAction.card_orbit_mul_card_stabilizer_eq_card_group Y Y _ conjAct y _ _ _
        have hcard_orb : Fintype.card (@MulAction.orbit Y Y conjAct.toSMul y) =
            (Finset.univ.filter (fun a : Y => ConjClasses.mk a = ConjClasses.mk y₀)).card := by
          rw [← Fintype.card_coe]
          apply Fintype.card_congr
          exact
            { toFun := fun ⟨a, ha⟩ => ⟨a, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                obtain ⟨g, rfl⟩ := ha
                have hconj : IsConj y (g * y * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
                exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj).symm.trans hy⟩
              invFun := fun ⟨a, ha⟩ => ⟨a, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                have hconj : IsConj y a := ConjClasses.mk_eq_mk_iff_isConj.mp (hy.trans ha.symm)
                obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
                exact ⟨g, rfl⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hcard_stab : Fintype.card (@MulAction.stabilizer Y Y _ conjAct y) =
            Fintype.card { z : Y // z * y = y * z } := by
          apply Fintype.card_congr
          exact
            { toFun := fun ⟨z, hz⟩ => ⟨z, by
                have h1 : z * y * z⁻¹ = y := hz
                calc z * y = z * y * z⁻¹ * z := by group
                  _ = y * z := by rw [h1]⟩
              invFun := fun ⟨z, hz⟩ => ⟨z, by
                change z * y * z⁻¹ = y
                rw [hz]; group⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcard_orb, hcard_stab, mul_comm] at hst
        exact hst
      have hconst : ∀ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = ConjClasses.mk y₀),
          Fintype.card { z : Y // z * y = y * z } =
            Fintype.card { z : Y // z * y₀ = y₀ * z } := by
        intro y hy
        have h1 := horb y hy
        have h2 := horb y₀ (by simp)
        have hpos : 0 < (Finset.univ.filter (fun a : Y => ConjClasses.mk a = ConjClasses.mk y₀)).card :=
          Finset.card_pos.mpr ⟨y₀, by simp⟩
        exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
        horb y₀ (by simp), Nat.card_eq_fintype_card]
    · apply Finset.sum_eq_zero
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨z, hz⟩ => hfix ?_⟩
      rw [← hy, conjClassAct_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      exact ⟨z, by rw [hz]; group⟩
  simp_rw [hclass_sum]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact
    { toFun := fun ⟨c, hc⟩ => ⟨c, (Finset.mem_filter.mp hc).2⟩
      invFun := fun ⟨c, hc⟩ => ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- **Section 3.1, Eq. (3)**: For `Y ◁ X` with `X ⧸ Y` cyclic of order `d`,
`d * k(X) = ∑_{e ∣ d} J_2(e) * f_e`. -/
theorem cyclic_quotient_classNum {X : Type*} [Group X] [Finite X]
    (Y : Subgroup X) [Y.Normal] [hcyc : IsCyclic (X ⧸ Y)] :
    Nat.card (X ⧸ Y) * classNum X =
      ∑ e ∈ (Nat.card (X ⧸ Y)).divisors, jordanTotient2 e * fixedClassCount Y e := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype (X ⧸ Y) := Fintype.ofFinite (X ⧸ Y)
  have : Fintype Y := Fintype.ofFinite Y
  set d := Nat.card (X ⧸ Y) with hd_def
  have hd_pos : 0 < d := Nat.card_pos
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hord_g : orderOf g = d := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top]
  -- Bijection between `Finset.range d` and `X ⧸ Y` via `a ↦ g ^ a`.
  have hpow_bij : Function.Bijective (fun a : Fin d => g ^ (a : ℕ)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]⟩
    have hmod := pow_inj_mod (x := g) (n := a.1) (m := b.1)
    rw [hord_g, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hmod
    exact Fin.ext (hmod.mp hab)
  -- For any `a b : ℕ`, `fiberCommCount Y (g ^ a) (g ^ b) = |Y| * fixedClassCount Y (d / gcd (gcd a b) d)`.
  have hfib_eq : ∀ a b : ℕ,
      fiberCommCount Y (g ^ a) (g ^ b) =
        Nat.card Y * fixedClassCount Y (d / Nat.gcd (Nat.gcd a b) d) := by
    intro a b
    rw [fiberCommCount_pow_eq_gcd, fiberCommCount_one_right]
    congr 1
    set m := Nat.gcd a b
    set k := Nat.gcd m d
    set e := d / k
    have hk_dvd_d : k ∣ d := Nat.gcd_dvd_right m d
    have hke : k * e = d := Nat.mul_div_cancel' hk_dvd_d
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_right m hd_pos
    unfold fixedClassCount
    apply Nat.card_congr
    refine
      { toFun := fun ⟨c, hc⟩ => ⟨c, fun q hqe => ?_⟩
        invFun := fun ⟨c, hc⟩ => ⟨c, hc (g ^ m) ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · obtain ⟨r, rfl⟩ := hpow_bij.2 q
      dsimp only at hqe ⊢
      have hord_dvd : orderOf g ∣ (r : ℕ) * e := by
        rw [← pow_mul] at hqe
        exact orderOf_dvd_of_pow_eq_one hqe
      rw [hord_g] at hord_dvd
      have hk_dvd_r : k ∣ (r : ℕ) := by
        have hke_dvd : k * e ∣ (r : ℕ) * e := hke.symm ▸ hord_dvd
        have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd hd_pos hk_dvd_d) hk_pos
        exact (Nat.mul_dvd_mul_iff_right he_pos).mp hke_dvd
      have hbez : (k : ℤ) = (m : ℤ) * Nat.gcdA m d + (d : ℤ) * Nat.gcdB m d :=
        Nat.gcd_eq_gcd_ab m d
      have hgk : g ^ k = (g ^ m) ^ (Nat.gcdA m d) := by
        rw [← zpow_natCast g k, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
          ← hord_g, pow_orderOf_eq_one, one_zpow, mul_one]
      obtain ⟨t, ht⟩ := hk_dvd_r
      have hq_eq : g ^ (r : ℕ) = (g ^ m) ^ (Nat.gcdA m d * (t : ℤ)) := by
        rw [ht, pow_mul, hgk, ← zpow_natCast ((g ^ m) ^ Nat.gcdA m d) t, ← zpow_mul]
      rw [hq_eq]
      -- Induction on integer exponent `s` to show `conjClassAct Y ((g^m)^s) c = c`.
      have hfix_zpow : ∀ s : ℤ, conjClassAct Y ((g ^ m) ^ s) c = c := by
        intro s
        have hinv : conjClassAct Y (g ^ m)⁻¹ c = c := by
          have := congrArg (conjClassAct Y (g ^ m)⁻¹) hc
          rw [← conjClassAct_mul, inv_mul_cancel, conjClassAct_one] at this
          exact this.symm
        induction s with
        | zero => rw [zpow_zero, conjClassAct_one]
        | succ n ih => rw [zpow_add_one, conjClassAct_mul, hc, ih]
        | pred n ih => rw [zpow_sub_one, conjClassAct_mul, hinv, ih]
      exact hfix_zpow _
    · -- Show `(g ^ m) ^ e = 1`.
      rw [← pow_mul]
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [hord_g, ← hke]
      exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left m d) e
  -- Now sum `fiberCommCount` over all `(u, v) ∈ (X ⧸ Y) × (X ⧸ Y)` and cancel `|Y| > 0`.
  have htotal : commPairs X = ∑ p : Fin d × Fin d, fiberCommCount Y (g ^ (p.1 : ℕ)) (g ^ (p.2 : ℕ)) := by
    let φ : { p : X × X // p.1 * p.2 = p.2 * p.1 } → (X ⧸ Y) × (X ⧸ Y) :=
      fun p => (QuotientGroup.mk p.1.1, QuotientGroup.mk p.1.2)
    have h1 : commPairs X = ∑ q : (X ⧸ Y) × (X ⧸ Y), fiberCommCount Y q.1 q.2 := by
      unfold commPairs fiberCommCount
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card { p : X × X // p.1 * p.2 = p.2 * p.1 }
          = ∑ q : (X ⧸ Y) × (X ⧸ Y), Fintype.card { p // φ p = q } := by
            rw [← Fintype.card_sigma]
            exact Fintype.card_congr (Equiv.sigmaFiberEquiv φ).symm
        _ = ∑ q : (X ⧸ Y) × (X ⧸ Y), Nat.card { p : X × X // QuotientGroup.mk p.1 = q.1 ∧
            QuotientGroup.mk p.2 = q.2 ∧ p.1 * p.2 = p.2 * p.1 } := by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Nat.card_eq_fintype_card]
            apply Fintype.card_congr
            exact
              { toFun := fun ⟨⟨p, hp⟩, hφ⟩ =>
                  ⟨p, congrArg Prod.fst hφ, congrArg Prod.snd hφ, hp⟩
                invFun := fun ⟨p, h1, h2, hp⟩ => ⟨⟨p, hp⟩, Prod.ext h1 h2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
    rw [h1]
    let eFin : Fin d ≃ (X ⧸ Y) := Equiv.ofBijective _ hpow_bij
    exact (Fintype.sum_equiv (Equiv.prodCongr eFin eFin) _ _ (fun _ => rfl)).symm
  simp_rw [hfib_eq] at htotal
  rw [← Finset.mul_sum] at htotal
  -- Group `Fin d × Fin d` by `e = d / gcd (gcd a b) d ∈ d.divisors`.
  have hgroup_sum : ∑ p : Fin d × Fin d, fixedClassCount Y (d / Nat.gcd (Nat.gcd p.1.1 p.2.1) d) =
      ∑ e ∈ d.divisors, jordanTotient2 e * fixedClassCount Y e := by
    have hmap : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)),
        d / Nat.gcd (Nat.gcd p.1.1 p.2.1) d ∈ d.divisors := by
      intro p _
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), hd_pos.ne'⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have he_dvd : e ∣ d := (Nat.mem_divisors.mp he).1
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hd_pos
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : Fin d × Fin d =>
        d / Nat.gcd (Nat.gcd p.1.1 p.2.1) d = e),
        fixedClassCount Y (d / Nat.gcd (Nat.gcd p.1.1 p.2.1) d) = fixedClassCount Y e := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    -- Count pairs `(a, b) ∈ Fin d × Fin d` with `d / gcd (gcd a b) d = e`, i.e., `gcd (gcd a b) d = d / e`.
    set k := d / e
    have hke : k * e = d := Nat.div_mul_cancel he_dvd
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hd_pos he_dvd) he_pos
    unfold jordanTotient2
    refine Finset.card_bij (fun p _ => (p.1.1 / k, p.2.1 / k)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hgcd_eq : Nat.gcd (Nat.gcd p.1.1 p.2.1) d = k := by
        have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right (Nat.gcd p.1.1 p.2.1) d)
        rw [hp] at h1
        have h2 : e * Nat.gcd (Nat.gcd p.1.1 p.2.1) d = e * k := by rw [h1, mul_comm, hke]
        exact Nat.eq_of_mul_eq_mul_left he_pos h2
      have hk1 : k ∣ p.1.1 := dvd_trans (hgcd_eq ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hk2 : k ∣ p.2.1 := dvd_trans (hgcd_eq ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rw [hke]; exact p.1.2)
      · exact Nat.div_lt_of_lt_mul (by rw [hke]; exact p.2.2)
      · have hmul : k * Nat.gcd (Nat.gcd (p.1.1 / k) (p.2.1 / k)) e = k * 1 := by
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hk1,
            Nat.mul_div_cancel' hk2, hke, hgcd_eq, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hk_pos hmul
    · intro p₁ hp₁ p₂ hp₂ heq_div
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hgcd1 : Nat.gcd (Nat.gcd p₁.1.1 p₁.2.1) d = k := by
        have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right (Nat.gcd p₁.1.1 p₁.2.1) d)
        rw [hp₁] at h1
        exact Nat.eq_of_mul_eq_mul_left he_pos (by rw [h1, mul_comm, hke])
      have hgcd2 : Nat.gcd (Nat.gcd p₂.1.1 p₂.2.1) d = k := by
        have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right (Nat.gcd p₂.1.1 p₂.2.1) d)
        rw [hp₂] at h1
        exact Nat.eq_of_mul_eq_mul_left he_pos (by rw [h1, mul_comm, hke])
      have hk11 : k ∣ p₁.1.1 := dvd_trans (hgcd1 ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hk12 : k ∣ p₁.2.1 := dvd_trans (hgcd1 ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hk21 : k ∣ p₂.1.1 := dvd_trans (hgcd2 ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hk22 : k ∣ p₂.2.1 := dvd_trans (hgcd2 ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h1 : p₁.1.1 / k = p₂.1.1 / k := congrArg Prod.fst heq_div
      have h2 : p₁.2.1 / k = p₂.2.1 / k := congrArg Prod.snd heq_div
      ext
      · rw [← Nat.mul_div_cancel' hk11, ← Nat.mul_div_cancel' hk21, h1]
      · rw [← Nat.mul_div_cancel' hk12, ← Nat.mul_div_cancel' hk22, h2]
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      refine ⟨(⟨k * q.1, by rw [← hke]; exact Nat.mul_lt_mul_of_pos_left hq.1.1 hk_pos⟩,
               ⟨k * q.2, by rw [← hke]; exact Nat.mul_lt_mul_of_pos_left hq.1.2 hk_pos⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hgcd_q : Nat.gcd (Nat.gcd (k * q.1) (k * q.2)) d = k := by
          rw [← hke, Nat.gcd_mul_left, Nat.gcd_mul_left, hq.2, mul_one]
        rw [hgcd_q, ← hke, Nat.mul_div_cancel_left _ hk_pos]
      · simp [Nat.mul_div_cancel_left _ hk_pos]
  rw [hgroup_sum, commPairs_eq_card_mul_classNum] at htotal
  have hlag : Nat.card X = Nat.card Y * d := by
    rw [hd_def, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
  rw [hlag, mul_assoc] at htotal
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Y)) htotal

/-- Subgroup of `Y` fixed by all automorphisms in the image of `φ : C →* MulAut Y`. -/
def fixedSubgroup {C Y : Type*} [Group C] [Group Y] (φ : C →* MulAut Y) : Subgroup Y where
  carrier := { y : Y | ∀ c : C, φ c y = y }
  mul_mem' := fun {a b} ha hb c => by rw [map_mul, ha c, hb c]
  one_mem' := fun c => map_one (φ c)
  inv_mem' := fun {a} ha c => by rw [map_inv, ha c]

/-- **Section 3.1: Coprime fixed-class bijection** (prime-order cyclic case, equivariant).
For a finite group `R` of prime order `r` acting on `Y` with `r ∤ |Y|`, the natural map
`ConjClasses (fixedSubgroup φ) → { cl : ConjClasses Y // ∀ c : R, ... }` is bijective. -/
lemma coprime_fixed_classes_bijective_of_prime {R Y : Type*} [Group R] [Finite R]
    [Group Y] [Finite Y] {r : ℕ} (hr : r.Prime) (hRcard : Nat.card R = r)
    (hcop : Nat.Coprime (Nat.card R) (Nat.card Y)) (φ : R →* MulAut Y) :
    Function.Bijective (fun cl : ConjClasses (fixedSubgroup φ) =>
      (⟨ConjClasses.map (fixedSubgroup φ).subtype cl, fun c => by
        refine Quotient.inductionOn cl (fun y => ?_)
        change ConjClasses.map (φ c).toMonoidHom (ConjClasses.mk y.1) = ConjClasses.mk y.1
        rw [conjClasses_map_mk]
        congr 1
        exact y.2 c⟩ :
        { cl : ConjClasses Y // ∀ c : R, ConjClasses.map (φ c).toMonoidHom cl = cl })) := by
  have : Fact r.Prime := ⟨hr⟩
  have hR_pgroup : IsPGroup r R := IsPGroup.of_card (by rw [hRcard, pow_one])
  have hndvd_Y : ¬ r ∣ Nat.card Y := by
    rw [hRcard] at hcop
    exact fun hdvd => hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  constructor
  · -- Injectivity: conjugate elements of `U = fixedSubgroup φ` in `Y` are conjugate in `U`.
    intro cl₁ cl₂ hEq
    refine Quotient.inductionOn₂ cl₁ cl₂ (fun y₁ y₂ h => ?_) hEq
    have hconj : IsConj y₁.1 y₂.1 :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val h)
    let T := { g : Y // g * y₁.1 * g⁻¹ = y₂.1 }
    obtain ⟨g₀, hg₀⟩ := isConj_iff.mp hconj
    have hT_dvd : Nat.card T ∣ Nat.card Y := by
      let C₁ := Subgroup.centralizer ({y₁.1} : Set Y)
      have hTeq : Nat.card T = Nat.card C₁ := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨g, hg⟩ => ⟨g₀⁻¹ * g, by
              show g₀⁻¹ * g ∈ Subgroup.centralizer {y₁.1}
              rw [Subgroup.mem_centralizer_iff]
              intro m hm
              rw [Set.mem_singleton_iff.mp hm]
              calc y₁.1 * (g₀⁻¹ * g) = g₀⁻¹ * (g₀ * y₁.1 * g₀⁻¹) * g := by group
                _ = g₀⁻¹ * y₂.1 * g := by rw [hg₀]
                _ = g₀⁻¹ * (g * y₁.1 * g⁻¹) * g := by rw [← hg]
                _ = g₀⁻¹ * g * y₁.1 := by group⟩
            invFun := fun ⟨z, hz⟩ => ⟨g₀ * z, by
              have hcomm : y₁.1 * z = z * y₁.1 :=
                Subgroup.mem_centralizer_iff.mp hz y₁.1 (Set.mem_singleton _)
              calc g₀ * z * y₁.1 * (g₀ * z)⁻¹ = g₀ * (z * y₁.1) * z⁻¹ * g₀⁻¹ := by group
                _ = g₀ * (y₁.1 * z) * z⁻¹ * g₀⁻¹ := by rw [← hcomm]
                _ = g₀ * y₁.1 * g₀⁻¹ := by group
                _ = y₂.1 := hg₀⟩
            left_inv := fun ⟨g, _⟩ => by ext; dsimp only; group
            right_inv := fun ⟨z, _⟩ => by ext; dsimp only; group }
      rw [hTeq]
      exact Subgroup.card_subgroup_dvd_card C₁
    let : MulAction R T :=
      { smul := fun c ⟨g, hg⟩ => ⟨φ c g, by
          calc φ c g * y₁.1 * (φ c g)⁻¹ = φ c g * φ c y₁.1 * (φ c g)⁻¹ := by rw [y₁.2 c]
            _ = φ c (g * y₁.1 * g⁻¹) := by simp [map_mul, map_inv]
            _ = φ c y₂.1 := by rw [hg]
            _ = y₂.1 := y₂.2 c⟩
        one_smul := fun ⟨g, _⟩ => Subtype.ext (by change φ 1 g = g; rw [map_one]; rfl)
        mul_smul := fun a b ⟨g, _⟩ => Subtype.ext (by change φ (a * b) g = φ a (φ b g); rw [map_mul]; rfl) }
    have hmod := hR_pgroup.card_modEq_card_fixedPoints T
    have hT_ndvd : ¬ r ∣ Nat.card T := fun h => hndvd_Y (dvd_trans h hT_dvd)
    have hfix_ne : Nat.card (MulAction.fixedPoints R T) ≠ 0 := by
      intro h0
      rw [h0] at hmod
      exact hT_ndvd (Nat.dvd_of_mod_eq_zero hmod)
    have hfix_pos : 0 < Nat.card (MulAction.fixedPoints R T) := Nat.pos_of_ne_zero hfix_ne
    obtain ⟨⟨⟨g, hg⟩, hfix⟩⟩ := Nat.card_pos_iff.mp hfix_pos
    change ConjClasses.mk y₁ = ConjClasses.mk y₂
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨⟨g, fun c => congrArg Subtype.val (hfix c)⟩, ?_⟩
    ext
    exact hg
  · -- Surjectivity: every `R`-fixed conjugacy class of `Y` has an `R`-fixed element.
    rintro ⟨cl, hcl⟩
    obtain ⟨y, rfl⟩ := conjClasses_surj cl
    let Orb := { y' : Y // ConjClasses.mk y' = ConjClasses.mk y }
    have hOrb_dvd : Nat.card Orb ∣ Nat.card Y := by
      classical
      let conjAct : MulAction Y Y :=
        { smul := fun g a => g * a * g⁻¹
          one_smul := fun a => by change 1 * a * 1⁻¹ = a; group
          mul_smul := fun g h a => by change (g * h) * a * (g * h)⁻¹ = g * (h * a * h⁻¹) * g⁻¹; group }
      have : Fintype Y := Fintype.ofFinite Y
      have : Fintype Orb := Fintype.ofFinite Orb
      have : Fintype (@MulAction.orbit Y Y conjAct.toSMul y) := Fintype.ofFinite _
      have : Fintype (@MulAction.stabilizer Y Y _ conjAct y) := Fintype.ofFinite _
      have hst := @MulAction.card_orbit_mul_card_stabilizer_eq_card_group Y Y _ conjAct y _ _ _
      have hcard_eq : Nat.card Orb = Fintype.card (@MulAction.orbit Y Y conjAct.toSMul y) := by
        rw [Nat.card_eq_fintype_card]
        apply Fintype.card_congr
        exact
          { toFun := fun ⟨y', hy'⟩ => ⟨y', by
              obtain ⟨g, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hy').symm
              exact ⟨g, rfl⟩⟩
            invFun := fun ⟨y', hy'⟩ => ⟨y', by
              obtain ⟨g, rfl⟩ := hy'
              exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩)).symm⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcard_eq, Nat.card_eq_fintype_card]
      exact ⟨Fintype.card (@MulAction.stabilizer Y Y _ conjAct y), hst.symm⟩
    let : MulAction R Orb :=
      { smul := fun c ⟨y', hy'⟩ => ⟨φ c y', by
          have h1 : ConjClasses.map (φ c).toMonoidHom (ConjClasses.mk y') = ConjClasses.mk y := by
            rw [hy', hcl c]
          exact h1⟩
        one_smul := fun ⟨y', _⟩ => Subtype.ext (by change φ 1 y' = y'; rw [map_one]; rfl)
        mul_smul := fun a b ⟨y', _⟩ => Subtype.ext (by change φ (a * b) y' = φ a (φ b y'); rw [map_mul]; rfl) }
    have hmod := hR_pgroup.card_modEq_card_fixedPoints Orb
    have hOrb_ndvd : ¬ r ∣ Nat.card Orb := fun h => hndvd_Y (dvd_trans h hOrb_dvd)
    have hfix_ne : Nat.card (MulAction.fixedPoints R Orb) ≠ 0 := by
      intro h0
      rw [h0] at hmod
      exact hOrb_ndvd (Nat.dvd_of_mod_eq_zero hmod)
    obtain ⟨⟨⟨y', hy'⟩, hfix⟩⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hfix_ne)
    refine ⟨ConjClasses.mk ⟨y', fun c => congrArg Subtype.val (hfix c)⟩, ?_⟩
    ext
    exact hy'

/-- **Section 3.1: Coprime fixed-class bijection** (general cyclic case).
If a finite cyclic group `C` acts by automorphisms on a finite group `Y` with
`gcd(|C|, |Y|) = 1`, then the number of `C`-fixed conjugacy classes of `Y` equals
`classNum (fixedSubgroup φ)`. -/
theorem coprime_fixed_classes_eq_classNum_fixedSubgroup
    {C Y : Type*} [Group C] [Finite C] [IsCyclic C] [Group Y] [Finite Y]
    (hcop : Nat.Coprime (Nat.card C) (Nat.card Y)) (φ : C →* MulAut Y) :
    Nat.card { cl : ConjClasses Y // ∀ c : C, ConjClasses.map (φ c).toMonoidHom cl = cl } =
      classNum (fixedSubgroup φ) := by
  induction hn : Nat.card C using Nat.strong_induction_on generalizing C Y with
  | ind n ih =>
    by_cases hn1 : n ≤ 1
    · have h1 : Nat.card C = 1 := by
        have hpos : 0 < Nat.card C := Nat.card_pos
        omega
      have : Subsingleton C := (Nat.card_eq_one_iff_unique.mp h1).1
      have htop : fixedSubgroup φ = ⊤ := by
        rw [eq_top_iff]
        intro y _ c
        rw [Subsingleton.elim c 1, map_one]; rfl
      rw [htop, classNum_congr Subgroup.topEquiv]
      unfold classNum
      apply Nat.card_congr
      exact
        { toFun := Subtype.val
          invFun := fun cl => ⟨cl, fun c => by
            rw [Subsingleton.elim c 1, map_one]
            refine Quotient.inductionOn cl (fun y => rfl)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · -- `n > 1`: pick a prime `r ∣ n` and a subgroup `R ≤ C` of order `r`.
      have hlt1 : 1 < n := by omega
      obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have : Fact r.Prime := ⟨hr⟩
      have : Fintype C := Fintype.ofFinite C
      have hR_exists : ∃ g : C, orderOf g = r :=
        exists_prime_orderOf_dvd_card r (by rw [← Nat.card_eq_fintype_card, hn]; exact hr_dvd)
      obtain ⟨g, hg⟩ := hR_exists
      let R : Subgroup C := Subgroup.zpowers g
      have hRcard : Nat.card R = r := by rw [Nat.card_zpowers, hg]
      have hC_comm : ∀ a b : C, a * b = b * a := fun a b => mul_comm' a b
      have hRnorm : R.Normal := ⟨fun a ha b => by rw [hC_comm b a, mul_inv_cancel_right]; exact ha⟩
      let φR : R →* MulAut Y := φ.comp R.subtype
      let U : Subgroup Y := fixedSubgroup φR
      have hcopR : Nat.Coprime (Nat.card R) (Nat.card Y) :=
        hcop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card R)
      -- `C ⧸ R` acts on `U` by automorphisms.
      have hpresU : ∀ (c : C) (u : U), φ c u.1 ∈ U := by
        intro c u x
        change φ x.1 (φ c u.1) = φ c u.1
        have hxu : φ x.1 u.1 = u.1 := u.2 x
        calc φ x.1 (φ c u.1) = (φ (x.1 * c)) u.1 := by rw [map_mul]; rfl
          _ = (φ (c * x.1)) u.1 := by rw [hC_comm x.1 c]
          _ = φ c (φ x.1 u.1) := by rw [map_mul]; rfl
          _ = φ c u.1 := by rw [hxu]
      let actC : C →* MulAut U :=
        { toFun := fun c =>
            { toFun := fun u => ⟨φ c u.1, hpresU c u⟩
              invFun := fun u => ⟨φ c⁻¹ u.1, hpresU c⁻¹ u⟩
              left_inv := fun u => Subtype.ext (by
                change φ c⁻¹ (φ c u.1) = u.1
                calc φ c⁻¹ (φ c u.1) = (φ (c⁻¹ * c)) u.1 := by rw [map_mul]; rfl
                  _ = u.1 := by rw [inv_mul_cancel, map_one]; rfl)
              right_inv := fun u => Subtype.ext (by
                change φ c (φ c⁻¹ u.1) = u.1
                calc φ c (φ c⁻¹ u.1) = (φ (c * c⁻¹)) u.1 := by rw [map_mul]; rfl
                  _ = u.1 := by rw [mul_inv_cancel, map_one]; rfl)
              map_mul' := fun a b => Subtype.ext (map_mul (φ c) a.1 b.1) }
          map_one' := by ext u; change φ 1 u.1 = u.1; rw [map_one]; rfl
          map_mul' := fun a b => by ext u; change φ (a * b) u.1 = φ a (φ b u.1); rw [map_mul]; rfl }
      let ψ : (C ⧸ R) →* MulAut U :=
        QuotientGroup.lift R actC (fun c hc => by
          ext u
          exact u.2 ⟨c, hc⟩)
      -- Bijection between `C`-fixed classes of `Y` and `(C ⧸ R)`-fixed classes of `U`.
      have hbijR := coprime_fixed_classes_bijective_of_prime hr hRcard hcopR φR
      let eR := Equiv.ofBijective _ hbijR
      have hstep : Nat.card { cl : ConjClasses Y // ∀ c : C, ConjClasses.map (φ c).toMonoidHom cl = cl } =
          Nat.card { cl : ConjClasses U // ∀ q : C ⧸ R, ConjClasses.map (ψ q).toMonoidHom cl = cl } := by
        apply Nat.card_congr
        refine
          { toFun := fun ⟨cl, hcl⟩ =>
              ⟨eR.symm ⟨cl, fun x => hcl x.1⟩, fun q => by
                obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
                apply eR.injective
                ext
                have hspec : (eR (eR.symm ⟨cl, fun x => hcl x.1⟩)).1 = cl :=
                  congrArg Subtype.val (eR.apply_symm_apply _)
                set clU := eR.symm ⟨cl, fun x => hcl x.1⟩
                have heqU : ConjClasses.map U.subtype clU = cl := hspec
                have hcomm_map : ConjClasses.map U.subtype
                    (ConjClasses.map (ψ (QuotientGroup.mk c)).toMonoidHom clU) =
                    ConjClasses.map (φ c).toMonoidHom (ConjClasses.map U.subtype clU) := by
                  obtain ⟨u, hu⟩ := conjClasses_surj clU
                  rw [← hu]
                  rfl
                change ConjClasses.map U.subtype
                  (ConjClasses.map (ψ (QuotientGroup.mk c)).toMonoidHom clU) =
                  ConjClasses.map U.subtype clU
                rw [hcomm_map, heqU, hcl c]⟩
            invFun := fun ⟨clU, hclU⟩ =>
              ⟨ConjClasses.map U.subtype clU, fun c => by
                have hcomm_map : ConjClasses.map (φ c).toMonoidHom (ConjClasses.map U.subtype clU) =
                    ConjClasses.map U.subtype
                      (ConjClasses.map (ψ (QuotientGroup.mk c)).toMonoidHom clU) := by
                  obtain ⟨u, rfl⟩ := conjClasses_surj clU
                  rfl
                rw [hcomm_map, hclU (QuotientGroup.mk c)]⟩
            left_inv := fun ⟨cl, hcl⟩ => by
              apply Subtype.ext
              dsimp only
              exact congrArg Subtype.val (eR.apply_symm_apply ⟨cl, fun x => hcl x.1⟩)
            right_inv := fun ⟨clU, hclU⟩ => by
              apply Subtype.ext
              exact eR.symm_apply_apply clU }
      rw [hstep]
      have hquot_lt : Nat.card (C ⧸ R) < n := by
        rw [← hn, ← Subgroup.index_eq_card]
        have hlag := Subgroup.card_mul_index R
        have hipos : 0 < R.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        rw [hRcard] at hlag
        have hr1 : 1 < r := hr.one_lt
        nlinarith
      have hcopQ : Nat.Coprime (Nat.card (C ⧸ R)) (Nat.card U) :=
        (hcop.coprime_dvd_left (Subgroup.card_quotient_dvd_card R)).coprime_dvd_right
          (Subgroup.card_subgroup_dvd_card U)
      have : IsCyclic (C ⧸ R) := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective R)
      rw [ih (Nat.card (C ⧸ R)) hquot_lt hcopQ ψ rfl]
      -- Identify `fixedSubgroup ψ ≃* fixedSubgroup φ`.
      apply classNum_congr
      exact
        { toFun := fun ⟨⟨y, hyR⟩, hyQ⟩ => ⟨y, fun c => congrArg Subtype.val (hyQ (QuotientGroup.mk c))⟩
          invFun := fun ⟨y, hyC⟩ => ⟨⟨y, fun x => hyC x.1⟩, fun q => by
            obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
            exact Subtype.ext (hyC c)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }

/-- **Section 3.1, Eq. (4)**: Class number formula for a normal subgroup `Y ◁ X` of prime index `r`. -/
theorem prime_index_classNum {X : Type*} [Group X] [Finite X]
    (Y : Subgroup X) [Y.Normal] {r : ℕ} (hr : r.Prime) (hidx : Nat.card (X ⧸ Y) = r) :
    ∃ f : ℕ,
      f = fixedClassCount Y r ∧
      r * classNum X = classNum Y + (r ^ 2 - 1) * f ∧
      1 ≤ f ∧ f ≤ classNum Y ∧
      f ≡ classNum Y [MOD r] ∧
      (Odd (Nat.card X) → Odd f) ∧
      (¬ r ∣ Nat.card Y →
        ∃ U : Subgroup Y, f = classNum U ∧ Nat.card U ≡ Nat.card Y [MOD r] ∧
          Nat.card U ∣ Nat.card Y) := by
  have : Fact r.Prime := ⟨hr⟩
  have : IsCyclic (X ⧸ Y) := isCyclic_of_prime_card hidx
  refine ⟨fixedClassCount Y r, rfl, ?_, fixedClassCount_pos Y r,
    fixedClassCount_le_classNum Y r, ?_, fun hodd => odd_fixedClassCount_of_odd Y hodd r, ?_⟩
  · -- Eq. (4) from Eq. (3)
    have h3 := cyclic_quotient_classNum Y
    rw [hidx, hr.divisors, Finset.sum_pair hr.ne_one.symm, jordanTotient2_one, one_mul,
      fixedClassCount_one, jordanTotient2_prime hr] at h3
    exact h3
  · -- `f ≡ classNum Y [MOD r]` via `IsPGroup.card_modEq_card_fixedPoints`
    have hQ_pgroup : IsPGroup r (X ⧸ Y) := IsPGroup.of_card (by rw [hidx, pow_one])
    let : MulAction (X ⧸ Y) (ConjClasses Y) :=
      { smul := conjClassAct Y
        one_smul := conjClassAct_one Y
        mul_smul := conjClassAct_mul Y }
    have hmod := hQ_pgroup.card_modEq_card_fixedPoints (ConjClasses Y)
    have hfix_eq : Nat.card (MulAction.fixedPoints (X ⧸ Y) (ConjClasses Y)) =
        fixedClassCount Y r := by
      unfold fixedClassCount
      apply Nat.card_congr
      exact
        { toFun := fun ⟨c, hc⟩ => ⟨c, fun q _ => hc q⟩
          invFun := fun ⟨c, hc⟩ => ⟨c, fun q => hc q (by
            have : Fintype (X ⧸ Y) := Fintype.ofFinite _
            rw [← hidx, Nat.card_eq_fintype_card]; exact pow_card_eq_one)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hfix_eq] at hmod
    exact hmod.symm
  · -- Coprime case: Schur-Zassenhaus gives a complement `C` of order `r`.
    intro hndvd
    have hcopY : Nat.Coprime (Nat.card Y) Y.index := by
      rw [Subgroup.index_eq_card, hidx]
      exact (hr.coprime_iff_not_dvd.mpr hndvd).symm
    obtain ⟨C, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcopY
    have hCcard : Nat.card C = r := by
      rw [← hcomp.symm.index_eq_card, Subgroup.index_eq_card, hidx]
    have : IsCyclic C := isCyclic_of_prime_card hCcard
    let φ : C →* MulAut Y :=
      { toFun := fun c => cf_conjAutNormal Y c.1
        map_one' := conjAutNormal_one Y
        map_mul' := fun a b => conjAutNormal_mul Y a.1 b.1 }
    have hcopC : Nat.Coprime (Nat.card C) (Nat.card Y) := by
      rw [hCcard]; exact hr.coprime_iff_not_dvd.mpr hndvd
    have hbij_q : Function.Surjective (fun c : C => (QuotientGroup.mk c.1 : X ⧸ Y)) := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨⟨y, c⟩, hxy⟩ := (Subgroup.isComplement'_def.mp hcomp).2 x
      refine ⟨c, ?_⟩
      change (QuotientGroup.mk c.1 : X ⧸ Y) = QuotientGroup.mk x
      have hxy' : y.1 * c.1 = x := hxy
      rw [← hxy', QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y.1).mpr y.2, one_mul]
    have hf_eq : fixedClassCount Y r =
        Nat.card { cl : ConjClasses Y // ∀ c : C, ConjClasses.map (φ c).toMonoidHom cl = cl } := by
      unfold fixedClassCount
      apply Nat.card_congr
      exact
        { toFun := fun ⟨cl, hcl⟩ => ⟨cl, fun c => by
            have hq := hcl (QuotientGroup.mk c.1) (by
              have : Fintype (X ⧸ Y) := Fintype.ofFinite _
              rw [← hidx, Nat.card_eq_fintype_card]; exact pow_card_eq_one)
            exact hq⟩
          invFun := fun ⟨cl, hcl⟩ => ⟨cl, fun q _ => by
            obtain ⟨c, rfl⟩ := hbij_q q
            exact hcl c⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    refine ⟨fixedSubgroup φ, ?_, ?_, Subgroup.card_subgroup_dvd_card _⟩
    · rw [hf_eq]
      exact coprime_fixed_classes_eq_classNum_fixedSubgroup hcopC φ
    · have hC_pgroup : IsPGroup r C := IsPGroup.of_card (by rw [hCcard, pow_one])
      let : MulAction C Y :=
        { smul := fun c y => φ c y
          one_smul := fun y => by change φ 1 y = y; rw [map_one]; rfl
          mul_smul := fun a b y => by change φ (a * b) y = φ a (φ b y); rw [map_mul]; rfl }
      have hmod := hC_pgroup.card_modEq_card_fixedPoints Y
      have hfix : Nat.card (MulAction.fixedPoints C Y) = Nat.card (fixedSubgroup φ) := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨y, hy⟩ => ⟨y, hy⟩
            invFun := fun ⟨y, hy⟩ => ⟨y, hy⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hfix] at hmod
      exact hmod.symm

/-- **Section 5.1, Eq. (9)**: Class number formula for a cyclic quotient of order `9`. -/
theorem cyclic_order9_classNum {X : Type*} [Group X] [Finite X]
    (Y : Subgroup X) [Y.Normal] [hcyc : IsCyclic (X ⧸ Y)] (hidx : Nat.card (X ⧸ Y) = 9) :
    ∃ f g : ℕ,
      f = fixedClassCount Y 3 ∧ g = fixedClassCount Y 9 ∧
      9 * classNum X = classNum Y + 8 * f + 72 * g ∧
      1 ≤ g ∧ g ≤ f ∧ f ≤ classNum Y ∧
      9 ∣ classNum Y - f ∧ 3 ∣ f - g ∧
      (Odd (Nat.card X) → Odd f ∧ Odd g) := by
  have h3 := cyclic_quotient_classNum Y
  rw [hidx] at h3
  have hdiv9 : (9 : ℕ).divisors = {1, 3, 9} := by decide
  rw [hdiv9] at h3
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceEqDiff] at h3
  rw [jordanTotient2_one, one_mul, fixedClassCount_one, jordanTotient2_three,
    jordanTotient2_nine] at h3
  refine ⟨fixedClassCount Y 3, fixedClassCount Y 9, rfl, rfl, by omega,
    fixedClassCount_pos Y 9, fixedClassCount_le_of_dvd Y (by norm_num),
    fixedClassCount_le_classNum Y 3, ?_, ?_, fun hodd =>
      ⟨odd_fixedClassCount_of_odd Y hodd 3, odd_fixedClassCount_of_odd Y hodd 9⟩⟩
  · -- `9 ∣ classNum Y - f`: `X ⧸ Y` acts freely on the classes NOT fixed by the order-3 subgroup!
    classical
    have : Fintype (X ⧸ Y) := Fintype.ofFinite _
    have : Fintype (ConjClasses Y) := Fintype.ofFinite _
    obtain ⟨gen, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hord_gen : orderOf gen = 9 := by
      rw [← Nat.card_zpowers, hgen, Subgroup.card_top, hidx]
    let : MulAction (X ⧸ Y) (ConjClasses Y) :=
      { smul := conjClassAct Y
        one_smul := conjClassAct_one Y
        mul_smul := conjClassAct_mul Y }
    let S := { c : ConjClasses Y // ¬ (∀ q : X ⧸ Y, q ^ 3 = 1 → conjClassAct Y q c = c) }
    have hS_card : Nat.card S = classNum Y - fixedClassCount Y 3 := by
      unfold classNum fixedClassCount
      simp only [Nat.card_eq_fintype_card]
      have hadd := Fintype.card_subtype_compl (fun c : ConjClasses Y =>
        ∀ q : X ⧸ Y, q ^ 3 = 1 → conjClassAct Y q c = c)
      omega
    -- `X ⧸ Y` preserves `S` and acts freely on `S`.
    let : MulAction (X ⧸ Y) S :=
      { smul := fun q ⟨c, hc⟩ => ⟨conjClassAct Y q c, fun hfix => hc (fun r hr => by
          have hcomm : q * r = r * q := mul_comm' q r
          have h1 : conjClassAct Y q (conjClassAct Y r c) = conjClassAct Y q c := by
            rw [← conjClassAct_mul, hcomm, conjClassAct_mul, hfix r hr]
          have h2 := congrArg (conjClassAct Y q⁻¹) h1
          rw [← conjClassAct_mul, inv_mul_cancel, conjClassAct_one,
            ← conjClassAct_mul, inv_mul_cancel, conjClassAct_one] at h2
          exact h2)⟩
        one_smul := fun ⟨c, _⟩ => Subtype.ext (conjClassAct_one Y c)
        mul_smul := fun a b ⟨c, _⟩ => Subtype.ext (conjClassAct_mul Y a b c) }
    have hfree : ∀ (c : S) (q : X ⧸ Y), q • c = c → q = 1 := by
      intro c q hq
      by_contra hne
      have hord_dvd : orderOf q ∣ 9 := by
        rw [← hidx]; exact _root_.orderOf_dvd_natCard q
      have hord_ne1 : orderOf q ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
      have h3_dvd_ord : 3 ∣ orderOf q := by
        have hdiv : orderOf q ∈ (9 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hord_dvd, by norm_num⟩
        rw [hdiv9] at hdiv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
        rcases hdiv with h1 | h3 | h9
        · exact absurd h1 hord_ne1
        · omega
        · omega
      let r₀ := q ^ (orderOf q / 3)
      have hr₀_ord : orderOf r₀ = 3 := by
        rw [orderOf_pow]
        obtain ⟨k, hk⟩ := h3_dvd_ord
        have hpos : 0 < k := by
          have : 0 < orderOf q := orderOf_pos q
          omega
        have hdiv : orderOf q / 3 = k := by rw [hk]; omega
        rw [hdiv, hk, Nat.gcd_eq_right (dvd_mul_left k 3)]
        exact Nat.mul_div_cancel 3 hpos
      have hr₀_fix : conjClassAct Y r₀ c.1 = c.1 := by
        have hq_fix : conjClassAct Y q c.1 = c.1 := congrArg Subtype.val hq
        have hpow : ∀ n : ℕ, conjClassAct Y (q ^ n) c.1 = c.1 := by
          intro n
          induction n with
          | zero => rw [pow_zero, conjClassAct_one]
          | succ n ih => rw [pow_succ, conjClassAct_mul, hq_fix, ih]
        exact hpow _
      have hord_gen_z : (orderOf gen : ℤ) = 9 := by exact_mod_cast hord_gen
      have h3_sub : ∀ r : X ⧸ Y, r ^ 3 = 1 → r ∈ Subgroup.zpowers r₀ := by
        intro r hr3
        have hr_in : r ∈ Subgroup.zpowers gen := hgen.symm ▸ Subgroup.mem_top r
        obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr_in
        have hr0_in : r₀ ∈ Subgroup.zpowers gen := hgen.symm ▸ Subgroup.mem_top r₀
        obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hr0_in
        have ha9 : (9 : ℤ) ∣ 3 * a := by
          rw [← hord_gen_z, orderOf_dvd_iff_zpow_eq_one, mul_comm, zpow_mul]
          simpa using hr3
        have ha3 : (3 : ℤ) ∣ a := by omega
        have hb9 : (9 : ℤ) ∣ 3 * b := by
          rw [← hord_gen_z, orderOf_dvd_iff_zpow_eq_one, mul_comm, zpow_mul, hb]
          have : r₀ ^ (3 : ℕ) = 1 := by rw [← hr₀_ord]; exact pow_orderOf_eq_one r₀
          simpa using this
        have hb3 : (3 : ℤ) ∣ b := by omega
        have hnb9 : ¬ ((9 : ℤ) ∣ b) := by
          intro h9
          have h1 : r₀ = 1 := by
            rw [← hb]
            exact orderOf_dvd_iff_zpow_eq_one.mp (hord_gen_z.symm ▸ h9)
          rw [h1, orderOf_one] at hr₀_ord
          omega
        obtain ⟨a', rfl⟩ := ha3
        obtain ⟨b', rfl⟩ := hb3
        have hb'ndvd : ¬ ((3 : ℤ) ∣ b') := fun ⟨m, hm⟩ => hnb9 ⟨m, by omega⟩
        have hcong : (9 : ℤ) ∣ (3 * a' - (3 * b') * (b' * a')) := by
          have hmod3 : b' % 3 = 1 ∨ b' % 3 = 2 := by omega
          rcases hmod3 with h1 | h2
          · obtain ⟨q', hq'⟩ : ∃ q' : ℤ, b' = 3 * q' + 1 := ⟨b' / 3, by omega⟩
            refine ⟨-a' * (3 * q' * q' + 2 * q'), ?_⟩
            rw [hq']; ring
          · obtain ⟨q', hq'⟩ : ∃ q' : ℤ, b' = 3 * q' + 2 := ⟨b' / 3, by omega⟩
            refine ⟨-a' * (3 * q' * q' + 4 * q' + 1), ?_⟩
            rw [hq']; ring
        rw [Subgroup.mem_zpowers_iff]
        refine ⟨b' * a', ?_⟩
        rw [← hb, ← zpow_mul]
        have hdiff : gen ^ (3 * a' - 3 * b' * (b' * a')) = 1 :=
          orderOf_dvd_iff_zpow_eq_one.mp (hord_gen_z.symm ▸ hcong)
        rw [zpow_sub] at hdiff
        exact (mul_inv_eq_one.mp hdiff).symm
      apply c.2
      intro r hr3
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (h3_sub r hr3)
      rw [← hk]
      have hr₀_inv : conjClassAct Y r₀⁻¹ c.1 = c.1 := by
        have := congrArg (conjClassAct Y r₀⁻¹) hr₀_fix
        rw [← conjClassAct_mul, inv_mul_cancel, conjClassAct_one] at this
        exact this.symm
      clear hr3 hk
      induction k with
      | zero => rw [zpow_zero, conjClassAct_one]
      | succ n ih => rw [zpow_add_one, conjClassAct_mul, hr₀_fix, ih]
      | pred n ih => rw [zpow_sub_one, conjClassAct_mul, hr₀_inv, ih]
    -- Free action of order-9 group on `S` implies `9 ∣ |S|`.
    rw [← hS_card, ← hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let qmap : S → MulAction.orbitRel.Quotient (X ⧸ Y) S := Quotient.mk''
    have hfib : ∀ ω : MulAction.orbitRel.Quotient (X ⧸ Y) S,
        Fintype.card { s : S // qmap s = ω } = Fintype.card (X ⧸ Y) := by
      intro ω
      have hst := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (X ⧸ Y) (Quotient.out ω)
      have hstab : Fintype.card (MulAction.stabilizer (X ⧸ Y) (Quotient.out ω)) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨1, one_mem _⟩, fun ⟨q, hq⟩ => Subtype.ext (hfree _ q hq)⟩
      rw [hstab, mul_one] at hst
      rw [← hst]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨s, hs⟩ => ⟨s, MulAction.orbitRel_apply.mp
            (Quotient.exact' (hs.trans (Quotient.out_eq' ω).symm))⟩
          invFun := fun ⟨s, hs⟩ => ⟨s, (Quotient.sound' (MulAction.orbitRel_apply.mpr hs)).trans
            (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hsum : Fintype.card S =
        ∑ ω : MulAction.orbitRel.Quotient (X ⧸ Y) S, Fintype.card { s : S // qmap s = ω } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv qmap).symm
    rw [hsum]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left _ _
  · -- `3 ∣ f - g`: `X ⧸ Y` (a `3`-group!) acts on `F_3` with fixed points `F_9`.
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hQ_pgroup : IsPGroup 3 (X ⧸ Y) := IsPGroup.of_card (n := 2) (by rw [hidx]; norm_num)
    let F3 := { c : ConjClasses Y // ∀ q : X ⧸ Y, q ^ 3 = 1 → conjClassAct Y q c = c }
    let : MulAction (X ⧸ Y) F3 :=
      { smul := fun q ⟨c, hc⟩ => ⟨conjClassAct Y q c, fun r hr => by
          have hcomm : q * r = r * q := mul_comm' q r
          rw [← conjClassAct_mul, ← hcomm, conjClassAct_mul, hc r hr]⟩
        one_smul := fun ⟨c, _⟩ => Subtype.ext (conjClassAct_one Y c)
        mul_smul := fun a b ⟨c, _⟩ => Subtype.ext (conjClassAct_mul Y a b c) }
    have hmod := hQ_pgroup.card_modEq_card_fixedPoints F3
    have hfix_eq : Nat.card (MulAction.fixedPoints (X ⧸ Y) F3) = fixedClassCount Y 9 := by
      unfold fixedClassCount
      apply Nat.card_congr
      exact
        { toFun := fun ⟨⟨c, _⟩, hc⟩ => ⟨c, fun q _ => congrArg Subtype.val (hc q)⟩
          invFun := fun ⟨c, hc⟩ => ⟨⟨c, fun q hq => hc q (by
            have : Fintype (X ⧸ Y) := Fintype.ofFinite _
            rw [← hidx, Nat.card_eq_fintype_card]; exact pow_card_eq_one)⟩,
            fun q => Subtype.ext (hc q (by
              have : Fintype (X ⧸ Y) := Fintype.ofFinite _
              rw [← hidx, Nat.card_eq_fintype_card]; exact pow_card_eq_one))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hfix_eq] at hmod
    exact (Nat.modEq_iff_dvd' (fixedClassCount_le_of_dvd Y (by norm_num))).mp hmod.symm

end CyclicQuotients

/-! ## Section 3.2: Coprime Semidirect Products (Eqs. (5), (6), (7), (8)) -/

section CoprimeSemidirect

/-- Convenience lemma: if `P ◁ X` and `H ≤ X` satisfy `P ⊓ H = ⊥` and `P ⊔ H = ⊤`,
then `IsComplement' P H`. -/
lemma isComplement'_of_normal_inf_sup {X : Type*} [Group X]
    (P H : Subgroup X) [hP : P.Normal] (hinf : P ⊓ H = ⊥) (hsup : P ⊔ H = ⊤) :
    IsComplement' P H := by
  rw [Subgroup.isComplement'_def]
  constructor
  · rintro ⟨p₁, h₁⟩ ⟨p₂, h₂⟩ heq
    change p₁.1 * h₁.1 = p₂.1 * h₂.1 at heq
    have hmem : p₂.1⁻¹ * p₁.1 = h₂.1 * h₁.1⁻¹ := by
      calc p₂.1⁻¹ * p₁.1 = p₂.1⁻¹ * (p₁.1 * h₁.1) * h₁.1⁻¹ := by group
        _ = p₂.1⁻¹ * (p₂.1 * h₂.1) * h₁.1⁻¹ := by rw [heq]
        _ = h₂.1 * h₁.1⁻¹ := by group
    have hboth : p₂.1⁻¹ * p₁.1 ∈ P ⊓ H :=
      ⟨P.mul_mem (P.inv_mem p₂.2) p₁.2, hmem ▸ H.mul_mem h₂.2 (H.inv_mem h₁.2)⟩
    rw [hinf, Subgroup.mem_bot] at hboth
    have hp : p₁ = p₂ := Subtype.ext (by
      calc p₁.1 = p₂.1 * (p₂.1⁻¹ * p₁.1) := by group
        _ = p₂.1 * 1 := by rw [hboth]
        _ = p₂.1 := mul_one _)
    have hh : h₁ = h₂ := Subtype.ext (by
      have h1 : h₂.1 * h₁.1⁻¹ = 1 := hmem.symm.trans hboth
      calc h₁.1 = (h₂.1 * h₁.1⁻¹)⁻¹ * h₂.1 := by group
        _ = 1⁻¹ * h₂.1 := by rw [h1]
        _ = h₂.1 := by group)
    exact Prod.ext hp hh
  · intro x
    have hx : x ∈ (P ⊔ H : Subgroup X) := hsup.symm ▸ Subgroup.mem_top x
    rw [← SetLike.mem_coe, Subgroup.normal_mul P H] at hx
    obtain ⟨p, hp, h, hh, rfl⟩ := hx
    exact ⟨(⟨p, hp⟩, ⟨h, hh⟩), rfl⟩

/-- **Schur-Zassenhaus conjugacy for cyclic complements**: if `N ◁ G` has coprime cyclic
complements `C₁, C₂` in a finite group `G`, then `C₂ = n C₁ n⁻¹` for some `n ∈ N`.
No solvability of `N` is required (uses Sylow's theorem + induction on `|C₁|`). -/
theorem cyclic_complements_conjugate {G : Type u} [Group G] [Finite G]
    (N C₁ C₂ : Subgroup G) [hN : N.Normal]
    (h1 : IsComplement' N C₁) (h2 : IsComplement' N C₂)
    [hcyc : IsCyclic C₁] (hcop : Nat.Coprime (Nat.card N) (Nat.card C₁)) :
    ∃ n ∈ N, C₂ = C₁.map (MulAut.conj n).toMonoidHom := by
  induction hn : Nat.card C₁ using Nat.strong_induction_on generalizing G with
  | ind m ih =>
    have hcard_eq : Nat.card C₂ = Nat.card C₁ := by
      rw [← h1.symm.index_eq_card, ← h2.symm.index_eq_card]
    by_cases hm1 : m ≤ 1
    · have hc1 : Nat.card C₁ = 1 := by
        have hpos : 0 < Nat.card C₁ := Nat.card_pos
        omega
      have hbot1 : C₁ = ⊥ := Subgroup.card_eq_one.mp hc1
      have hbot2 : C₂ = ⊥ := Subgroup.card_eq_one.mp (hcard_eq.trans hc1)
      refine ⟨1, N.one_mem, ?_⟩
      rw [hbot1, hbot2, Subgroup.map_bot]
    · have hm_gt : 1 < m := by omega
      obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
      have : Fact p.Prime := ⟨hp⟩
      -- `C₂` is isomorphic to `G ⧸ N ≃* C₁`, hence cyclic and commutative.
      have e12 : C₁ ≃* C₂ := h1.symm.QuotientMulEquiv.symm.trans h2.symm.QuotientMulEquiv
      have hcyc2 : IsCyclic C₂ := isCyclic_of_surjective e12.toMonoidHom e12.surjective
      have hC1_comm : ∀ a b : C₁, a * b = b * a := fun a b => mul_comm' a b
      have hC2_comm : ∀ a b : C₂, a * b = b * a := fun a b => mul_comm' a b
      -- Pick Sylow `p`-subgroups of `C₁` and `C₂`; they are Sylow `p`-subgroups of `G`.
      obtain ⟨P₁⟩ := Sylow.nonempty (p := p) (G := C₁)
      obtain ⟨P₂⟩ := Sylow.nonempty (p := p) (G := C₂)
      let S₁ : Subgroup G := (P₁ : Subgroup C₁).map C₁.subtype
      let S₂ : Subgroup G := (P₂ : Subgroup C₂).map C₂.subtype
      have hndvd_N : ¬ p ∣ Nat.card N := fun h =>
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h (hn.symm ▸ hp_dvd))
      have hG_card : Nat.card G = Nat.card N * Nat.card C₁ := by
        rw [← h1.symm.index_eq_card, Subgroup.card_mul_index]
      have hS1_idx : ¬ p ∣ S₁.index := by
        have hcard_S1 : Nat.card S₁ = Nat.card P₁ :=
          Subgroup.card_map_of_injective C₁.subtype_injective
        have hlag_G := Subgroup.card_mul_index S₁
        have hlag_C1 := Subgroup.card_mul_index (P₁ : Subgroup C₁)
        have hidx_eq : S₁.index = Nat.card N * (P₁ : Subgroup C₁).index := by
          have hpos : 0 < Nat.card P₁ := Nat.card_pos
          apply Nat.eq_of_mul_eq_mul_left hpos
          calc Nat.card P₁ * S₁.index = Nat.card S₁ * S₁.index := by rw [hcard_S1]
            _ = Nat.card G := hlag_G
            _ = Nat.card N * Nat.card C₁ := hG_card
            _ = Nat.card N * (Nat.card P₁ * (P₁ : Subgroup C₁).index) := by rw [hlag_C1]
            _ = Nat.card P₁ * (Nat.card N * (P₁ : Subgroup C₁).index) := by ring
        rw [hidx_eq]
        intro hdiv
        rcases hp.dvd_mul.mp hdiv with hN_dvd | hP1_dvd
        · exact hndvd_N hN_dvd
        · exact P₁.not_dvd_index hP1_dvd
      have hS2_idx : ¬ p ∣ S₂.index := by
        have hcard_S2 : Nat.card S₂ = Nat.card P₂ :=
          Subgroup.card_map_of_injective C₂.subtype_injective
        have hlag_G := Subgroup.card_mul_index S₂
        have hlag_C2 := Subgroup.card_mul_index (P₂ : Subgroup C₂)
        have hidx_eq : S₂.index = Nat.card N * (P₂ : Subgroup C₂).index := by
          have hpos : 0 < Nat.card P₂ := Nat.card_pos
          apply Nat.eq_of_mul_eq_mul_left hpos
          calc Nat.card P₂ * S₂.index = Nat.card S₂ * S₂.index := by rw [hcard_S2]
            _ = Nat.card G := hlag_G
            _ = Nat.card N * Nat.card C₂ := by rw [hG_card, hcard_eq]
            _ = Nat.card N * (Nat.card P₂ * (P₂ : Subgroup C₂).index) := by rw [hlag_C2]
            _ = Nat.card P₂ * (Nat.card N * (P₂ : Subgroup C₂).index) := by ring
        rw [hidx_eq]
        intro hdiv
        rcases hp.dvd_mul.mp hdiv with hN_dvd | hP2_dvd
        · exact hndvd_N hN_dvd
        · exact P₂.not_dvd_index hP2_dvd
      let Syl₁ : Sylow p G := (P₁.isPGroup.map C₁.subtype).toSylow hS1_idx
      let Syl₂ : Sylow p G := (P₂.isPGroup.map C₂.subtype).toSylow hS2_idx
      -- By Sylow's theorem, `g • Syl₁ = Syl₂`, and writing `g = n₁ * c₁` gives `n₁` conjugating `S₁` to `S₂`.
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G Syl₁ Syl₂
      obtain ⟨⟨n₁, c₁⟩, hnc⟩ := (Subgroup.isComplement'_def.mp h1).2 g
      have hg_eq : n₁.1 * c₁.1 = g := hnc
      have hS2_eq : S₂ = S₁.map (MulAut.conj n₁.1).toMonoidHom := by
        have h1_smul : ((g • Syl₁ : Sylow p G) : Subgroup G) = S₂ := by
          rw [hg]; exact IsPGroup.toSylow_coe _ _
        have h2_smul : ((g • Syl₁ : Sylow p G) : Subgroup G) = S₁.map (MulAut.conj g).toMonoidHom := by
          rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def, IsPGroup.toSylow_coe]
          rfl
        have hc1_norm : S₁.map (MulAut.conj c₁.1).toMonoidHom = S₁ := by
          ext x
          simp only [Subgroup.mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩
            obtain ⟨z, hz, rfl⟩ := hy
            have hcomm : (MulAut.conj c₁.1).toMonoidHom z.1 = z.1 := by
              have hc : c₁.1 * z.1 = z.1 * c₁.1 := congrArg Subtype.val (hC1_comm c₁ z)
              change c₁.1 * z.1 * c₁.1⁻¹ = z.1
              calc c₁.1 * z.1 * c₁.1⁻¹ = z.1 * c₁.1 * c₁.1⁻¹ := by rw [hc]
                _ = z.1 := by group
            change (MulAut.conj c₁.1).toMonoidHom z.1 ∈ S₁
            rw [hcomm]; exact ⟨z, hz, rfl⟩
          · intro hx
            obtain ⟨z, hz, rfl⟩ := hx
            refine ⟨z.1, ⟨z, hz, rfl⟩, ?_⟩
            have hc : c₁.1 * z.1 = z.1 * c₁.1 := congrArg Subtype.val (hC1_comm c₁ z)
            change c₁.1 * z.1 * c₁.1⁻¹ = z.1
            calc c₁.1 * z.1 * c₁.1⁻¹ = z.1 * c₁.1 * c₁.1⁻¹ := by rw [hc]
              _ = z.1 := by group
        have hconj_comp : (MulAut.conj (n₁.1 * c₁.1)).toMonoidHom =
            (MulAut.conj n₁.1).toMonoidHom.comp (MulAut.conj c₁.1).toMonoidHom := by
          ext x; simp [MulAut.conj_apply, mul_assoc]
        rw [← h1_smul, h2_smul, ← hg_eq, hconj_comp, ← Subgroup.map_map, hc1_norm]
      -- Conjugate `C₁` by `n₁` to `C₁'`, so `S₂ ≤ C₁' ⊓ C₂`.
      let C₁' : Subgroup G := C₁.map (MulAut.conj n₁.1).toMonoidHom
      have hS2_le_C1' : S₂ ≤ C₁' := by
        rw [hS2_eq]
        exact Subgroup.map_mono (Subgroup.map_subtype_le _)
      have hS2_le_C2 : S₂ ≤ C₂ := Subgroup.map_subtype_le _
      have h1' : IsComplement' N C₁' := by
        have hN_map : N.map (MulAut.conj n₁.1).toMonoidHom = N := by
          ext x
          simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          exact ⟨by rintro ⟨y, hy, rfl⟩; exact hN.conj_mem y hy n₁.1,
            fun hx => ⟨n₁.1⁻¹ * x * n₁.1, by simpa using hN.conj_mem x hx n₁.1⁻¹, by group⟩⟩
        have hinf : N ⊓ C₁' = ⊥ := by
          rw [eq_bot_iff]
          rintro x ⟨hxN, a, haC, rfl⟩
          have haN : a ∈ N := by
            have h1 := hN.conj_mem _ hxN n₁.1⁻¹
            change n₁.1⁻¹ * (n₁.1 * a * n₁.1⁻¹) * (n₁.1⁻¹)⁻¹ ∈ N at h1
            rwa [show n₁.1⁻¹ * (n₁.1 * a * n₁.1⁻¹) * (n₁.1⁻¹)⁻¹ = a by group] at h1
          have habot : a ∈ N ⊓ C₁ := ⟨haN, haC⟩
          rw [h1.disjoint.eq_bot, Subgroup.mem_bot] at habot
          rw [habot, map_one]; exact Subgroup.mem_bot.mpr rfl
        have hsup : N ⊔ C₁' = ⊤ := by
          rw [← hN_map, ← Subgroup.map_sup, h1.sup_eq_top,
            Subgroup.map_top_of_surjective _ (MulAut.conj n₁.1).surjective]
        exact isComplement'_of_normal_inf_sup N C₁' hinf hsup
      -- Both `C₁'` and `C₂` are abelian, hence contained in `M := S₂.normalizer`.
      let M : Subgroup G := Subgroup.normalizer S₂
      have hC1'_le_M : C₁' ≤ M := by
        rintro x ⟨a, ha, rfl⟩
        rw [Subgroup.mem_normalizer_iff]
        intro s
        let ax := (MulAut.conj n₁.1).toMonoidHom a
        have hcomm : ∀ y ∈ C₁', ax * y * ax⁻¹ = y := by
          rintro y ⟨b, hb, rfl⟩
          have hc : a * b = b * a := congrArg Subtype.val (hC1_comm ⟨a, ha⟩ ⟨b, hb⟩)
          change (n₁.1 * a * n₁.1⁻¹) * (n₁.1 * b * n₁.1⁻¹) * (n₁.1 * a * n₁.1⁻¹)⁻¹ = n₁.1 * b * n₁.1⁻¹
          calc n₁.1 * a * n₁.1⁻¹ * (n₁.1 * b * n₁.1⁻¹) * (n₁.1 * a * n₁.1⁻¹)⁻¹
              = n₁.1 * (a * b) * a⁻¹ * n₁.1⁻¹ := by group
            _ = n₁.1 * (b * a) * a⁻¹ * n₁.1⁻¹ := by rw [hc]
            _ = n₁.1 * b * n₁.1⁻¹ := by group
        change s ∈ S₂ ↔ ax * s * ax⁻¹ ∈ S₂
        constructor
        · intro hs; rw [hcomm s (hS2_le_C1' hs)]; exact hs
        · intro hs
          have h2 := hcomm (ax * s * ax⁻¹) (hS2_le_C1' hs)
          have h3 : ax * s * ax⁻¹ = s := by
            have h4 := congrArg (fun z => ax⁻¹ * z * ax) h2
            simpa [mul_assoc] using h4
          rwa [h3] at hs
      have hC2_le_M : C₂ ≤ M := by
        intro x hx
        rw [Subgroup.mem_normalizer_iff]
        intro s
        have hcomm : ∀ y ∈ C₂, x * y * x⁻¹ = y := by
          intro y hy
          have hc : x * y = y * x := congrArg Subtype.val (hC2_comm ⟨x, hx⟩ ⟨y, hy⟩)
          calc x * y * x⁻¹ = y * x * x⁻¹ := by rw [hc]
            _ = y := by group
        constructor
        · intro hs; rw [hcomm s (hS2_le_C2 hs)]; exact hs
        · intro hs
          have h2 := hcomm (x * s * x⁻¹) (hS2_le_C2 hs)
          have h3 : x * s * x⁻¹ = s := by
            have h4 := congrArg (fun z => x⁻¹ * z * x) h2
            simpa [mul_assoc] using h4
          rwa [h3] at hs
      -- Pass to `Q := M ⧸ S₂'`, where `S₂' = S₂.subgroupOf M ◁ M`.
      let S₂' : Subgroup M := S₂.subgroupOf M
      have : S₂'.Normal := Subgroup.normal_in_normalizer
      let π : M →* M ⧸ S₂' := QuotientGroup.mk' S₂'
      let N_M : Subgroup M := N.subgroupOf M
      have : N_M.Normal := Subgroup.normal_subgroupOf
      let N' : Subgroup (M ⧸ S₂') := N_M.map π
      have : N'.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective S₂')
      let C₁'' : Subgroup (M ⧸ S₂') := (C₁'.subgroupOf M).map π
      let C₂'' : Subgroup (M ⧸ S₂') := (C₂.subgroupOf M).map π
      -- Verify `N_M` and `C₁'.subgroupOf M` are complements in `M` (Dedekind modular law).
      have hinf_M1 : N_M ⊓ C₁'.subgroupOf M = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨x, hxM⟩ ⟨hxN, hxC⟩
        have hxbot : x ∈ N ⊓ C₁' := ⟨hxN, hxC⟩
        rw [h1'.disjoint.eq_bot, Subgroup.mem_bot] at hxbot
        exact Subgroup.mem_bot.mpr (Subtype.ext hxbot)
      have hsup_M1 : N_M ⊔ C₁'.subgroupOf M = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hxM⟩ _
        obtain ⟨⟨a, b⟩, hab⟩ := (Subgroup.isComplement'_def.mp h1').2 x
        have hab' : a.1 * b.1 = x := hab
        have haM : a.1 ∈ M := by
          have : a.1 = x * b.1⁻¹ := by rw [← hab']; group
          rw [this]; exact M.mul_mem hxM (M.inv_mem (hC1'_le_M b.2))
        have hmul : (⟨x, hxM⟩ : M) = ⟨a.1, haM⟩ * ⟨b.1, hC1'_le_M b.2⟩ := Subtype.ext hab'.symm
        rw [hmul]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left a.2) (Subgroup.mem_sup_right b.2)
      have hinf_M2 : N_M ⊓ C₂.subgroupOf M = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨x, hxM⟩ ⟨hxN, hxC⟩
        have hxbot : x ∈ N ⊓ C₂ := ⟨hxN, hxC⟩
        rw [h2.disjoint.eq_bot, Subgroup.mem_bot] at hxbot
        exact Subgroup.mem_bot.mpr (Subtype.ext hxbot)
      have hsup_M2 : N_M ⊔ C₂.subgroupOf M = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨x, hxM⟩ _
        obtain ⟨⟨a, b⟩, hab⟩ := (Subgroup.isComplement'_def.mp h2).2 x
        have hab' : a.1 * b.1 = x := hab
        have haM : a.1 ∈ M := by
          have : a.1 = x * b.1⁻¹ := by rw [← hab']; group
          rw [this]; exact M.mul_mem hxM (M.inv_mem (hC2_le_M b.2))
        have hmul : (⟨x, hxM⟩ : M) = ⟨a.1, haM⟩ * ⟨b.1, hC2_le_M b.2⟩ := Subtype.ext hab'.symm
        rw [hmul]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left a.2) (Subgroup.mem_sup_right b.2)
      -- Verify `IsComplement' N' C₁''` and `IsComplement' N' C₂''`.
      have hcomp1'' : IsComplement' N' C₁'' := by
        apply isComplement'_of_normal_inf_sup
        · rw [eq_bot_iff]
          rintro q ⟨⟨a, haN, rfl⟩, ⟨b, hbC, hba⟩⟩
          have hmem : b⁻¹ * a ∈ S₂' := QuotientGroup.eq.mp hba
          have haC : a ∈ C₁'.subgroupOf M := by
            have h1 : a = b * (b⁻¹ * a) := by group
            rw [h1]
            exact (C₁'.subgroupOf M).mul_mem hbC (hS2_le_C1' hmem)
          have habot : a ∈ N_M ⊓ C₁'.subgroupOf M := ⟨haN, haC⟩
          rw [hinf_M1, Subgroup.mem_bot] at habot
          rw [habot, map_one]; exact Subgroup.mem_bot.mpr rfl
        · rw [← Subgroup.map_sup, hsup_M1,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective S₂')]
      have hcomp2'' : IsComplement' N' C₂'' := by
        apply isComplement'_of_normal_inf_sup
        · rw [eq_bot_iff]
          rintro q ⟨⟨a, haN, rfl⟩, ⟨b, hbC, hba⟩⟩
          have hmem : b⁻¹ * a ∈ S₂' := QuotientGroup.eq.mp hba
          have haC : a ∈ C₂.subgroupOf M := by
            have h1 : a = b * (b⁻¹ * a) := by group
            rw [h1]
            exact (C₂.subgroupOf M).mul_mem hbC (hS2_le_C2 hmem)
          have habot : a ∈ N_M ⊓ C₂.subgroupOf M := ⟨haN, haC⟩
          rw [hinf_M2, Subgroup.mem_bot] at habot
          rw [habot, map_one]; exact Subgroup.mem_bot.mpr rfl
        · rw [← Subgroup.map_sup, hsup_M2,
            Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective S₂')]
      -- `C₁''` is cyclic of order `< m`, coprime to `|N'|`.
      have hC1'_equiv : C₁ ≃* C₁'.subgroupOf M :=
        { toFun := fun c => ⟨⟨MulAut.conj n₁.1 c.1, hC1'_le_M ⟨c.1, c.2, rfl⟩⟩, ⟨c.1, c.2, rfl⟩⟩
          invFun := fun c => ⟨(MulAut.conj n₁.1).symm c.1.1, by
            obtain ⟨a, ha, hae⟩ := c.2
            have hae' : (MulAut.conj n₁.1) a = c.1.1 := hae
            have : (MulAut.conj n₁.1).symm c.1.1 = a := by rw [← hae']; simp [MulAut.conj_apply]; group
            rwa [this]⟩
          left_inv := fun c => by ext; simp [MulAut.conj_apply]; group
          right_inv := fun c => by ext; simp [MulAut.conj_apply]; group
          map_mul' := fun a b => by ext; simp }
      have hC1''_cyc : IsCyclic C₁'' := by
        let f : C₁ →* C₁'' :=
          { toFun := fun c => ⟨π (hC1'_equiv c), ⟨hC1'_equiv c, (hC1'_equiv c).2, rfl⟩⟩
            map_one' := by ext; simp
            map_mul' := fun a b => by ext; simp }
        have hf_surj : Function.Surjective f := by
          rintro ⟨q, ⟨x, hx, rfl⟩⟩
          refine ⟨hC1'_equiv.symm ⟨x, hx⟩, ?_⟩
          ext; simp [f]
        exact isCyclic_of_surjective f hf_surj
      have hS2_gt1 : 1 < Nat.card S₂ := by
        have hcard_S2 : Nat.card S₂ = Nat.card P₂ :=
          Subgroup.card_map_of_injective C₂.subtype_injective
        rw [hcard_S2]
        have hp_dvd_C2 : p ∣ Nat.card C₂ := by rw [hcard_eq, hn]; exact hp_dvd
        have hne_bot : (P₂ : Subgroup C₂) ≠ ⊥ := P₂.ne_bot_of_dvd_card hp_dvd_C2
        exact one_lt_card_iff_ne_bot.mpr hne_bot
      have hC1''_lt : Nat.card C₁'' < m := by
        -- `C₁''` is a quotient of `C₁'.subgroupOf M` by kernel `S₂' ≤ C₁'.subgroupOf M`,
        -- and `|S₂'| = |S₂| > 1`.
        let f : C₁'.subgroupOf M →* C₁'' :=
          { toFun := fun c => ⟨π c.1, ⟨c.1, c.2, rfl⟩⟩
            map_one' := by ext; simp
            map_mul' := fun a b => by ext; simp }
        have hf_surj : Function.Surjective f := by
          rintro ⟨q, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
        have hker_card : Nat.card f.ker = Nat.card S₂ := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨⟨x, _⟩, hxker⟩ => ⟨x.1, by
                have h1 : π x = 1 := congrArg Subtype.val hxker
                exact (QuotientGroup.eq_one_iff x).mp h1⟩
              invFun := fun ⟨s, hs⟩ => ⟨⟨⟨s, hC1'_le_M (hS2_le_C1' hs)⟩, hS2_le_C1' hs⟩, by
                ext; exact (QuotientGroup.eq_one_iff _).mpr hs⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hfirst : Nat.card (C₁'.subgroupOf M ⧸ f.ker) = Nat.card C₁'' :=
          Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
        have hlag := Subgroup.card_mul_index f.ker
        rw [Subgroup.index_eq_card, hfirst, hker_card, ← Nat.card_congr hC1'_equiv.toEquiv, hn] at hlag
        have hpos : 0 < Nat.card C₁'' := Nat.card_pos
        nlinarith
      have hN'_dvd : Nat.card N' ∣ Nat.card N := by
        have h1 : Nat.card N' ∣ Nat.card N_M := by
          let f : N_M →* N' :=
            { toFun := fun a => ⟨π a.1, ⟨a.1, a.2, rfl⟩⟩
              map_one' := by ext; simp
              map_mul' := fun a b => by ext; simp }
          have hfs : Function.Surjective f := by
            rintro ⟨q, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
          have hcard := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfs).toEquiv
          rw [← hcard, ← Subgroup.index_eq_card]
          exact Subgroup.index_dvd_card f.ker
        have h2 : Nat.card N_M ∣ Nat.card N := by
          have hcard_eq_inf : Nat.card N_M = Nat.card ((M.subgroupOf N) : Subgroup N) := by
            apply Nat.card_congr
            exact
              { toFun := fun ⟨⟨x, hxM⟩, hxN⟩ => ⟨⟨x, hxN⟩, hxM⟩
                invFun := fun ⟨⟨x, hxN⟩, hxM⟩ => ⟨⟨x, hxM⟩, hxN⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
          rw [hcard_eq_inf]
          exact Subgroup.card_subgroup_dvd_card _
        exact dvd_trans h1 h2
      have hC1''_dvd : Nat.card C₁'' ∣ Nat.card C₁ := by
        let f : C₁ →* C₁'' :=
          { toFun := fun c => ⟨π (hC1'_equiv c), ⟨hC1'_equiv c, (hC1'_equiv c).2, rfl⟩⟩
            map_one' := by ext; simp
            map_mul' := fun a b => by ext; simp }
        have hfs : Function.Surjective f := by
          rintro ⟨q, ⟨x, hx, rfl⟩⟩
          exact ⟨hC1'_equiv.symm ⟨x, hx⟩, by ext; simp [f]⟩
        have hcard := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hfs).toEquiv
        rw [← hcard, ← Subgroup.index_eq_card]
        exact Subgroup.index_dvd_card f.ker
      have hcop'' : Nat.Coprime (Nat.card N') (Nat.card C₁'') :=
        (hcop.coprime_dvd_left hN'_dvd).coprime_dvd_right hC1''_dvd
      -- Apply induction hypothesis in `M ⧸ S₂'`!
      obtain ⟨q, hqN', hconj''⟩ := ih (Nat.card C₁'') hC1''_lt N' C₁'' C₂'' hcomp1'' hcomp2'' hcop'' rfl
      obtain ⟨n₂, hn₂N, rfl⟩ := hqN'
      refine ⟨n₂.1 * n₁.1, N.mul_mem hn₂N n₁.2, ?_⟩
      have hconj_comp2 : (MulAut.conj (n₂.1 * n₁.1)).toMonoidHom =
          (MulAut.conj n₂.1).toMonoidHom.comp (MulAut.conj n₁.1).toMonoidHom := by
        ext y; simp [MulAut.conj_apply, mul_assoc]
      ext x
      rw [hconj_comp2, ← Subgroup.map_map]
      change x ∈ C₂ ↔ x ∈ C₁'.map (MulAut.conj n₂.1).toMonoidHom
      constructor
      · intro hxC2
        have hxM : x ∈ M := hC2_le_M hxC2
        have hqC2 : π ⟨x, hxM⟩ ∈ C₂'' := ⟨⟨x, hxM⟩, hxC2, rfl⟩
        rw [hconj''] at hqC2
        obtain ⟨y', hy'C1'', hy'eq⟩ := hqC2
        obtain ⟨y, hyC1', rfl⟩ := hy'C1''
        have hmem_S2 : (n₂ * y * n₂⁻¹)⁻¹ * ⟨x, hxM⟩ ∈ S₂' := by
          apply QuotientGroup.eq.mp
          change π (n₂ * y * n₂⁻¹) = π ⟨x, hxM⟩
          rw [map_mul, map_mul, map_inv]
          exact hy'eq
        have hprod : x = n₂.1 * (y.1 * (n₂.1⁻¹ * ((n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x) * n₂.1)) * n₂.1⁻¹ := by
          group
        -- Since `S₂' ≤ C₁'.subgroupOf M` and `n₂ ∈ M = normalizer S₂`, `n₂⁻¹ * s * n₂ ∈ S₂ ≤ C₁'`.
        have hs_in_S2 : (n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x ∈ S₂ := hmem_S2
        have hconj_s : n₂.1⁻¹ * ((n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x) * n₂.1 ∈ S₂ := by
          have hn2_inv : n₂.1⁻¹ ∈ M := M.inv_mem n₂.2
          have := (Subgroup.mem_normalizer_iff.mp hn2_inv ((n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x)).mp hs_in_S2
          simpa using this
        refine ⟨y.1 * (n₂.1⁻¹ * ((n₂.1 * y.1 * n₂.1⁻¹)⁻¹ * x) * n₂.1),
          C₁'.mul_mem hyC1' (hS2_le_C1' hconj_s), ?_⟩
        exact hprod.symm
      · rintro ⟨y, hyC1', rfl⟩
        have hyM : y ∈ M := hC1'_le_M hyC1'
        have hqC1 : π (n₂ * ⟨y, hyM⟩ * n₂⁻¹) ∈ C₂'' := by
          rw [hconj'']
          exact ⟨π ⟨y, hyM⟩, ⟨⟨y, hyM⟩, hyC1', rfl⟩, by simp [MulAut.conj_apply]⟩
        obtain ⟨z, hzC2, hz_eq⟩ := hqC1
        have hmem_S2 : z⁻¹ * (n₂ * ⟨y, hyM⟩ * n₂⁻¹) ∈ S₂' := QuotientGroup.eq.mp hz_eq
        have heq_x : (MulAut.conj n₂.1).toMonoidHom y = z.1 * (z.1⁻¹ * (n₂.1 * y * n₂.1⁻¹)) := by
          change n₂.1 * y * n₂.1⁻¹ = _; group
        rw [heq_x]
        exact C₂.mul_mem hzC2 (hS2_le_C2 hmem_S2)

/-- Centralizer of `{u, v}` inside `P ≤ X`. -/
def centralizerIn {X : Type*} [Group X] (P : Subgroup X) (u v : X) : Subgroup X :=
  P ⊓ Subgroup.centralizer ({u, v} : Set X)

/-- Finset of all ordered commuting pairs in a finite group `H`. -/
noncomputable def commPairFinset (H : Type*) [Group H] [Finite H] : Finset (H × H) :=
  letI := Fintype.ofFinite H
  letI := Classical.decEq H
  Finset.univ.filter (fun p : H × H => p.1 * p.2 = p.2 * p.1)

lemma mem_commPairFinset {H : Type*} [Group H] [Finite H] (p : H × H) :
    p ∈ commPairFinset H ↔ p.1 * p.2 = p.2 * p.1 := by
  unfold commPairFinset
  simp

lemma card_commPairFinset {H : Type*} [Group H] [Finite H] :
    (commPairFinset H).card = Nat.card H * classNum H := by
  rw [← commPairs_eq_card_mul_classNum]
  unfold commPairs
  classical
  have : Fintype H := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact
    { toFun := fun ⟨p, hp⟩ => ⟨p, (mem_commPairFinset p).mp hp⟩
      invFun := fun ⟨p, hp⟩ => ⟨p, (mem_commPairFinset p).mpr hp⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Conjugation action of `H ≤ X` on a normal subgroup `P ◁ X`. -/
def conjAction {X : Type*} [Group X] (P : Subgroup X) [P.Normal] (H : Subgroup X) :
    H →* MulAut P where
  toFun h := cf_conjAutNormal P h.1
  map_one' := conjAutNormal_one P
  map_mul' a b := conjAutNormal_mul P a.1 b.1

/-- **Section 3.2, Eq. (5)**: Class number formula for a coprime semidirect product `X = P ⋊ H`:
`|H| * k(X) = ∑_{(u, v) ∈ commPairs(H)} k(C_P(u, v))`. -/
theorem coprime_semidirect_classNum {X : Type*} [Group X] [Finite X]
    (P H : Subgroup X) [hP : P.Normal] (hcomp : IsComplement' P H)
    (hcop : Nat.Coprime (Nat.card P) (Nat.card H)) :
    Nat.card H * classNum X =
      ∑ p ∈ commPairFinset H, classNum (centralizerIn P p.1.1 p.2.1) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype P := Fintype.ofFinite P
  have : Fintype H := Fintype.ofFinite H
  have : Fintype (X ⧸ P) := Fintype.ofFinite (X ⧸ P)
  -- Helper: for commuting `u, v ∈ H`, count commuting pairs in `(P * u) × (P * v)`.
  have hfiber_uv : ∀ u v : H, u.1 * v.1 = v.1 * u.1 →
      fiberCommCount P (QuotientGroup.mk u.1) (QuotientGroup.mk v.1) =
        Nat.card P * classNum (centralizerIn P u.1 v.1) := by
    intro u v huv
    -- Step 1: `π`/`π'`-decomposition of elements in `P * u`.
    set m := Nat.card P
    set k := orderOf u.1
    have hk_dvd_H : k ∣ Nat.card H := by
      rw [show k = orderOf u from (Subgroup.orderOf_mk u.1 u.2).symm]
      exact _root_.orderOf_dvd_natCard u
    have hmk_cop : Nat.Coprime m k := hcop.coprime_dvd_right hk_dvd_H
    let a : ℤ := Nat.gcdA m k
    let b : ℤ := Nat.gcdB m k
    have hbez : (m : ℤ) * a + (k : ℤ) * b = 1 := by
      have h := Nat.gcd_eq_gcd_ab m k
      rw [hmk_cop.gcd_eq_one] at h
      exact h.symm
    -- Every `x ∈ X` projecting to `mk u.1` has `x ^ k ∈ P`, hence `x ^ (m * k) = 1`,
    -- and decomposes uniquely as `x = x_P * x_H` with `x_P ∈ P`, `x_H = p * u * p⁻¹` (`p ∈ P`),
    -- and `x_P * x_H = x_H * x_P`.
    have hxk_in_P : ∀ x : X, (QuotientGroup.mk x : X ⧸ P) = QuotientGroup.mk u.1 → x ^ k ∈ P := by
      intro x hx
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hx, ← QuotientGroup.mk_pow,
        pow_orderOf_eq_one, QuotientGroup.mk_one]
    have hxmk_one : ∀ x : X, (QuotientGroup.mk x : X ⧸ P) = QuotientGroup.mk u.1 →
        x ^ (m * k) = 1 := by
      intro x hx
      have hp_mem : x ^ k ∈ P := hxk_in_P x hx
      rw [mul_comm, pow_mul]
      have h1 : (⟨x ^ k, hp_mem⟩ : P) ^ m = 1 := by
        have : Fintype P := Fintype.ofFinite P
        rw [show m = Fintype.card P from Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      exact congrArg Subtype.val h1
    -- Define the `P`-conjugacy class `ConjU = { w : X // ∃ p : P, p.1 * u.1 * p.1⁻¹ = w }`.
    let ConjU := { w : X // ∃ p : P, p.1 * u.1 * p.1⁻¹ = w }
    let L : Subgroup X := P ⊓ Subgroup.centralizer ({u.1} : Set X)
    have hConjU_card : Nat.card ConjU * Nat.card L = Nat.card P := by
      let actP : MulAction P X :=
        { smul := fun p x => p.1 * x * p.1⁻¹
          one_smul := fun x => by change 1 * x * 1⁻¹ = x; group
          mul_smul := fun p q x => by change (p.1 * q.1) * x * (p.1 * q.1)⁻¹ =
            p.1 * (q.1 * x * q.1⁻¹) * p.1⁻¹; group }
      have : Fintype (@MulAction.orbit P X actP.toSMul u.1) := Fintype.ofFinite _
      have : Fintype (@MulAction.stabilizer P X _ actP u.1) := Fintype.ofFinite _
      have hst := @MulAction.card_orbit_mul_card_stabilizer_eq_card_group P X _ actP u.1 _ _ _
      have h1 : Nat.card ConjU = Fintype.card (@MulAction.orbit P X actP.toSMul u.1) := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_congr (Equiv.refl _)
      have h2 : Nat.card L = Fintype.card (@MulAction.stabilizer P X _ actP u.1) := by
        rw [Nat.card_eq_fintype_card]
        apply Fintype.card_congr
        exact
          { toFun := fun ⟨x, hxP, hxC⟩ => ⟨⟨x, hxP⟩, by
              change x * u.1 * x⁻¹ = u.1
              have hcomm : u.1 * x = x * u.1 :=
                Subgroup.mem_centralizer_iff.mp hxC u.1 (Set.mem_singleton _)
              rw [← hcomm]; group⟩
            invFun := fun ⟨⟨x, hxP⟩, hxS⟩ => ⟨x, hxP, by
              show x ∈ Subgroup.centralizer {u.1}
              rw [Subgroup.mem_centralizer_iff]
              intro z hz
              rw [Set.mem_singleton_iff.mp hz]
              have h1 : x * u.1 * x⁻¹ = u.1 := hxS
              calc u.1 * x = (x * u.1 * x⁻¹) * x := by rw [h1]
                _ = x * u.1 := by group⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, h2, Nat.card_eq_fintype_card]
      exact hst
    -- Every `x` over `mk u.1` has `x_H := x ^ ((m : ℤ) * a) ∈ ConjU` by `cyclic_complements_conjugate`!
    have hxH_mem : ∀ x : X, (QuotientGroup.mk x : X ⧸ P) = QuotientGroup.mk u.1 →
        ∃ p : P, p.1 * u.1 * p.1⁻¹ = x ^ ((m : ℤ) * a) := by
      intro x hx
      let w := x ^ ((m : ℤ) * a)
      have hw_mk : (QuotientGroup.mk w : X ⧸ P) = QuotientGroup.mk u.1 := by
        change QuotientGroup.mk (x ^ ((m : ℤ) * a)) = QuotientGroup.mk u.1
        rw [QuotientGroup.mk_zpow, hx, ← QuotientGroup.mk_zpow]
        have h1 : (m : ℤ) * a = 1 - (k : ℤ) * b := by omega
        rw [h1, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow,
          inv_one, mul_one]
      have hw_pow : w ^ k = 1 := by
        change (x ^ ((m : ℤ) * a)) ^ k = 1
        rw [← zpow_natCast, ← zpow_mul]
        have h1 : (m : ℤ) * a * (k : ℤ) = ((m * k : ℕ) : ℤ) * a := by push_cast; ring
        rw [h1, zpow_mul, zpow_natCast, hxmk_one x hx, one_zpow]
      have hw_ord : orderOf w = k := by
        apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hw_pow)
        -- `mk w = mk u.1` has order `k` in `X ⧸ P` since `H ≃* X ⧸ P`.
        have hmk_ord : orderOf (QuotientGroup.mk w : X ⧸ P) = k := by
          rw [hw_mk]
          have hinj : Function.Injective (fun h : H => (QuotientGroup.mk h.1 : X ⧸ P)) :=
            hcomp.symm.QuotientMulEquiv.symm.injective
          have h1 : orderOf ((QuotientGroup.mk' P).comp H.subtype u) = orderOf u :=
            orderOf_injective _ hinj u
          rw [Subgroup.orderOf_mk] at h1
          exact h1
        rw [← hmk_ord]
        exact orderOf_map_dvd (QuotientGroup.mk' P) w
      -- Apply `cyclic_complements_conjugate` in `M := P ⊔ Subgroup.zpowers u.1`!
      let M : Subgroup X := P ⊔ Subgroup.zpowers u.1
      have hw_in_M : w ∈ M := by
        have hmem : u.1⁻¹ * w ∈ P := QuotientGroup.eq.mp hw_mk.symm
        have h1 : w = u.1 * (u.1⁻¹ * w) := by group
        rw [h1]
        exact M.mul_mem (Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1))
          (Subgroup.mem_sup_left hmem)
      let P_M : Subgroup M := P.subgroupOf M
      have : P_M.Normal := Subgroup.normal_subgroupOf
      let C₁ : Subgroup M := (Subgroup.zpowers u.1).subgroupOf M
      let C₂ : Subgroup M := (Subgroup.zpowers w).subgroupOf M
      have hP_M_card : Nat.card P_M = m := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
            invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.mem_sup_left hz⟩, hz⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hC1_card : Nat.card C₁ = k := by
        have : Nat.card C₁ = Nat.card (Subgroup.zpowers u.1) := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
              invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.mem_sup_right hz⟩, hz⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [this, Nat.card_zpowers]
      have hC2_card : Nat.card C₂ = k := by
        have : Nat.card C₂ = Nat.card (Subgroup.zpowers w) := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
              invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.zpowers_le.mpr hw_in_M hz⟩, hz⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [this, Nat.card_zpowers, hw_ord]
      have hC1_cyc : IsCyclic C₁ := by
        refine ⟨⟨⟨⟨u.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1)⟩,
          Subgroup.mem_zpowers u.1⟩, fun ⟨⟨z, _⟩, hz⟩ => ?_⟩⟩
        obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
        exact ⟨t, Subtype.ext (Subtype.ext rfl)⟩
      have hcomp1 : IsComplement' P_M C₁ := by
        apply isComplement'_of_normal_inf_sup
        · rw [eq_bot_iff]
          rintro ⟨z, _⟩ ⟨hzP, hzU⟩
          have hzH : z ∈ H := (Subgroup.zpowers_le.mpr u.2) hzU
          have hzbot : z ∈ P ⊓ H := ⟨hzP, hzH⟩
          rw [hcomp.disjoint.eq_bot, Subgroup.mem_bot] at hzbot
          exact Subgroup.mem_bot.mpr (Subtype.ext hzbot)
        · rw [eq_top_iff]
          rintro ⟨z, hzM⟩ _
          have hzM' : z ∈ (P ⊔ Subgroup.zpowers u.1 : Subgroup X) := hzM
          rw [← SetLike.mem_coe, Subgroup.normal_mul P (Subgroup.zpowers u.1)] at hzM'
          obtain ⟨p, hp, q, hq, rfl⟩ := hzM'
          have : (⟨p * q, _⟩ : M) = ⟨p, Subgroup.mem_sup_left hp⟩ * ⟨q, Subgroup.mem_sup_right hq⟩ := rfl
          rw [this]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hp) (Subgroup.mem_sup_right hq)
      have hcomp2 : IsComplement' P_M C₂ := by
        have hMcard : Nat.card M = m * k := by
          rw [← hcomp1.card_mul_card, hP_M_card, hC1_card]
        apply Subgroup.isComplement'_of_coprime
        · rw [hP_M_card, hC2_card, hMcard]
        · rw [hP_M_card, hC2_card]; exact hmk_cop
      have hcop_M : Nat.Coprime (Nat.card P_M) (Nat.card C₁) := by
        rw [hP_M_card, hC1_card]; exact hmk_cop
      obtain ⟨⟨p, hpM⟩, hp, hconj⟩ := cyclic_complements_conjugate P_M C₁ C₂ hcomp1 hcomp2 hcop_M
      -- `p * u.1 * p⁻¹ ∈ zpowers w` and maps to `mk u.1 = mk w` in `X ⧸ P`, so `p * u.1 * p⁻¹ = w`!
      have hpu_in_C2 : (⟨p * u.1 * p⁻¹, M.mul_mem (M.mul_mem (Subgroup.mem_sup_left hp)
          (Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1))) (M.inv_mem (Subgroup.mem_sup_left hp))⟩ : M) ∈ C₂ := by
        rw [hconj]
        exact ⟨⟨u.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1)⟩, Subgroup.mem_zpowers u.1,
          Subtype.ext rfl⟩
      have hdiff_in_P : w⁻¹ * (p * u.1 * p⁻¹) ∈ P := by
        apply QuotientGroup.eq.mp
        rw [hw_mk, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
          (QuotientGroup.eq_one_iff p).mpr hp]
        group
      have hdiff_in_C2 : (⟨w⁻¹ * (p * u.1 * p⁻¹), M.mul_mem (M.inv_mem hw_in_M)
          (M.mul_mem (M.mul_mem (Subgroup.mem_sup_left hp)
            (Subgroup.mem_sup_right (Subgroup.mem_zpowers u.1)))
            (M.inv_mem (Subgroup.mem_sup_left hp)))⟩ : M) ∈ P_M ⊓ C₂ :=
        ⟨hdiff_in_P, C₂.mul_mem (C₂.inv_mem (show (⟨w, hw_in_M⟩ : M) ∈ C₂ from Subgroup.mem_zpowers w)) hpu_in_C2⟩
      rw [hcomp2.disjoint.eq_bot, Subgroup.mem_bot] at hdiff_in_C2
      have hval : w⁻¹ * (p * u.1 * p⁻¹) = 1 := congrArg (fun z : M => z.1) hdiff_in_C2
      exact ⟨⟨p, hp⟩, by calc p * u.1 * p⁻¹ = w * (w⁻¹ * (p * u.1 * p⁻¹)) := by group
        _ = w * 1 := by rw [hval]
        _ = w := mul_one w⟩
    -- Step 2: Partition the fiber over `(mk u.1, mk v.1)` by `w = x ^ (m * a) ∈ ConjU`.
    let Fib := { q : X × X // (QuotientGroup.mk q.1 : X ⧸ P) = QuotientGroup.mk u.1 ∧
      (QuotientGroup.mk q.2 : X ⧸ P) = QuotientGroup.mk v.1 ∧ q.1 * q.2 = q.2 * q.1 }
    let projW : Fib → ConjU := fun q => ⟨q.1.1 ^ ((m : ℤ) * a), hxH_mem q.1.1 q.2.1⟩
    -- Each fiber of `projW` over `w = p * u * p⁻¹` bijects with the fiber over `u` (via conjugation by `p⁻¹`),
    -- and the fiber over `u` has size `|L| * classNum (centralizerIn P u.1 v.1)`!
    have hfib_u : Fintype.card { q : Fib // (projW q).1 = u.1 } =
        Nat.card L * classNum (centralizerIn P u.1 v.1) := by
      -- Elements in `{ q : Fib // (projW q).1 = u.1 }` are `(y * u, z * v)` with `y, z ∈ L` and
      -- `y * (z * v) = (z * v) * y`!
      have hv_norm_L : ∀ z : X, z ∈ L → v.1 * z * v.1⁻¹ ∈ L := by
        rintro z ⟨hzP, hzC⟩
        refine ⟨hP.conj_mem z hzP v.1, ?_⟩
        show v.1 * z * v.1⁻¹ ∈ Subgroup.centralizer {u.1}
        rw [Subgroup.mem_centralizer_iff]
        intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        have hzu : u.1 * z = z * u.1 := Subgroup.mem_centralizer_iff.mp hzC u.1 (Set.mem_singleton _)
        calc u.1 * (v.1 * z * v.1⁻¹) = (u.1 * v.1) * z * v.1⁻¹ := by group
          _ = (v.1 * u.1) * z * v.1⁻¹ := by rw [huv]
          _ = v.1 * (u.1 * z) * v.1⁻¹ := by group
          _ = v.1 * (z * u.1) * v.1⁻¹ := by rw [hzu]
          _ = v.1 * z * (u.1 * v.1⁻¹) := by group
          _ = v.1 * z * (v.1⁻¹ * u.1) := by
            have h1 : u.1 * v.1⁻¹ = v.1⁻¹ * u.1 := by
              calc u.1 * v.1⁻¹ = v.1⁻¹ * (v.1 * u.1) * v.1⁻¹ := by group
                _ = v.1⁻¹ * (u.1 * v.1) * v.1⁻¹ := by rw [← huv]
                _ = v.1⁻¹ * u.1 := by group
            rw [h1]
          _ = v.1 * z * v.1⁻¹ * u.1 := by group
      -- Consider the subgroup `LV := L ⊔ Subgroup.zpowers v.1`, where `L` is normal in `LV`!
      let LV : Subgroup X := L ⊔ Subgroup.zpowers v.1
      let L_sub : Subgroup LV := L.subgroupOf LV
      have hL_norm : L_sub.Normal := by
        constructor
        rintro ⟨a, haLV⟩ haL ⟨g, hgLV⟩
        change g * a * g⁻¹ ∈ L
        have hLV_le : LV ≤ Subgroup.normalizer L := by
          apply sup_le Subgroup.le_normalizer
          rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
          intro z
          constructor
          · exact hv_norm_L z
          · intro h1
            have hv_pow : ∀ n : ℕ, ∀ w ∈ L, v.1 ^ n * w * (v.1 ^ n)⁻¹ ∈ L := by
              intro n
              induction n with
              | zero => intro w hw; simpa using hw
              | succ n ih =>
                intro w hw
                rw [pow_succ']
                have := hv_norm_L _ (ih w hw)
                simpa [mul_assoc] using this
            have hord : 0 < orderOf v.1 := orderOf_pos v.1
            have h2 := hv_pow (orderOf v.1 - 1) (v.1 * z * v.1⁻¹) h1
            have h3 : v.1 ^ (orderOf v.1 - 1) * (v.1 * z * v.1⁻¹) * (v.1 ^ (orderOf v.1 - 1))⁻¹ = z := by
              have hpow1 : v.1 ^ (orderOf v.1 - 1) * v.1 = 1 := by
                rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
              calc v.1 ^ (orderOf v.1 - 1) * (v.1 * z * v.1⁻¹) * (v.1 ^ (orderOf v.1 - 1))⁻¹
                  = (v.1 ^ (orderOf v.1 - 1) * v.1) * z * (v.1 ^ (orderOf v.1 - 1) * v.1)⁻¹ := by group
                _ = 1 * z * 1⁻¹ := by rw [hpow1]
                _ = z := by group
            rwa [h3] at h2
        exact (Subgroup.mem_normalizer_iff.mp (hLV_le hgLV) a).mp haL
      let v_LV : LV := ⟨v.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers v.1)⟩
      -- Bijection between `{ q : Fib // (projW q).1 = u.1 }` and the fiber over `(mk v_LV, 1)` in `LV ⧸ L_sub`!
      have heq_fib : { q : Fib // (projW q).1 = u.1 } ≃
          { p : LV × LV // (QuotientGroup.mk p.1 : LV ⧸ L_sub) = QuotientGroup.mk v_LV ∧
            (QuotientGroup.mk p.2 : LV ⧸ L_sub) = 1 ∧ p.1 * p.2 = p.2 * p.1 } :=
        { toFun := fun ⟨⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩, hproj⟩ =>
            -- `x₁ = y * u` with `y = x₁ ^ (k * b) ∈ L`, and `x₂ ∈ L * v` since `u` commutes with `x₂`!
            let y := x₁ ^ ((k : ℤ) * b)
            have hx1_eq : y * u.1 = x₁ := by
              have h1 : x₁ ^ ((k : ℤ) * b) * x₁ ^ ((m : ℤ) * a) = x₁ := by
                rw [← zpow_add, add_comm, hbez, zpow_one]
              rw [← hproj]; exact h1
            have hyP : y ∈ P := by
              have h1 : x₁ ^ k ∈ P := hxk_in_P x₁ hx1
              change x₁ ^ ((k : ℤ) * b) ∈ P
              rw [zpow_mul, zpow_natCast]
              exact P.zpow_mem h1 b
            have hy_comm_u : u.1 * y = y * u.1 := by
              rw [← hproj]
              change x₁ ^ ((m : ℤ) * a) * x₁ ^ ((k : ℤ) * b) =
                x₁ ^ ((k : ℤ) * b) * x₁ ^ ((m : ℤ) * a)
              rw [← zpow_add, ← zpow_add, add_comm]
            have hyL : y ∈ L := ⟨hyP, by
              show y ∈ Subgroup.centralizer {u.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hy_comm_u⟩
            have hx2_comm_u : u.1 * x₂ = x₂ * u.1 := by
              rw [← hproj]
              have hc : Commute x₁ x₂ := hcomm
              exact (hc.zpow_left ((m : ℤ) * a)).eq
            have hzP : x₂ * v.1⁻¹ ∈ P := by
              have h1 : v.1⁻¹ * x₂ ∈ P := QuotientGroup.eq.mp hx2.symm
              simpa [mul_assoc] using hP.conj_mem _ h1 v.1
            have hz_comm_u : u.1 * (x₂ * v.1⁻¹) = (x₂ * v.1⁻¹) * u.1 := by
              calc u.1 * (x₂ * v.1⁻¹) = (u.1 * x₂) * v.1⁻¹ := by group
                _ = (x₂ * u.1) * v.1⁻¹ := by rw [hx2_comm_u]
                _ = x₂ * v.1⁻¹ * (v.1 * u.1) * v.1⁻¹ := by group
                _ = x₂ * v.1⁻¹ * (u.1 * v.1) * v.1⁻¹ := by rw [← huv]
                _ = x₂ * v.1⁻¹ * u.1 := by group
            have hzL : x₂ * v.1⁻¹ ∈ L := ⟨hzP, by
              show x₂ * v.1⁻¹ ∈ Subgroup.centralizer {u.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hz_comm_u⟩
            have hx2_LV : x₂ ∈ LV := by
              have : x₂ = (x₂ * v.1⁻¹) * v.1 := by group
              rw [this]
              exact LV.mul_mem (Subgroup.mem_sup_left hzL)
                (Subgroup.mem_sup_right (Subgroup.mem_zpowers v.1))
            have hy_comm_x2 : x₂ * y = y * x₂ := by
              have hc : Commute x₁ x₂ := hcomm
              exact (hc.zpow_left ((k : ℤ) * b)).symm.eq
            ⟨(⟨x₂, hx2_LV⟩, ⟨y, Subgroup.mem_sup_left hyL⟩), by
              apply QuotientGroup.eq.mpr
              change x₂⁻¹ * v.1 ∈ L
              have h1 : x₂⁻¹ * v.1 = (v.1⁻¹ * (x₂ * v.1⁻¹) * v.1)⁻¹ := by group
              rw [h1]
              apply L.inv_mem
              have hconj := hL_norm.conj_mem ⟨x₂ * v.1⁻¹, Subgroup.mem_sup_left hzL⟩ hzL v_LV⁻¹
              change v.1⁻¹ * (x₂ * v.1⁻¹) * (v.1⁻¹)⁻¹ ∈ L at hconj
              rwa [inv_inv] at hconj,
              (QuotientGroup.eq_one_iff _).mpr hyL,
              Subtype.ext hy_comm_x2⟩
          invFun := fun ⟨⟨x₂, y⟩, hx2_q, hy_q, hcomm_yx⟩ =>
            have hyL : y.1 ∈ L := (QuotientGroup.eq_one_iff y).mp hy_q
            have hyP : y.1 ∈ P := hyL.1
            have hy_comm_u : u.1 * y.1 = y.1 * u.1 :=
              Subgroup.mem_centralizer_iff.mp hyL.2 u.1 (Set.mem_singleton _)
            have hvx2_L : v.1⁻¹ * x₂.1 ∈ L := by
              have h1 : v_LV⁻¹ * x₂ ∈ L_sub := QuotientGroup.eq.mp hx2_q.symm
              exact h1
            have hx2_comm_u : u.1 * x₂.1 = x₂.1 * u.1 := by
              have h1 : u.1 * (v.1⁻¹ * x₂.1) = (v.1⁻¹ * x₂.1) * u.1 :=
                Subgroup.mem_centralizer_iff.mp hvx2_L.2 u.1 (Set.mem_singleton _)
              calc u.1 * x₂.1 = u.1 * v.1 * (v.1⁻¹ * x₂.1) := by group
                _ = v.1 * u.1 * (v.1⁻¹ * x₂.1) := by rw [huv]
                _ = v.1 * (u.1 * (v.1⁻¹ * x₂.1)) := by group
                _ = v.1 * ((v.1⁻¹ * x₂.1) * u.1) := by rw [h1]
                _ = x₂.1 * u.1 := by group
            ⟨⟨(y.1 * u.1, x₂.1), by
                rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y.1).mpr hyP, one_mul],
                QuotientGroup.eq.mpr hvx2_L.1 |>.symm, by
                have hcy : x₂.1 * y.1 = y.1 * x₂.1 := congrArg Subtype.val hcomm_yx
                calc y.1 * u.1 * x₂.1 = y.1 * (u.1 * x₂.1) := by group
                  _ = y.1 * (x₂.1 * u.1) := by rw [hx2_comm_u]
                  _ = (y.1 * x₂.1) * u.1 := by group
                  _ = (x₂.1 * y.1) * u.1 := by rw [← hcy]
                  _ = x₂.1 * (y.1 * u.1) := by group⟩, by
              change (y.1 * u.1) ^ ((m : ℤ) * a) = u.1
              have hc : Commute y.1 u.1 := hy_comm_u.symm
              rw [hc.mul_zpow, zpow_mul, zpow_natCast]
              have hym : y.1 ^ m = 1 := by
                have : Fintype P := Fintype.ofFinite P
                have h1 : (⟨y.1, hyP⟩ : P) ^ m = 1 := by
                  rw [show m = Fintype.card P from Nat.card_eq_fintype_card]
                  exact pow_card_eq_one
                exact congrArg Subtype.val h1
              rw [hym, one_zpow, one_mul]
              have h1 : (m : ℤ) * a = 1 - (k : ℤ) * b := by omega
              rw [h1, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
                one_zpow, inv_one, mul_one]⟩
          left_inv := fun ⟨⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩, hproj⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext
            · change x₁ ^ ((k : ℤ) * b) * u.1 = x₁
              rw [← hproj, ← zpow_add, add_comm, hbez, zpow_one]
            · rfl
          right_inv := fun ⟨⟨x₂, y⟩, hx2_q, hy_q, hcomm_yx⟩ => by
            apply Subtype.ext; apply Prod.ext
            · rfl
            · apply Subtype.ext
              have hyL : y.1 ∈ L := (QuotientGroup.eq_one_iff y).mp hy_q
              have hy_comm_u : u.1 * y.1 = y.1 * u.1 :=
                Subgroup.mem_centralizer_iff.mp hyL.2 u.1 (Set.mem_singleton _)
              change (y.1 * u.1) ^ ((k : ℤ) * b) = y.1
              have hc : Commute y.1 u.1 := hy_comm_u.symm
              rw [hc.mul_zpow, zpow_mul u.1 (k : ℤ) b, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
              have h1 : (k : ℤ) * b = 1 - (m : ℤ) * a := by omega
              have hym : y.1 ^ m = 1 := by
                have : Fintype P := Fintype.ofFinite P
                have h2 : (⟨y.1, hyL.1⟩ : P) ^ m = 1 := by
                  rw [show m = Fintype.card P from Nat.card_eq_fintype_card]
                  exact pow_card_eq_one
                exact congrArg Subtype.val h2
              rw [h1, zpow_sub, zpow_one, zpow_mul, zpow_natCast, hym, one_zpow, inv_one, mul_one] }
      rw [← Nat.card_eq_fintype_card, Nat.card_congr heq_fib]
      change fiberCommCount L_sub (QuotientGroup.mk v_LV) 1 = _
      rw [fiberCommCount_one_right L_sub (QuotientGroup.mk v_LV)]
      have hL_card : Nat.card L_sub = Nat.card L := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
            invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.mem_sup_left hz⟩, hz⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hL_card]
      congr 1
      -- Apply `coprime_fixed_classes_eq_classNum_fixedSubgroup` to `C := Subgroup.zpowers v_LV` on `L_sub`!
      let Cv : Subgroup LV := Subgroup.zpowers v_LV
      have hCv_cyc : IsCyclic Cv := isCyclic_zpowers v_LV
      have hCv_dvd_H : Nat.card Cv ∣ Nat.card H := by
        rw [Nat.card_zpowers]
        have hord_eq : orderOf v_LV = orderOf v := by
          rw [Subgroup.orderOf_mk, Subgroup.orderOf_mk]
        rw [hord_eq]
        exact _root_.orderOf_dvd_natCard v
      have hL_dvd_P : Nat.card L_sub ∣ Nat.card P := by
        rw [hL_card]
        have hcard_eq : Nat.card L = Nat.card (L.subgroupOf P) := by
          apply Nat.card_congr
          exact
            { toFun := fun ⟨z, hz⟩ => ⟨⟨z, hz.1⟩, hz⟩
              invFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcard_eq]
        exact Subgroup.card_subgroup_dvd_card _
      have hcop_Cv : Nat.Coprime (Nat.card Cv) (Nat.card L_sub) :=
        (hcop.symm.coprime_dvd_left hCv_dvd_H).coprime_dvd_right hL_dvd_P
      let φv : Cv →* MulAut L_sub :=
        { toFun := fun c => cf_conjAutNormal L_sub c.1
          map_one' := conjAutNormal_one L_sub
          map_mul' := fun x y => conjAutNormal_mul L_sub x.1 y.1 }
      have hfix_bij : Nat.card { c : ConjClasses L_sub // conjClassAct L_sub (QuotientGroup.mk v_LV) c = c } =
          Nat.card { cl : ConjClasses L_sub // ∀ c : Cv, ConjClasses.map (φv c).toMonoidHom cl = cl } := by
        apply Nat.card_congr
        refine
          { toFun := fun ⟨cl, hcl⟩ => ⟨cl, fun ⟨c, hc⟩ => ?_⟩
            invFun := fun ⟨cl, hcl⟩ => ⟨cl, hcl ⟨v_LV, Subgroup.mem_zpowers v_LV⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
        have h1 : conjClassAct L_sub (QuotientGroup.mk v_LV) cl = cl := hcl
        have hinv : conjClassAct L_sub (QuotientGroup.mk v_LV)⁻¹ cl = cl := by
          have := congrArg (conjClassAct L_sub (QuotientGroup.mk v_LV)⁻¹) h1
          rw [← conjClassAct_mul, inv_mul_cancel, conjClassAct_one] at this
          exact this.symm
        change conjClassAct L_sub (QuotientGroup.mk (v_LV ^ t)) cl = cl
        rw [QuotientGroup.mk_zpow]
        clear hc
        induction t with
        | zero => rw [zpow_zero, conjClassAct_one]
        | succ n ih => rw [zpow_add_one, conjClassAct_mul, h1, ih]
        | pred n ih => rw [zpow_sub_one, conjClassAct_mul, hinv, ih]
      rw [hfix_bij, coprime_fixed_classes_eq_classNum_fixedSubgroup hcop_Cv φv]
      apply classNum_congr
      exact
        { toFun := fun ⟨⟨⟨z, _⟩, hzL⟩, hzfix⟩ => ⟨z, hzL.1, by
            show z ∈ Subgroup.centralizer {u.1, v.1}
            rw [Subgroup.mem_centralizer_iff]
            intro t ht
            rcases ht with rfl | rfl
            · exact Subgroup.mem_centralizer_iff.mp hzL.2 u.1 (Set.mem_singleton _)
            · have h1 := congrArg (fun a : L_sub => a.1.1) (hzfix ⟨v_LV, Subgroup.mem_zpowers v_LV⟩)
              change v.1 * z * v.1⁻¹ = z at h1
              calc v.1 * z = (v.1 * z * v.1⁻¹) * v.1 := by group
                _ = z * v.1 := by rw [h1]⟩
          invFun := fun ⟨z, hzP, hzC⟩ =>
            have hzu : u.1 * z = z * u.1 := Subgroup.mem_centralizer_iff.mp hzC u.1 (Or.inl rfl)
            have hzv : v.1 * z = z * v.1 := Subgroup.mem_centralizer_iff.mp hzC v.1 (Or.inr rfl)
            have hzL : z ∈ L := ⟨hzP, by
              show z ∈ Subgroup.centralizer {u.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hzu⟩
            ⟨⟨⟨z, Subgroup.mem_sup_left hzL⟩, hzL⟩, fun ⟨c, hc⟩ => by
              obtain ⟨t, rfl⟩ := Subgroup.mem_zpowers_iff.mp hc
              apply Subtype.ext; apply Subtype.ext
              change v.1 ^ t * z * (v.1 ^ t)⁻¹ = z
              have hcomm_t : Commute (v.1 ^ t) z := (show Commute v.1 z from hzv).zpow_left t
              rw [hcomm_t.eq]; group⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
    -- Step 3: Every fiber of `projW` over `w ∈ ConjU` has the SAME size as the fiber over `u.1`.
    have hfib_w : ∀ w : ConjU,
        Fintype.card { q : Fib // projW q = w } = Fintype.card { q : Fib // (projW q).1 = u.1 } := by
      intro w
      obtain ⟨p, hp⟩ := w.2
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩, hpw⟩ =>
            ⟨⟨(p.1⁻¹ * x₁ * p.1, p.1⁻¹ * x₂ * p.1), by
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  (QuotientGroup.eq_one_iff p.1).mpr p.2, inv_one, one_mul, mul_one, hx1],
                by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  (QuotientGroup.eq_one_iff p.1).mpr p.2, inv_one, one_mul, mul_one, hx2],
                by calc p.1⁻¹ * x₁ * p.1 * (p.1⁻¹ * x₂ * p.1) = p.1⁻¹ * (x₁ * x₂) * p.1 := by group
                  _ = p.1⁻¹ * (x₂ * x₁) * p.1 := by rw [hcomm]
                  _ = p.1⁻¹ * x₂ * p.1 * (p.1⁻¹ * x₁ * p.1) := by group⟩, by
              change (p.1⁻¹ * x₁ * p.1) ^ ((m : ℤ) * a) = u.1
              have h1 : (p.1⁻¹ * x₁ * p.1) ^ ((m : ℤ) * a) =
                  p.1⁻¹ * x₁ ^ ((m : ℤ) * a) * p.1 := by
                have := (map_zpow (MulAut.conj p.1⁻¹) x₁ ((m : ℤ) * a)).symm
                simpa [MulAut.conj_apply] using this
              have hpw' : x₁ ^ ((m : ℤ) * a) = w.1 := congrArg Subtype.val hpw
              rw [h1, hpw', ← hp]
              group⟩
          invFun := fun ⟨⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩, hpu⟩ =>
            ⟨⟨(p.1 * x₁ * p.1⁻¹, p.1 * x₂ * p.1⁻¹), by
                rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  (QuotientGroup.eq_one_iff p.1).mpr p.2, inv_one, one_mul, mul_one, hx1],
                by rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
                  (QuotientGroup.eq_one_iff p.1).mpr p.2, inv_one, one_mul, mul_one, hx2],
                by calc p.1 * x₁ * p.1⁻¹ * (p.1 * x₂ * p.1⁻¹) = p.1 * (x₁ * x₂) * p.1⁻¹ := by group
                  _ = p.1 * (x₂ * x₁) * p.1⁻¹ := by rw [hcomm]
                  _ = p.1 * x₂ * p.1⁻¹ * (p.1 * x₁ * p.1⁻¹) := by group⟩, by
              apply Subtype.ext
              change (p.1 * x₁ * p.1⁻¹) ^ ((m : ℤ) * a) = w.1
              have h1 : (p.1 * x₁ * p.1⁻¹) ^ ((m : ℤ) * a) =
                  p.1 * x₁ ^ ((m : ℤ) * a) * p.1⁻¹ := by
                have := (map_zpow (MulAut.conj p.1) x₁ ((m : ℤ) * a)).symm
                simp only [MulAut.conj_apply] at this
                exact this
              have hpu' : x₁ ^ ((m : ℤ) * a) = u.1 := hpu
              rw [h1, hpu', hp]⟩
          left_inv := fun ⟨⟨⟨x₁, x₂⟩, _⟩, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp only <;> group
          right_inv := fun ⟨⟨⟨x₁, x₂⟩, _⟩, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Prod.ext <;> dsimp only <;> group }
    -- Sum over `w : ConjU`!
    unfold fiberCommCount
    rw [Nat.card_eq_fintype_card]
    calc Fintype.card Fib
        = ∑ w : ConjU, Fintype.card { q : Fib // projW q = w } := by
          rw [← Fintype.card_sigma]
          exact Fintype.card_congr (Equiv.sigmaFiberEquiv projW).symm
      _ = ∑ _w : ConjU, Fintype.card { q : Fib // (projW q).1 = u.1 } :=
          Finset.sum_congr rfl (fun w _ => hfib_w w)
      _ = Nat.card ConjU * (Nat.card L * classNum (centralizerIn P u.1 v.1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hfib_u, ← Nat.card_eq_fintype_card]
      _ = (Nat.card ConjU * Nat.card L) * classNum (centralizerIn P u.1 v.1) := by ring
      _ = Nat.card P * classNum (centralizerIn P u.1 v.1) := by rw [hConjU_card]
  -- Now sum `fiberCommCount P` over all `(u, v) ∈ H × H` (non-commuting pairs contribute 0!).
  have hzero_noncomm : ∀ u v : H, u.1 * v.1 ≠ v.1 * u.1 →
      fiberCommCount P (QuotientGroup.mk u.1) (QuotientGroup.mk v.1) = 0 := by
    intro u v hne
    unfold fiberCommCount
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero_iff]
    refine ⟨fun ⟨⟨x₁, x₂⟩, hx1, hx2, hcomm⟩ => hne ?_⟩
    have hq : (QuotientGroup.mk (u.1 * v.1) : X ⧸ P) = QuotientGroup.mk (v.1 * u.1) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, ← hx1, ← hx2,
        ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hcomm]
    have hinj := hcomp.symm.QuotientMulEquiv.symm.injective
    have heq : u * v = v * u := hinj hq
    exact congrArg Subtype.val heq
  -- Total commuting pairs in `X`:
  have htotal : commPairs X = ∑ p : H × H,
      fiberCommCount P (QuotientGroup.mk p.1.1) (QuotientGroup.mk p.2.1) := by
    let φ : { p : X × X // p.1 * p.2 = p.2 * p.1 } → (X ⧸ P) × (X ⧸ P) :=
      fun p => (QuotientGroup.mk p.1.1, QuotientGroup.mk p.1.2)
    have h1 : commPairs X = ∑ q : (X ⧸ P) × (X ⧸ P), fiberCommCount P q.1 q.2 := by
      unfold commPairs fiberCommCount
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card { p : X × X // p.1 * p.2 = p.2 * p.1 }
          = ∑ q : (X ⧸ P) × (X ⧸ P), Fintype.card { p // φ p = q } := by
            rw [← Fintype.card_sigma]
            exact Fintype.card_congr (Equiv.sigmaFiberEquiv φ).symm
        _ = ∑ q : (X ⧸ P) × (X ⧸ P), Nat.card { p : X × X // QuotientGroup.mk p.1 = q.1 ∧
            QuotientGroup.mk p.2 = q.2 ∧ p.1 * p.2 = p.2 * p.1 } := by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Nat.card_eq_fintype_card]
            apply Fintype.card_congr
            exact
              { toFun := fun ⟨⟨p, hp⟩, hφ⟩ =>
                  ⟨p, congrArg Prod.fst hφ, congrArg Prod.snd hφ, hp⟩
                invFun := fun ⟨p, h1, h2, hp⟩ => ⟨⟨p, hp⟩, Prod.ext h1 h2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
    rw [h1]
    let eH : H ≃ (X ⧸ P) := hcomp.symm.QuotientMulEquiv.symm.toEquiv
    exact (Fintype.sum_equiv (Equiv.prodCongr eH eH) _ _ (fun _ => rfl)).symm
  have hsum_comm : ∑ p : H × H, fiberCommCount P (QuotientGroup.mk p.1.1) (QuotientGroup.mk p.2.1) =
      Nat.card P * ∑ p ∈ commPairFinset H, classNum (centralizerIn P p.1.1 p.2.1) := by
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : H × H => p.1 * p.2 = p.2 * p.1)]
    have hzero : ∑ p ∈ Finset.univ.filter (fun p : H × H => ¬ p.1 * p.2 = p.2 * p.1),
        fiberCommCount P (QuotientGroup.mk p.1.1) (QuotientGroup.mk p.2.1) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      have hne : p.1 * p.2 ≠ p.2 * p.1 := (Finset.mem_filter.mp hp).2
      exact hzero_noncomm p.1 p.2 (fun h => hne (Subtype.ext h))
    rw [hzero, add_zero]
    have hfilt : Finset.univ.filter (fun p : H × H => p.1 * p.2 = p.2 * p.1) = commPairFinset H := by
      ext p; simp [mem_commPairFinset]
    rw [hfilt]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    exact hfiber_uv p.1 p.2 (congrArg Subtype.val ((mem_commPairFinset p).mp hp))
  rw [hsum_comm, commPairs_eq_card_mul_classNum, ← hcomp.card_mul_card, mul_assoc] at htotal
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P)) htotal

/-- **Section 3.2, Eq. (6)**: Coprime semidirect product `X = P ⋊ H` when the conjugation
action of `H` on `P` has image of prime order `r` and kernel `K ◁ H`. -/
theorem coprime_semidirect_prime_image {X : Type*} [Group X] [Finite X]
    (P H : Subgroup X) [hP : P.Normal] (hcomp : IsComplement' P H)
    (hcop : Nat.Coprime (Nat.card P) (Nat.card H))
    {r : ℕ} (hr : r.Prime) (hidx : (conjAction P H).ker.index = r) :
    let K := (conjAction P H).ker
    let f := classNum (P ⊓ Subgroup.centralizer (H : Set X) : Subgroup X)
    f ≤ classNum P ∧
    r ∣ classNum P - f ∧
    r * classNum X = r * f * classNum H + (classNum P - f) * classNum K ∧
    classNum X = f * classNum H + (classNum P - f) / r * classNum K := by
  classical
  intro K f
  have : Fact r.Prime := ⟨hr⟩
  have h5 := coprime_semidirect_classNum P H hcomp hcop
  have hQcard : Nat.card (H ⧸ K) = r := by rwa [← Subgroup.index_eq_card]
  have hQcyc : IsCyclic (H ⧸ K) := isCyclic_of_prime_card hQcard
  -- `f ≤ classNum P` and `r ∣ classNum P - f` from `H ⧸ K` acting on `P` via coprime fixed-class bijection.
  let ψ : (H ⧸ K) →* MulAut P := QuotientGroup.lift K (conjAction P H) (fun _ h => h)
  have hcopQ : Nat.Coprime (Nat.card (H ⧸ K)) (Nat.card P) :=
    (hcop.symm.coprime_dvd_left (Subgroup.card_quotient_dvd_card K))
  have hf_eq_fixed : f = Nat.card { cl : ConjClasses P //
      ∀ q : H ⧸ K, ConjClasses.map (ψ q).toMonoidHom cl = cl } := by
    rw [coprime_fixed_classes_eq_classNum_fixedSubgroup hcopQ ψ]
    apply classNum_congr
    exact
      { toFun := fun ⟨z, hzP, hzC⟩ => ⟨⟨z, hzP⟩, fun q => by
          obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
          ext
          change h.1 * z * h.1⁻¹ = z
          have h1 := Subgroup.mem_centralizer_iff.mp hzC h.1 h.2
          rw [h1]; group⟩
        invFun := fun ⟨⟨z, hzP⟩, hzfix⟩ => ⟨z, hzP, by
          show z ∈ Subgroup.centralizer (H : Set X)
          rw [Subgroup.mem_centralizer_iff]
          intro h hh
          have h1 := congrArg Subtype.val (hzfix (QuotientGroup.mk ⟨h, hh⟩))
          change h * z * h⁻¹ = z at h1
          calc h * z = (h * z * h⁻¹) * h := by group
            _ = z * h := by rw [h1]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
  have hf_le : f ≤ classNum P := by
    rw [hf_eq_fixed]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hr_dvd : r ∣ classNum P - f := by
    have hQ_pgroup : IsPGroup r (H ⧸ K) := IsPGroup.of_card (by rw [hQcard, pow_one])
    let : MulAction (H ⧸ K) (ConjClasses P) :=
      { smul := fun q cl => ConjClasses.map (ψ q).toMonoidHom cl
        one_smul := fun cl => by
          obtain ⟨y, rfl⟩ := conjClasses_surj cl
          change ConjClasses.map (ψ 1).toMonoidHom (ConjClasses.mk y) = ConjClasses.mk y
          rw [conjClasses_map_mk, map_one]; rfl
        mul_smul := fun a b cl => by
          obtain ⟨y, rfl⟩ := conjClasses_surj cl
          change ConjClasses.map (ψ (a * b)).toMonoidHom (ConjClasses.mk y) =
            ConjClasses.map (ψ a).toMonoidHom (ConjClasses.map (ψ b).toMonoidHom (ConjClasses.mk y))
          rw [conjClasses_map_mk, conjClasses_map_mk, conjClasses_map_mk, map_mul]; rfl }
    have hmod := hQ_pgroup.card_modEq_card_fixedPoints (ConjClasses P)
    have hfix : Nat.card (MulAction.fixedPoints (H ⧸ K) (ConjClasses P)) = f := by
      rw [hf_eq_fixed]; rfl
    rw [hfix] at hmod
    exact (Nat.modEq_iff_dvd' hf_le).mp hmod.symm
  -- Split the sum in Eq. (5) into `p.1 ∈ K ∧ p.2 ∈ K` vs `¬ (p.1 ∈ K ∧ p.2 ∈ K)`.
  have hcent_in_K : ∀ p : H × H, p.1 ∈ K ∧ p.2 ∈ K →
      classNum (centralizerIn P p.1.1 p.2.1) = classNum P := by
    rintro ⟨u, v⟩ ⟨huK, hvK⟩
    apply classNum_congr
    have heq : centralizerIn P u.1 v.1 = P := by
      apply le_antisymm inf_le_left
      intro z hz
      refine ⟨hz, ?_⟩
      show z ∈ Subgroup.centralizer {u.1, v.1}
      rw [Subgroup.mem_centralizer_iff]
      intro t ht
      rcases ht with rfl | rfl
      · have h1 : u.1 * z * u.1⁻¹ = z :=
          congrArg (fun f : MulAut P => (f ⟨z, hz⟩).1) huK
        calc u.1 * z = (u.1 * z * u.1⁻¹) * u.1 := by group
          _ = z * u.1 := by rw [h1]
      · have h1 : v.1 * z * v.1⁻¹ = z :=
          congrArg (fun f : MulAut P => (f ⟨z, hz⟩).1) hvK
        calc v.1 * z = (v.1 * z * v.1⁻¹) * v.1 := by group
          _ = z * v.1 := by rw [h1]
    exact MulEquiv.subgroupCongr heq
  have hcent_not_K : ∀ p : H × H, ¬ (p.1 ∈ K ∧ p.2 ∈ K) →
      classNum (centralizerIn P p.1.1 p.2.1) = f := by
    rintro ⟨u, v⟩ hnot
    -- Either `u ∉ K` or `v ∉ K`; WLOG the element `w ∉ K` generates `H ⧸ K` (prime order `r`!).
    have hw_gen : ∃ w : H, (w = u ∨ w = v) ∧ w ∉ K := by
      by_cases hu : u ∈ K
      · exact ⟨v, Or.inr rfl, fun hv => hnot ⟨hu, hv⟩⟩
      · exact ⟨u, Or.inl rfl, hu⟩
    obtain ⟨w, hw_uv, hwK⟩ := hw_gen
    have hq_gen : Subgroup.zpowers (QuotientGroup.mk w : H ⧸ K) = ⊤ := by
      have hne1 : (QuotientGroup.mk w : H ⧸ K) ≠ 1 := fun h =>
        hwK ((QuotientGroup.eq_one_iff w).mp h)
      have hord_dvd : orderOf (QuotientGroup.mk w : H ⧸ K) ∣ r := by
        rw [← hQcard]; exact _root_.orderOf_dvd_natCard _
      have hord_eq : orderOf (QuotientGroup.mk w : H ⧸ K) = r :=
        (hr.eq_one_or_self_of_dvd _ hord_dvd).resolve_left (fun h => hne1 (orderOf_eq_one_iff.mp h))
      exact Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_eq, hQcard])
    apply classNum_congr
    apply MulEquiv.subgroupCongr
    apply le_antisymm
    · rintro z ⟨hzP, hzC⟩
      refine ⟨hzP, ?_⟩
      show z ∈ Subgroup.centralizer (H : Set X)
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      have hw_comm : w.1 * z * w.1⁻¹ = z := by
        have hc : w.1 * z = z * w.1 := by
          rcases hw_uv with hwu | hwv
          · rw [hwu]; exact Subgroup.mem_centralizer_iff.mp hzC u.1 (Or.inl rfl)
          · rw [hwv]; exact Subgroup.mem_centralizer_iff.mp hzC v.1 (Or.inr rfl)
        rw [hc]; group
      have hmem : (QuotientGroup.mk ⟨h, hh⟩ : H ⧸ K) ∈ Subgroup.zpowers (QuotientGroup.mk w : H ⧸ K) :=
        hq_gen.symm ▸ Subgroup.mem_top _
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
      have hk_mem : (w ^ t)⁻¹ * ⟨h, hh⟩ ∈ K := by
        apply QuotientGroup.eq.mp
        rw [QuotientGroup.mk_zpow]; exact ht
      have hk_fix : conjAction P H ((w ^ t)⁻¹ * ⟨h, hh⟩) ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
        rw [hk_mem]; rfl
      have hwt_fix : conjAction P H (w ^ t) ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
        have hw_fix : conjAction P H w ⟨z, hzP⟩ = ⟨z, hzP⟩ := Subtype.ext hw_comm
        have hwinv : (conjAction P H w)⁻¹ ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
          have := congrArg (fun a : P => (conjAction P H w)⁻¹ a) hw_fix
          simpa using this.symm
        rw [map_zpow]
        clear ht hk_mem hk_fix
        induction t with
        | zero => simp
        | succ n ih => rw [zpow_add_one, MulAut.mul_apply, hw_fix, ih]
        | pred n ih => rw [zpow_sub_one, MulAut.mul_apply, hwinv, ih]
      have hh_eq : (⟨h, hh⟩ : H) = w ^ t * ((w ^ t)⁻¹ * ⟨h, hh⟩) := by group
      have hh_fix : conjAction P H ⟨h, hh⟩ ⟨z, hzP⟩ = ⟨z, hzP⟩ := by
        rw [hh_eq, map_mul, MulAut.mul_apply, hk_fix, hwt_fix]
      have hval : h * z * h⁻¹ = z := congrArg Subtype.val hh_fix
      calc h * z = (h * z * h⁻¹) * h := by group
        _ = z * h := by rw [hval]
    · rintro z ⟨hzP, hzC⟩
      refine ⟨hzP, ?_⟩
      show z ∈ Subgroup.centralizer {u.1, v.1}
      rw [Subgroup.mem_centralizer_iff]
      intro t ht
      rcases ht with rfl | rfl
      · exact Subgroup.mem_centralizer_iff.mp hzC u.1 u.2
      · exact Subgroup.mem_centralizer_iff.mp hzC v.1 v.2
  -- Compute the sum in `h5`!
  have hK_pairs : ((commPairFinset H).filter (fun p => p.1 ∈ K ∧ p.2 ∈ K)).card =
      Nat.card K * classNum K := by
    rw [← card_commPairFinset]
    refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
      ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      rw [mem_commPairFinset]
      exact Subtype.ext ((mem_commPairFinset p).mp (Finset.mem_filter.mp hp).1)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg (fun z : K × K => z.1.1) h) (congrArg (fun z : K × K => z.2.1) h)
    · intro q hq
      refine ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨(mem_commPairFinset _).mpr
        (congrArg Subtype.val ((mem_commPairFinset q).mp hq)), q.1.2, q.2.2⟩, rfl⟩
  have hK_le_H : Nat.card K * classNum K ≤ Nat.card H * classNum H := by
    rw [← hK_pairs, ← card_commPairFinset]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rw [← Finset.sum_filter_add_sum_filter_not (commPairFinset H) (fun p => p.1 ∈ K ∧ p.2 ∈ K)] at h5
  have hsum1 : ∑ p ∈ (commPairFinset H).filter (fun p => p.1 ∈ K ∧ p.2 ∈ K),
      classNum (centralizerIn P p.1.1 p.2.1) = (Nat.card K * classNum K) * classNum P := by
    rw [Finset.sum_congr rfl (fun p hp => hcent_in_K p (Finset.mem_filter.mp hp).2),
      Finset.sum_const, smul_eq_mul, hK_pairs]
  have hsum2 : ∑ p ∈ (commPairFinset H).filter (fun p => ¬ (p.1 ∈ K ∧ p.2 ∈ K)),
      classNum (centralizerIn P p.1.1 p.2.1) =
      (Nat.card H * classNum H - Nat.card K * classNum K) * f := by
    rw [Finset.sum_congr rfl (fun p hp => hcent_not_K p (Finset.mem_filter.mp hp).2),
      Finset.sum_const, smul_eq_mul]
    congr 1
    have hadd := Finset.card_filter_add_card_filter_not (s := commPairFinset H)
      (p := fun p => p.1 ∈ K ∧ p.2 ∈ K)
    rw [hK_pairs, card_commPairFinset] at hadd
    omega
  rw [hsum1, hsum2] at h5
  have hH_eq : Nat.card H = r * Nat.card K := by
    rw [← hidx, mul_comm, Subgroup.card_mul_index]
  have hmul_eq : Nat.card K * (r * classNum X) =
      Nat.card K * (r * f * classNum H + (classNum P - f) * classNum K) := by
    zify [hf_le, hK_le_H] at h5 ⊢
    rw [hH_eq] at h5
    push_cast at h5 ⊢
    linarith
  have heq_r : r * classNum X = r * f * classNum H + (classNum P - f) * classNum K :=
    Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K)) hmul_eq
  have heq_div : classNum X = f * classNum H + (classNum P - f) / r * classNum K := by
    apply Nat.eq_of_mul_eq_mul_left hr.pos
    rw [heq_r, mul_add, ← mul_assoc, ← mul_assoc, Nat.mul_div_cancel' hr_dvd]
  exact ⟨hf_le, hr_dvd, heq_r, heq_div⟩

/-- **Section 3.2, Eq. (7)**: Coprime semidirect product `X = P ⋊ H` when `P` is abelian and
every element of `H` outside the action kernel `A` fixes only `1 ∈ P`. -/
theorem coprime_semidirect_single_free {X : Type*} [Group X] [Finite X]
    (P H : Subgroup X) [hP : P.Normal] [hPcomm : IsMulCommutative P]
    (hcomp : IsComplement' P H) (hcop : Nat.Coprime (Nat.card P) (Nat.card H))
    (hfree : ∀ h : H, h ∉ (conjAction P H).ker → ∀ z : P, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) :
    let A := (conjAction P H).ker
    let d := A.index
    d ∣ Nat.gcd (Nat.card H) (Nat.card P - 1) ∧
    classNum X = classNum H + (Nat.card P - 1) / d * classNum A := by
  classical
  intro A d
  have h5 := coprime_semidirect_classNum P H hcomp hcop
  -- `d ∣ |H|` by Lagrange, and `d ∣ |P| - 1` because `H ⧸ A` acts freely on `P \ {1}`.
  have hd_dvd_H : d ∣ Nat.card H := Subgroup.index_dvd_card A
  have hd_dvd_P1 : d ∣ Nat.card P - 1 := by
    let Q := H ⧸ A
    let ψ : Q →* MulAut P := QuotientGroup.lift A (conjAction P H) (fun _ h => h)
    let P' := { z : P // z ≠ 1 }
    have hP'_card : Nat.card P' = Nat.card P - 1 := by
      have : Fintype P := Fintype.ofFinite P
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      have h1 : Fintype.card { x : P // x = 1 } = 1 := Fintype.card_unique
      omega
    let : MulAction Q P' :=
      { smul := fun q ⟨z, hz⟩ => ⟨ψ q z, fun h1 => hz (by
          have h2 : ψ q z = ψ q 1 := h1.trans (map_one _).symm
          exact (ψ q).injective h2)⟩
        one_smul := fun ⟨z, _⟩ => Subtype.ext (by change ψ 1 z = z; rw [map_one]; rfl)
        mul_smul := fun a b ⟨z, _⟩ => Subtype.ext (by change ψ (a * b) z = ψ a (ψ b z); rw [map_mul]; rfl) }
    have hQ_free : ∀ (z : P') (q : Q), q • z = z → q = 1 := by
      intro z q hq
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      by_contra hne
      have hhA : h ∉ A := fun hm => hne ((QuotientGroup.eq_one_iff h).mpr hm)
      have hfix : h.1 * z.1.1 * h.1⁻¹ = z.1.1 := congrArg (fun a : P' => a.1.1) hq
      exact z.2 (hfree h hhA z.1 hfix)
    have : Fintype P' := Fintype.ofFinite P'
    have : Fintype Q := Fintype.ofFinite Q
    rw [← hP'_card, show d = Nat.card Q from Subgroup.index_eq_card A,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let qmap : P' → MulAction.orbitRel.Quotient Q P' := Quotient.mk''
    have hfib : ∀ ω : MulAction.orbitRel.Quotient Q P',
        Fintype.card { s : P' // qmap s = ω } = Fintype.card Q := by
      intro ω
      have hst := MulAction.card_orbit_mul_card_stabilizer_eq_card_group Q (Quotient.out ω)
      have hstab : Fintype.card (MulAction.stabilizer Q (Quotient.out ω)) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨1, one_mem _⟩, fun ⟨q, hq⟩ => Subtype.ext (hQ_free _ q hq)⟩
      rw [hstab, mul_one] at hst
      rw [← hst]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨s, hs⟩ => ⟨s, MulAction.orbitRel_apply.mp
            (Quotient.exact' (hs.trans (Quotient.out_eq' ω).symm))⟩
          invFun := fun ⟨s, hs⟩ => ⟨s, (Quotient.sound' (MulAction.orbitRel_apply.mpr hs)).trans
            (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hsum : Fintype.card P' =
        ∑ ω : MulAction.orbitRel.Quotient Q P', Fintype.card { s : P' // qmap s = ω } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv qmap).symm
    rw [hsum]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left _ _
  -- Evaluate `classNum (centralizerIn P p.1.1 p.2.1)` for every `p ∈ commPairFinset H`.
  have hterm : ∀ p : H × H,
      classNum (centralizerIn P p.1.1 p.2.1) =
        1 + if p.1 ∈ A ∧ p.2 ∈ A then Nat.card P - 1 else 0 := by
    intro p
    split_ifs with hA
    · have heq : centralizerIn P p.1.1 p.2.1 = P := by
        apply le_antisymm inf_le_left
        intro z hz
        refine ⟨hz, ?_⟩
        show z ∈ Subgroup.centralizer {p.1.1, p.2.1}
        rw [Subgroup.mem_centralizer_iff]
        intro t ht
        rcases ht with rfl | rfl
        · have h1 : p.1.1 * z * p.1.1⁻¹ = z :=
            congrArg (fun f : MulAut P => (f ⟨z, hz⟩).1) hA.1
          calc p.1.1 * z = (p.1.1 * z * p.1.1⁻¹) * p.1.1 := by group
            _ = z * p.1.1 := by rw [h1]
        · have h1 : p.2.1 * z * p.2.1⁻¹ = z :=
            congrArg (fun f : MulAut P => (f ⟨z, hz⟩).1) hA.2
          calc p.2.1 * z = (p.2.1 * z * p.2.1⁻¹) * p.2.1 := by group
            _ = z * p.2.1 := by rw [h1]
      rw [classNum_congr (MulEquiv.subgroupCongr heq), cf_classNum_eq_card_of_comm P]
      have hpos : 1 ≤ Nat.card P := Nat.card_pos
      omega
    · have heq : centralizerIn P p.1.1 p.2.1 = ⊥ := by
        rw [eq_bot_iff]
        rintro z ⟨hzP, hzC⟩
        have hz1 : (⟨z, hzP⟩ : P) = 1 := by
          by_cases h1 : p.1 ∈ A
          · have h2 : p.2 ∉ A := fun hm => hA ⟨h1, hm⟩
            have hc : p.2.1 * z = z * p.2.1 := Subgroup.mem_centralizer_iff.mp hzC p.2.1 (Or.inr rfl)
            exact hfree p.2 h2 ⟨z, hzP⟩ (by rw [hc]; group)
          · have hc : p.1.1 * z = z * p.1.1 := Subgroup.mem_centralizer_iff.mp hzC p.1.1 (Or.inl rfl)
            exact hfree p.1 h1 ⟨z, hzP⟩ (by rw [hc]; group)
        exact Subgroup.mem_bot.mpr (congrArg Subtype.val hz1)
      rw [add_zero, classNum_congr (MulEquiv.subgroupCongr heq), cf_classNum_eq_card_of_comm,
        Subgroup.card_bot]
  have hA_pairs : ((commPairFinset H).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)).card =
      Nat.card A * classNum A := by
    rw [← card_commPairFinset]
    refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
      ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      rw [mem_commPairFinset]
      exact Subtype.ext ((mem_commPairFinset p).mp (Finset.mem_filter.mp hp).1)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg (fun z : A × A => z.1.1) h) (congrArg (fun z : A × A => z.2.1) h)
    · intro q hq
      refine ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨(mem_commPairFinset _).mpr
        (congrArg Subtype.val ((mem_commPairFinset q).mp hq)), q.1.2, q.2.2⟩, rfl⟩
  simp_rw [hterm] at h5
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, card_commPairFinset,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, hA_pairs] at h5
  have hH_eq : Nat.card H = Nat.card A * d := (Subgroup.card_mul_index A).symm
  have hd_pos : 0 < d := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  refine ⟨Nat.dvd_gcd hd_dvd_H hd_dvd_P1, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
  rw [h5, mul_add]
  congr 1
  calc Nat.card A * classNum A * (Nat.card P - 1)
      = Nat.card A * classNum A * (d * ((Nat.card P - 1) / d)) := by
        rw [Nat.mul_div_cancel' hd_dvd_P1]
    _ = (Nat.card A * d) * ((Nat.card P - 1) / d * classNum A) := by ring
    _ = Nat.card H * ((Nat.card P - 1) / d * classNum A) := by rw [← hH_eq]

/-- **Section 3.2, Eq. (8)**: Coprime semidirect product `X = P ⋊ H` when `P` is abelian and
splits as an `H`-invariant direct product `P₁ × P₂` with free action away from `1` on each factor. -/
theorem coprime_semidirect_double_free {X : Type*} [Group X] [Finite X]
    (P P₁ P₂ H : Subgroup X) [hP : P.Normal] [hP1 : P₁.Normal] [hP2 : P₂.Normal]
    [hPcomm : IsMulCommutative P]
    (hcomp : IsComplement' P H) (hcop : Nat.Coprime (Nat.card P) (Nat.card H))
    (hinf : P₁ ⊓ P₂ = ⊥) (hsup : P₁ ⊔ P₂ = P)
    (hfree1 : ∀ h : H, h ∉ (conjAction P₁ H).ker → ∀ z : P₁, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1)
    (hfree2 : ∀ h : H, h ∉ (conjAction P₂ H).ker → ∀ z : P₂, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) :
    let A := (conjAction P₁ H).ker
    let B := (conjAction P₂ H).ker
    let C := A ⊓ B
    let d := A.index
    let e := B.index
    let z := C.index
    let x := Nat.card P₁
    let y := Nat.card P₂
    d ∣ Nat.gcd (Nat.card H) (x - 1) ∧
    e ∣ Nat.gcd (Nat.card H) (y - 1) ∧
    d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd (Nat.card H) (d * e) ∧
    (IsCyclic (H ⧸ B) → IsCyclic (A ⧸ (C.subgroupOf A)) ∧
      Nat.card (A ⧸ (C.subgroupOf A)) = z / d) ∧
    (IsCyclic (H ⧸ A) → IsCyclic (B ⧸ (C.subgroupOf B)) ∧
      Nat.card (B ⧸ (C.subgroupOf B)) = z / e) ∧
    classNum X = classNum H + (x - 1) / d * classNum A + (y - 1) / e * classNum B +
      (x - 1) * (y - 1) / z * classNum C := by
  classical
  intro A B C d e z x y
  have hP1_le : P₁ ≤ P := hsup ▸ le_sup_left
  have hP2_le : P₂ ≤ P := hsup ▸ le_sup_right
  -- Free action on `P₁ \ {1}` gives `d ∣ x - 1` (and similarly `e ∣ y - 1`).
  have hdvd_free : ∀ (Q : Subgroup X) [Q.Normal],
      (∀ h : H, h ∉ (conjAction Q H).ker → ∀ w : Q, h.1 * w.1 * h.1⁻¹ = w.1 → w = 1) →
      (conjAction Q H).ker.index ∣ Nat.card Q - 1 := by
    intro Q _ hfreeQ
    let KQ := (conjAction Q H).ker
    let QQ := H ⧸ KQ
    let ψ : QQ →* MulAut Q := QuotientGroup.lift KQ (conjAction Q H) (fun _ h => h)
    let Q' := { w : Q // w ≠ 1 }
    have hQ'_card : Nat.card Q' = Nat.card Q - 1 := by
      have : Fintype Q := Fintype.ofFinite Q
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
      have h1 : Fintype.card { x : Q // x = 1 } = 1 := Fintype.card_unique
      omega
    let : MulAction QQ Q' :=
      { smul := fun q ⟨w, hw⟩ => ⟨ψ q w, fun h1 => hw ((ψ q).injective (h1.trans (map_one _).symm))⟩
        one_smul := fun ⟨w, _⟩ => Subtype.ext (by change ψ 1 w = w; rw [map_one]; rfl)
        mul_smul := fun a b ⟨w, _⟩ => Subtype.ext (by change ψ (a * b) w = ψ a (ψ b w); rw [map_mul]; rfl) }
    have hQQ_free : ∀ (w : Q') (q : QQ), q • w = w → q = 1 := by
      intro w q hq
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      by_contra hne
      have hhK : h ∉ KQ := fun hm => hne ((QuotientGroup.eq_one_iff h).mpr hm)
      exact w.2 (hfreeQ h hhK w.1 (congrArg (fun a : Q' => a.1.1) hq))
    have : Fintype Q' := Fintype.ofFinite Q'
    have : Fintype QQ := Fintype.ofFinite QQ
    rw [← hQ'_card, Subgroup.index_eq_card KQ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let qmap : Q' → MulAction.orbitRel.Quotient QQ Q' := Quotient.mk''
    have hfib : ∀ ω : MulAction.orbitRel.Quotient QQ Q',
        Fintype.card { s : Q' // qmap s = ω } = Fintype.card QQ := by
      intro ω
      have hst := MulAction.card_orbit_mul_card_stabilizer_eq_card_group QQ (Quotient.out ω)
      have hstab : Fintype.card (MulAction.stabilizer QQ (Quotient.out ω)) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨1, one_mem _⟩, fun ⟨q, hq⟩ => Subtype.ext (hQQ_free _ q hq)⟩
      rw [hstab, mul_one] at hst
      rw [← hst]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨s, hs⟩ => ⟨s, MulAction.orbitRel_apply.mp
            (Quotient.exact' (hs.trans (Quotient.out_eq' ω).symm))⟩
          invFun := fun ⟨s, hs⟩ => ⟨s, (Quotient.sound' (MulAction.orbitRel_apply.mpr hs)).trans
            (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hsum : Fintype.card Q' =
        ∑ ω : MulAction.orbitRel.Quotient QQ Q', Fintype.card { s : Q' // qmap s = ω } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv qmap).symm
    rw [hsum]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left _ _
  have hd_dvd_x1 : d ∣ x - 1 := hdvd_free P₁ hfree1
  have he_dvd_y1 : e ∣ y - 1 := hdvd_free P₂ hfree2
  have hd_dvd_H : d ∣ Nat.card H := Subgroup.index_dvd_card A
  have he_dvd_H : e ∣ Nat.card H := Subgroup.index_dvd_card B
  have hz_dvd_H : z ∣ Nat.card H := Subgroup.index_dvd_card C
  have hd_dvd_z : d ∣ z := Subgroup.index_dvd_of_le inf_le_left
  have he_dvd_z : e ∣ z := Subgroup.index_dvd_of_le inf_le_right
  -- Embed `H ⧸ C → (H ⧸ A) × (H ⧸ B)` to get `z ∣ d * e`.
  have hz_dvd_de : z ∣ d * e := by
    let emb : H →* (H ⧸ A) × (H ⧸ B) :=
      (QuotientGroup.mk' A).prod (QuotientGroup.mk' B)
    have hker : emb.ker = C := by
      ext h
      simp [emb, C, MonoidHom.mem_ker, Prod.ext_iff, QuotientGroup.eq_one_iff]
    have hcard_range : Nat.card emb.range = z := by
      have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivRange emb).toEquiv
      rw [hker, ← Subgroup.index_eq_card] at h1
      exact h1.symm
    rw [← hcard_range]
    have h2 : Nat.card emb.range ∣ Nat.card ((H ⧸ A) × (H ⧸ B)) :=
      Subgroup.card_subgroup_dvd_card _
    rwa [Nat.card_prod, ← Subgroup.index_eq_card, ← Subgroup.index_eq_card] at h2
  -- Quotients `A / C` and `B / C`.
  have hAC : IsCyclic (H ⧸ B) → IsCyclic (A ⧸ (C.subgroupOf A)) ∧
      Nat.card (A ⧸ (C.subgroupOf A)) = z / d := by
    intro hcycB
    let f : A →* H ⧸ B := (QuotientGroup.mk' B).comp A.subtype
    have hker : f.ker = C.subgroupOf A := by
      ext ⟨a, ha⟩
      simp [f, C, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hquot : A ⧸ (C.subgroupOf A) ≃* f.range :=
      (QuotientGroup.quotientMulEquivOfEq hker).symm.trans (QuotientGroup.quotientKerEquivRange f)
    have hcyc_AC : IsCyclic (A ⧸ (C.subgroupOf A)) := by
      have : IsCyclic f.range := inferInstance
      exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
    have hcard_AC : Nat.card (A ⧸ (C.subgroupOf A)) = z / d := by
      have hlagC := Subgroup.card_mul_index C
      have hlagA := Subgroup.card_mul_index A
      have hlagAC := Subgroup.card_mul_index (C.subgroupOf A)
      have hCcard : Nat.card (C.subgroupOf A) = Nat.card C := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨a, _⟩, haC⟩ => ⟨a, haC⟩
            invFun := fun ⟨a, haC⟩ => ⟨⟨a, haC.1⟩, haC⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [Subgroup.index_eq_card, hCcard] at hlagAC
      have hd_pos : 0 < d := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hC_pos : 0 < Nat.card C := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_left hd_pos
      rw [Nat.mul_div_cancel' hd_dvd_z]
      apply Nat.eq_of_mul_eq_mul_left hC_pos
      calc Nat.card C * (d * Nat.card (A ⧸ (C.subgroupOf A)))
          = d * (Nat.card C * Nat.card (A ⧸ (C.subgroupOf A))) := by ring
        _ = d * Nat.card A := by rw [hlagAC]
        _ = Nat.card H := by rw [mul_comm]; exact hlagA
        _ = Nat.card C * z := hlagC.symm
    exact ⟨hcyc_AC, hcard_AC⟩
  have hBC : IsCyclic (H ⧸ A) → IsCyclic (B ⧸ (C.subgroupOf B)) ∧
      Nat.card (B ⧸ (C.subgroupOf B)) = z / e := by
    intro hcycA
    let f : B →* H ⧸ A := (QuotientGroup.mk' A).comp B.subtype
    have hker : f.ker = C.subgroupOf B := by
      ext ⟨b, hb⟩
      simp [f, C, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hquot : B ⧸ (C.subgroupOf B) ≃* f.range :=
      (QuotientGroup.quotientMulEquivOfEq hker).symm.trans (QuotientGroup.quotientKerEquivRange f)
    have hcyc_BC : IsCyclic (B ⧸ (C.subgroupOf B)) := by
      have : IsCyclic f.range := inferInstance
      exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
    have hcard_BC : Nat.card (B ⧸ (C.subgroupOf B)) = z / e := by
      have hlagC := Subgroup.card_mul_index C
      have hlagB := Subgroup.card_mul_index B
      have hlagBC := Subgroup.card_mul_index (C.subgroupOf B)
      have hCcard : Nat.card (C.subgroupOf B) = Nat.card C := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨b, _⟩, hbC⟩ => ⟨b, hbC⟩
            invFun := fun ⟨b, hbC⟩ => ⟨⟨b, hbC.2⟩, hbC⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [Subgroup.index_eq_card, hCcard] at hlagBC
      have he_pos : 0 < e := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hC_pos : 0 < Nat.card C := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_left he_pos
      rw [Nat.mul_div_cancel' he_dvd_z]
      apply Nat.eq_of_mul_eq_mul_left hC_pos
      calc Nat.card C * (e * Nat.card (B ⧸ (C.subgroupOf B)))
          = e * (Nat.card C * Nat.card (B ⧸ (C.subgroupOf B))) := by ring
        _ = e * Nat.card B := by rw [hlagBC]
        _ = Nat.card H := by rw [mul_comm]; exact hlagB
        _ = Nat.card C * z := hlagC.symm
    exact ⟨hcyc_BC, hcard_BC⟩
  -- Now prove the class number formula from Eq. (5)!
  have h5 := coprime_semidirect_classNum P H hcomp hcop
  -- Every `p ∈ commPairFinset H` has `centralizerIn P p.1.1 p.2.1 ≃* centralizerIn P₁ × centralizerIn P₂`.
  have hsplit : ∀ p : H × H,
      classNum (centralizerIn P p.1.1 p.2.1) =
        (1 + if p.1 ∈ A ∧ p.2 ∈ A then x - 1 else 0) *
        (1 + if p.1 ∈ B ∧ p.2 ∈ B then y - 1 else 0) := by
    intro p
    -- First, `centralizerIn P p.1.1 p.2.1` is abelian (subgroup of abelian `P`), so `classNum = Nat.card`.
    have hcomm_cent : IsMulCommutative (centralizerIn P p.1.1 p.2.1) :=
      ⟨⟨fun a b => Subtype.ext (congrArg (fun z : P => z.1) (mul_comm' (⟨a.1, a.2.1⟩ : P) ⟨b.1, b.2.1⟩))⟩⟩
    rw [cf_classNum_eq_card_of_comm]
    -- Direct product decomposition `P₁ × P₂ ≃* P` restricts to centralizers!
    have hmul_bij : Function.Bijective (fun q : P₁ × P₂ => (⟨q.1.1 * q.2.1,
        P.mul_mem (hP1_le q.1.2) (hP2_le q.2.2)⟩ : P)) := by
      constructor
      · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
        have hval : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val heq
        have hmem : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
          calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
            _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [hval]
            _ = b₂.1 * b₁.1⁻¹ := by group
        have hboth : a₂.1⁻¹ * a₁.1 ∈ P₁ ⊓ P₂ :=
          ⟨P₁.mul_mem (P₁.inv_mem a₂.2) a₁.2, hmem ▸ P₂.mul_mem b₂.2 (P₂.inv_mem b₁.2)⟩
        rw [hinf, Subgroup.mem_bot] at hboth
        exact Prod.ext
          (Subtype.ext (by calc a₁.1 = a₂.1 * (a₂.1⁻¹ * a₁.1) := by group
            _ = a₂.1 * 1 := by rw [hboth]
            _ = a₂.1 := mul_one _))
          (Subtype.ext (by
            have h1 : b₂.1 * b₁.1⁻¹ = 1 := hmem.symm.trans hboth
            calc b₁.1 = (b₂.1 * b₁.1⁻¹)⁻¹ * b₂.1 := by group
              _ = 1⁻¹ * b₂.1 := by rw [h1]
              _ = b₂.1 := by group))
      · rintro ⟨z, hzP⟩
        have hz : z ∈ (P₁ ⊔ P₂ : Subgroup X) := hsup.symm ▸ hzP
        rw [← SetLike.mem_coe, Subgroup.normal_mul P₁ P₂] at hz
        obtain ⟨a, ha, b, hb, rfl⟩ := hz
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    let eP := Equiv.ofBijective _ hmul_bij
    have hcard_prod : Nat.card (centralizerIn P p.1.1 p.2.1) =
        Nat.card (centralizerIn P₁ p.1.1 p.2.1) * Nat.card (centralizerIn P₂ p.1.1 p.2.1) := by
      rw [← Nat.card_prod]
      apply Nat.card_congr
      refine
        { toFun := fun ⟨z, hzP, hzC⟩ =>
            let ab := eP.symm ⟨z, hzP⟩
            have hab : ab.1.1 * ab.2.1 = z := congrArg Subtype.val (eP.apply_symm_apply ⟨z, hzP⟩)
            have hcomm_ab : ∀ t : X, t * z = z * t →
                t * ab.1.1 = ab.1.1 * t ∧ t * ab.2.1 = ab.2.1 * t := by
              intro t htz
              have h1 : (t * ab.1.1 * t⁻¹) * (t * ab.2.1 * t⁻¹) = ab.1.1 * ab.2.1 := by
                calc (t * ab.1.1 * t⁻¹) * (t * ab.2.1 * t⁻¹) = t * (ab.1.1 * ab.2.1) * t⁻¹ := by group
                  _ = t * z * t⁻¹ := by rw [hab]
                  _ = z * t * t⁻¹ := by rw [htz]
                  _ = ab.1.1 * ab.2.1 := by rw [hab]; group
              have hinj := hmul_bij.1 (a₁ := (⟨t * ab.1.1 * t⁻¹, hP1.conj_mem _ ab.1.2 t⟩,
                ⟨t * ab.2.1 * t⁻¹, hP2.conj_mem _ ab.2.2 t⟩)) (a₂ := ab) (Subtype.ext h1)
              have ha1 : t * ab.1.1 * t⁻¹ = ab.1.1 := congrArg (fun q : P₁ × P₂ => q.1.1) hinj
              have hb1 : t * ab.2.1 * t⁻¹ = ab.2.1 := congrArg (fun q : P₁ × P₂ => q.2.1) hinj
              exact ⟨by calc t * ab.1.1 = (t * ab.1.1 * t⁻¹) * t := by group
                _ = ab.1.1 * t := by rw [ha1],
                by calc t * ab.2.1 = (t * ab.2.1 * t⁻¹) * t := by group
                _ = ab.2.1 * t := by rw [hb1]⟩
            (⟨ab.1.1, ab.1.2, by
              show ab.1.1 ∈ Subgroup.centralizer {p.1.1, p.2.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; exact (hcomm_ab t (Subgroup.mem_centralizer_iff.mp hzC t ht)).1⟩,
             ⟨ab.2.1, ab.2.2, by
              show ab.2.1 ∈ Subgroup.centralizer {p.1.1, p.2.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht; exact (hcomm_ab t (Subgroup.mem_centralizer_iff.mp hzC t ht)).2⟩)
          invFun := fun ⟨⟨a, ha1, haC⟩, ⟨b, hb2, hbC⟩⟩ =>
            ⟨a * b, P.mul_mem (hP1_le ha1) (hP2_le hb2), by
              show a * b ∈ Subgroup.centralizer {p.1.1, p.2.1}
              rw [Subgroup.mem_centralizer_iff]
              intro t ht
              have hta := Subgroup.mem_centralizer_iff.mp haC t ht
              have htb := Subgroup.mem_centralizer_iff.mp hbC t ht
              calc t * (a * b) = (t * a) * b := by group
                _ = (a * t) * b := by rw [hta]
                _ = a * (t * b) := by group
                _ = a * (b * t) := by rw [htb]
                _ = a * b * t := by group⟩
          left_inv := fun ⟨z, hzP, hzC⟩ => by
            apply Subtype.ext
            dsimp only
            exact congrArg Subtype.val (eP.apply_symm_apply ⟨z, hzP⟩)
          right_inv := fun ⟨⟨a, ha1, _⟩, ⟨b, hb2, _⟩⟩ => by
            have h1 : eP.symm (eP (⟨a, ha1⟩, ⟨b, hb2⟩)) = (⟨a, ha1⟩, ⟨b, hb2⟩) :=
              eP.symm_apply_apply _
            exact Prod.ext (Subtype.ext (congrArg (fun q : P₁ × P₂ => q.1.1) h1))
              (Subtype.ext (congrArg (fun q : P₁ × P₂ => q.2.1) h1)) }
    rw [hcard_prod]
    have hcard_factor : ∀ (Q : Subgroup X) [Q.Normal],
        (∀ h : H, h ∉ (conjAction Q H).ker → ∀ w : Q, h.1 * w.1 * h.1⁻¹ = w.1 → w = 1) →
        Nat.card (centralizerIn Q p.1.1 p.2.1) =
          1 + if p.1 ∈ (conjAction Q H).ker ∧ p.2 ∈ (conjAction Q H).ker then Nat.card Q - 1 else 0 := by
      intro Q _ hfreeQ
      split_ifs with hK
      · have heq : centralizerIn Q p.1.1 p.2.1 = Q := by
          apply le_antisymm inf_le_left
          intro w hw
          refine ⟨hw, ?_⟩
          show w ∈ Subgroup.centralizer {p.1.1, p.2.1}
          rw [Subgroup.mem_centralizer_iff]
          intro t ht
          rcases ht with rfl | rfl
          · have h1 : p.1.1 * w * p.1.1⁻¹ = w :=
              congrArg (fun f : MulAut Q => (f ⟨w, hw⟩).1) hK.1
            calc p.1.1 * w = (p.1.1 * w * p.1.1⁻¹) * p.1.1 := by group
              _ = w * p.1.1 := by rw [h1]
          · have h1 : p.2.1 * w * p.2.1⁻¹ = w :=
              congrArg (fun f : MulAut Q => (f ⟨w, hw⟩).1) hK.2
            calc p.2.1 * w = (p.2.1 * w * p.2.1⁻¹) * p.2.1 := by group
              _ = w * p.2.1 := by rw [h1]
        rw [heq]
        have hpos : 1 ≤ Nat.card Q := Nat.card_pos
        omega
      · have heq : centralizerIn Q p.1.1 p.2.1 = ⊥ := by
          rw [eq_bot_iff]
          rintro w ⟨hwQ, hwC⟩
          have hw1 : (⟨w, hwQ⟩ : Q) = 1 := by
            by_cases h1 : p.1 ∈ (conjAction Q H).ker
            · have h2 : p.2 ∉ (conjAction Q H).ker := fun hm => hK ⟨h1, hm⟩
              have hc := Subgroup.mem_centralizer_iff.mp hwC p.2.1 (Or.inr rfl)
              exact hfreeQ p.2 h2 ⟨w, hwQ⟩ (by rw [hc]; group)
            · have hc := Subgroup.mem_centralizer_iff.mp hwC p.1.1 (Or.inl rfl)
              exact hfreeQ p.1 h1 ⟨w, hwQ⟩ (by rw [hc]; group)
          exact Subgroup.mem_bot.mpr (congrArg Subtype.val hw1)
        rw [add_zero, heq, Subgroup.card_bot]
    rw [hcard_factor P₁ hfree1, hcard_factor P₂ hfree2]
  -- Helper: count commuting pairs in a subgroup `S ≤ H`.
  have hS_pairs : ∀ S : Subgroup H,
      ((commPairFinset H).filter (fun p => p.1 ∈ S ∧ p.2 ∈ S)).card =
        Nat.card S * classNum S := by
    intro S
    rw [← card_commPairFinset]
    refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_filter.mp hp).2.1⟩,
      ⟨p.2, (Finset.mem_filter.mp hp).2.2⟩)) ?_ ?_ ?_
    · intro p hp
      rw [mem_commPairFinset]
      exact Subtype.ext ((mem_commPairFinset p).mp (Finset.mem_filter.mp hp).1)
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg (fun q : S × S => q.1.1) h) (congrArg (fun q : S × S => q.2.1) h)
    · intro q hq
      refine ⟨(q.1.1, q.2.1), Finset.mem_filter.mpr ⟨(mem_commPairFinset _).mpr
        (congrArg Subtype.val ((mem_commPairFinset q).mp hq)), q.1.2, q.2.2⟩, rfl⟩
  -- Expand `(1 + s₁) * (1 + s₂) = 1 + s₁ + s₂ + s₁ * s₂` inside `h5`!
  have hexpand : ∀ p : H × H,
      (1 + if p.1 ∈ A ∧ p.2 ∈ A then x - 1 else 0) *
      (1 + if p.1 ∈ B ∧ p.2 ∈ B then y - 1 else 0) =
      1 + (if p.1 ∈ A ∧ p.2 ∈ A then x - 1 else 0) +
        (if p.1 ∈ B ∧ p.2 ∈ B then y - 1 else 0) +
        (if p.1 ∈ C ∧ p.2 ∈ C then (x - 1) * (y - 1) else 0) := by
    intro p
    by_cases hA : p.1 ∈ A ∧ p.2 ∈ A <;> by_cases hB : p.1 ∈ B ∧ p.2 ∈ B
    · have hC : p.1 ∈ C ∧ p.2 ∈ C := ⟨⟨hA.1, hB.1⟩, ⟨hA.2, hB.2⟩⟩
      simp [hA, hB, hC]; ring
    · have hC : ¬ (p.1 ∈ C ∧ p.2 ∈ C) := fun h => hB ⟨h.1.2, h.2.2⟩
      simp [hA, hB, hC]
    · have hC : ¬ (p.1 ∈ C ∧ p.2 ∈ C) := fun h => hA ⟨h.1.1, h.2.1⟩
      simp [hA, hB, hC]
    · have hC : ¬ (p.1 ∈ C ∧ p.2 ∈ C) := fun h => hA ⟨h.1.1, h.2.1⟩
      simp [hA, hB, hC]
  have hSA : (∑ p ∈ commPairFinset H, if p.1 ∈ A ∧ p.2 ∈ A then x - 1 else 0) =
      Nat.card A * classNum A * (x - 1) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1; convert hS_pairs A
  have hSB : (∑ p ∈ commPairFinset H, if p.1 ∈ B ∧ p.2 ∈ B then y - 1 else 0) =
      Nat.card B * classNum B * (y - 1) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1; convert hS_pairs B
  have hSC : (∑ p ∈ commPairFinset H, if p.1 ∈ C ∧ p.2 ∈ C then (x - 1) * (y - 1) else 0) =
      Nat.card C * classNum C * ((x - 1) * (y - 1)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    congr 1; convert hS_pairs C
  simp_rw [hsplit, hexpand] at h5
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one, card_commPairFinset, hSA, hSB, hSC] at h5
  have hz_dvd_xy : z ∣ (x - 1) * (y - 1) :=
    dvd_trans hz_dvd_de (Nat.mul_dvd_mul hd_dvd_x1 he_dvd_y1)
  have hH_A : Nat.card H = Nat.card A * d := (Subgroup.card_mul_index A).symm
  have hH_B : Nat.card H = Nat.card B * e := (Subgroup.card_mul_index B).symm
  have hH_C : Nat.card H = Nat.card C * z := (Subgroup.card_mul_index C).symm
  refine ⟨Nat.dvd_gcd hd_dvd_H hd_dvd_x1, Nat.dvd_gcd he_dvd_H he_dvd_y1,
    hd_dvd_z, he_dvd_z, Nat.dvd_gcd hz_dvd_H hz_dvd_de, hAC, hBC, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := H))
  rw [h5, mul_add, mul_add, mul_add]
  have h1 : Nat.card A * classNum A * (x - 1) = Nat.card H * ((x - 1) / d * classNum A) := by
    calc Nat.card A * classNum A * (x - 1)
        = Nat.card A * classNum A * (d * ((x - 1) / d)) := by rw [Nat.mul_div_cancel' hd_dvd_x1]
      _ = (Nat.card A * d) * ((x - 1) / d * classNum A) := by ring
      _ = Nat.card H * ((x - 1) / d * classNum A) := by rw [← hH_A]
  have h2 : Nat.card B * classNum B * (y - 1) = Nat.card H * ((y - 1) / e * classNum B) := by
    calc Nat.card B * classNum B * (y - 1)
        = Nat.card B * classNum B * (e * ((y - 1) / e)) := by rw [Nat.mul_div_cancel' he_dvd_y1]
      _ = (Nat.card B * e) * ((y - 1) / e * classNum B) := by ring
      _ = Nat.card H * ((y - 1) / e * classNum B) := by rw [← hH_B]
  have h3 : Nat.card C * classNum C * ((x - 1) * (y - 1)) =
      Nat.card H * ((x - 1) * (y - 1) / z * classNum C) := by
    calc Nat.card C * classNum C * ((x - 1) * (y - 1))
        = Nat.card C * classNum C * (z * ((x - 1) * (y - 1) / z)) := by
          rw [Nat.mul_div_cancel' hz_dvd_xy]
      _ = (Nat.card C * z) * ((x - 1) * (y - 1) / z * classNum C) := by ring
      _ = Nat.card H * ((x - 1) * (y - 1) / z * classNum C) := by rw [← hH_C]
  rw [← h1, ← h2, ← h3]

end CoprimeSemidirect

/-! ## Section 2 (Part B): The Arrow Lemma -/

section ArrowLemma

/-- Key section construction for the Arrow Lemma: if a finite group `X` has a normal
elementary abelian `q`-subgroup `A` and a `p`-subgroup `P` (`p ≠ q` primes) that does NOT
centralize `A`, then `X` admits a section `V ⋊ C_p` yielding `HasArrow t a p q` for any
`(t, a)` with `|X| ∣ t` and `a * |X| ≤ t * k(X)`.

Uses the elementary telescoping subspace `V = range (T - 1)` on `Additive A` over `ZMod q`
(no Maschke's theorem required!). -/
lemma hasArrow_of_noncentral_action_on_elemAbelian {X : Type*} [Group X] [Finite X]
    {p q t a : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (A : Subgroup X) [hAnorm : A.Normal] [hAcomm : IsMulCommutative A]
    (hAexp : ∀ x : A, x ^ q = 1)
    (P : Subgroup X) (hP : IsPGroup p P)
    (hnoncent : ∃ g ∈ P, ∃ x ∈ A, g * x * g⁻¹ ≠ x)
    (hdiv : Nat.card X ∣ t) (hbound : a * Nat.card X ≤ t * classNum X) :
    HasArrow t a p q := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  -- Pick `g ∈ P` acting nontrivially on `A`, and take a power `h ∈ P` whose image in `MulAut A` has order `p`.
  obtain ⟨g, hgP, x₀, hx₀A, hgx₀⟩ := hnoncent
  let φ : P →* MulAut A := conjAction A P
  have hφg_ne : φ ⟨g, hgP⟩ ≠ 1 := by
    intro h1
    apply hgx₀
    exact congrArg (fun f : MulAut A => (f ⟨x₀, hx₀A⟩).1) h1
  have hφ_pgroup : IsPGroup p φ.range :=
    hP.of_surjective φ.rangeRestrict φ.rangeRestrict_surjective
  have hφg_mem : φ ⟨g, hgP⟩ ∈ φ.range := ⟨⟨g, hgP⟩, rfl⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hφ_pgroup ⟨φ ⟨g, hgP⟩, hφg_mem⟩
  rw [Subgroup.orderOf_mk] at hk
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero] at hk
    exact hφg_ne (orderOf_eq_one_iff.mp hk)
  let h : P := ⟨g, hgP⟩ ^ (p ^ (k - 1))
  have hφh_ord : orderOf (φ h) = p := by
    change orderOf (φ (⟨g, hgP⟩ ^ (p ^ (k - 1)))) = p
    rw [map_pow, orderOf_pow, hk]
    have hdvd : p ^ (k - 1) ∣ p ^ k := Nat.pow_dvd_pow p (by omega)
    rw [Nat.gcd_eq_right hdvd]
    have hpow : p ^ k = p ^ (k - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hk_pos]
    rw [hpow, Nat.mul_div_cancel_left p (pow_pos hp.pos (k - 1))]
  have hφh_pow : (φ h) ^ p = 1 := hφh_ord ▸ pow_orderOf_eq_one (φ h)
  have hφh_ne1 : φ h ≠ 1 := fun h1 => hp.ne_one (by rw [← hφh_ord, h1, orderOf_one])
  -- View `W = Additive A` as a `ZMod q`-vector space and let `T` be the linear map induced by `φ h`.
  let : CommGroup A := commGroupOfIsMulCommutative hAcomm
  let : Module (ZMod q) (Additive A) := zmodModuleOfExpPrime hq hAexp
  let W := Additive A
  let T : W →ₗ[ZMod q] W :=
    { toFun := fun v => Additive.ofMul ((φ h) v.toMul)
      map_add' := fun u v => by
        change Additive.ofMul ((φ h) (u.toMul * v.toMul)) =
          Additive.ofMul ((φ h) u.toMul * (φ h) v.toMul)
        rw [map_mul]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply]
        have hsmul : ∀ (r : ZMod q) (w : W), r • w = r.val • w := fun _ _ => rfl
        rw [hsmul, hsmul]
        change Additive.ofMul ((φ h) (Additive.toMul (c.val • v))) =
          c.val • Additive.ofMul ((φ h) (Additive.toMul v))
        rw [toMul_nsmul, map_pow]; rfl }
  have hT_pow : T ^ p = 1 := by
    ext v
    have hiter : ∀ n : ℕ, (T ^ n) v = Additive.ofMul (((φ h) ^ n) v.toMul) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
        rfl
    rw [hiter, hφh_pow]; rfl
  -- Let `V = LinearMap.range (T - LinearMap.id)`.
  let D : W →ₗ[ZMod q] W := T - LinearMap.id
  let V : Submodule (ZMod q) W := LinearMap.range D
  have hV_ne_bot : V ≠ ⊥ := by
    intro hbot
    apply hφh_ne1
    ext z
    have hmem : D (Additive.ofMul z) ∈ (⊥ : Submodule (ZMod q) W) :=
      hbot ▸ LinearMap.mem_range_self D _
    rw [Submodule.mem_bot] at hmem
    change T (Additive.ofMul z) - Additive.ofMul z = 0 at hmem
    rw [sub_eq_zero] at hmem
    exact congrArg (fun w : W => w.toMul.1) hmem
  -- `V` is `T`-invariant and `T` fixes no nonzero vector in `V`!
  have hV_inv : ∀ v ∈ V, T v ∈ V := by
    rintro _ ⟨w, rfl⟩
    refine ⟨T w, ?_⟩
    change T (T w) - T w = T (T w - w)
    rw [map_sub]
  have hV_free : ∀ v ∈ V, T v = v → v = 0 := by
    rintro _ ⟨w, rfl⟩ hfix
    have hTpow_v : ∀ n : ℕ, (T ^ n) (D w) = D w := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
    have hsum1 : ∑ n ∈ Finset.range p, (T ^ n) (D w) = (p : ZMod q) • (D w) := by
      rw [Finset.sum_congr rfl (fun n _ => hTpow_v n), Finset.sum_const, Finset.card_range,
        Nat.cast_smul_eq_nsmul]
    have hsum2 : ∑ n ∈ Finset.range p, (T ^ n) (D w) = 0 := by
      have hterm : ∀ n : ℕ, (T ^ n) (D w) = (T ^ (n + 1)) w - (T ^ n) w := by
        intro n
        change (T ^ n) (T w - w) = (T ^ (n + 1)) w - (T ^ n) w
        rw [map_sub, pow_succ]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_range_sub (fun n => (T ^ n) w) p, hT_pow, pow_zero]
      simp
    have hpv : (p : ZMod q) • (D w) = 0 := hsum1.symm.trans hsum2
    have hp_ne0 : (p : ZMod q) ≠ 0 := by
      intro h0
      have hdvd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h0
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd).symm
    exact (smul_eq_zero.mp hpv).resolve_left hp_ne0
  -- Convert `V` back to a subgroup `B ≤ A` (hence `B_X ≤ X`), with `|B_X| = q ^ i`, `i ≥ 1`.
  have : Finite V := Subtype.finite
  have : Module.Finite (ZMod q) V := Module.Finite.of_finite
  set i := Module.finrank (ZMod q) V
  have hV_card : Nat.card V = q ^ i := by
    let bV := Module.finBasis (ZMod q) V
    have h1 : Nat.card V = Nat.card (Fin i → ZMod q) := Nat.card_congr bV.equivFun.toEquiv
    rwa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h1
  have hi_pos : 1 ≤ i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero] at hV_card
    have : Subsingleton V := (Nat.card_eq_one_iff_unique.mp hV_card).1
    apply hV_ne_bot
    rw [eq_bot_iff]
    intro v hv
    exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : V) 0)
  let B : Subgroup X :=
    { carrier := { z : X | ∃ hz : z ∈ A, Additive.ofMul (⟨z, hz⟩ : A) ∈ V }
      mul_mem' := fun {u v} ⟨hu, huV⟩ ⟨hv, hvV⟩ =>
        ⟨A.mul_mem hu hv, V.add_mem huV hvV⟩
      one_mem' := ⟨A.one_mem, V.zero_mem⟩
      inv_mem' := fun {u} ⟨hu, huV⟩ =>
        ⟨A.inv_mem hu, V.neg_mem huV⟩ }
  have hB_card : Nat.card B = q ^ i := by
    rw [← hV_card]
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨Additive.ofMul ⟨x.1, x.2.1⟩, x.2.2⟩
        invFun := fun v => ⟨v.1.toMul.1, v.1.toMul.2, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  -- `h` normalizes `B`, and `N₀ = Subgroup.zpowers (h.1 ^ p)` is central in `M = B ⊔ Subgroup.zpowers h.1`!
  have hh_norm_B : ∀ z ∈ B, h.1 * z * h.1⁻¹ ∈ B := by
    rintro z ⟨hzA, hzV⟩
    refine ⟨hAnorm.conj_mem z hzA h.1, ?_⟩
    exact hV_inv _ hzV
  let M : Subgroup X := B ⊔ Subgroup.zpowers h.1
  let B_M : Subgroup M := B.subgroupOf M
  have hB_M_norm : B_M.Normal := by
    constructor
    rintro ⟨z, _⟩ hzB ⟨m, hmM⟩
    change m * z * m⁻¹ ∈ B
    have hM_le : M ≤ Subgroup.normalizer B := by
      apply sup_le Subgroup.le_normalizer
      rw [Subgroup.zpowers_le, Subgroup.mem_normalizer_iff]
      intro w
      constructor
      · exact hh_norm_B w
      · intro hhw
        have hpow : ∀ n : ℕ, ∀ u ∈ B, h.1 ^ n * u * (h.1 ^ n)⁻¹ ∈ B := by
          intro n
          induction n with
          | zero => intro u hu; simpa using hu
          | succ n ih =>
            intro u hu
            rw [pow_succ']
            simpa [mul_assoc] using hh_norm_B _ (ih u hu)
        have hord := orderOf_pos h.1
        have h2 := hpow (orderOf h.1 - 1) (h.1 * w * h.1⁻¹) hhw
        have h3 : h.1 ^ (orderOf h.1 - 1) * (h.1 * w * h.1⁻¹) * (h.1 ^ (orderOf h.1 - 1))⁻¹ = w := by
          have h1 : h.1 ^ (orderOf h.1 - 1) * h.1 = 1 := by
            rw [← pow_succ, Nat.sub_add_cancel hord, pow_orderOf_eq_one]
          calc h.1 ^ (orderOf h.1 - 1) * (h.1 * w * h.1⁻¹) * (h.1 ^ (orderOf h.1 - 1))⁻¹
              = (h.1 ^ (orderOf h.1 - 1) * h.1) * w * (h.1 ^ (orderOf h.1 - 1) * h.1)⁻¹ := by group
            _ = 1 * w * 1⁻¹ := by rw [h1]
            _ = w := by group
        rwa [h3] at h2
    exact (Subgroup.mem_normalizer_iff.mp (hM_le hmM) z).mp hzB
  let h_M : M := ⟨h.1, Subgroup.mem_sup_right (Subgroup.mem_zpowers h.1)⟩
  let N₀ : Subgroup M := Subgroup.zpowers (h_M ^ p)
  have hN₀_central : N₀ ≤ Subgroup.center M := by
    rw [Subgroup.zpowers_le, Subgroup.mem_center_iff]
    rintro ⟨m, hmM⟩
    apply Subtype.ext
    change m * h.1 ^ p = h.1 ^ p * m
    -- `h^p` commutes with `h` AND centralizes `A` (hence `B`), so it commutes with all of `M = B ⊔ ⟨h⟩`.
    have hhp_cent_B : ∀ z ∈ B, h.1 ^ p * z = z * h.1 ^ p := by
      rintro z ⟨hzA, _⟩
      have h1 : (φ h ^ p) ⟨z, hzA⟩ = ⟨z, hzA⟩ := by rw [hφh_pow]; rfl
      rw [← map_pow] at h1
      have hval : h.1 ^ p * z * (h.1 ^ p)⁻¹ = z := congrArg Subtype.val h1
      calc h.1 ^ p * z = (h.1 ^ p * z * (h.1 ^ p)⁻¹) * h.1 ^ p := by group
        _ = z * h.1 ^ p := by rw [hval]
    have hM_le : M ≤ Subgroup.centralizer {h.1 ^ p} := by
      apply sup_le
      · intro z hzB
        rw [Subgroup.mem_centralizer_iff]
        intro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hhp_cent_B z hzB
      · rw [Subgroup.zpowers_le, Subgroup.mem_centralizer_iff]
        intro t ht; rw [Set.mem_singleton_iff.mp ht]
        exact (Commute.pow_left (Commute.refl h.1) p).eq
    exact (Subgroup.mem_centralizer_iff.mp (hM_le hmM) (h.1 ^ p) (Set.mem_singleton _)).symm
  have : N₀.Normal := Subgroup.normal_of_le_center hN₀_central
  -- Now form the section `S := M ⧸ N₀`, with normal `B' = B_M.map π` of order `q^i` and
  -- complement `C' = (zpowers h_M).map π` of order `p` acting freely on `B' \ {1}`!
  let S := M ⧸ N₀
  let π : M →* S := QuotientGroup.mk' N₀
  let B' : Subgroup S := B_M.map π
  have : B'.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective N₀)
  let C' : Subgroup S := (Subgroup.zpowers h_M).map π
  -- Check `B_M ⊓ N₀ = ⊥` (coprime `q`-group and `p`-group!).
  have hBN0 : B_M ⊓ N₀ = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨z, _⟩ ⟨hzB, hzN0⟩
    have hz_ord_q : orderOf z ∣ q ^ i := by
      have hzB' : z ∈ B := hzB
      rw [← hB_card, ← Subgroup.orderOf_mk z hzB']
      exact _root_.orderOf_dvd_natCard (⟨z, hzB'⟩ : B)
    have hz_ord_p : ∃ k', orderOf z = p ^ k' := by
      have hzP : z ∈ P := by
        obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hzN0
        have ht' : (h.1 ^ p) ^ t = z := congrArg Subtype.val ht
        rw [← ht']
        exact P.zpow_mem (P.pow_mem h.2 p) t
      have := IsPGroup.iff_orderOf.mp hP ⟨z, hzP⟩
      rwa [Subgroup.orderOf_mk] at this
    obtain ⟨k', hk'⟩ := hz_ord_p
    have hk'0 : k' = 0 := by
      by_contra hne0
      have hdvd : p ∣ q ^ i := dvd_trans (hk' ▸ dvd_pow_self p hne0) hz_ord_q
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))
    rw [hk'0, pow_zero] at hk'
    exact Subgroup.mem_bot.mpr (Subtype.ext (orderOf_eq_one_iff.mp hk'))
  have hB'_card : Nat.card B' = q ^ i := by
    let πB : B_M →* S := π.comp B_M.subtype
    have hinj : Function.Injective πB := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      rintro ⟨z, hzB⟩ hzker
      have hzN0 : z ∈ N₀ := (QuotientGroup.eq_one_iff z).mp hzker
      have hbot : z ∈ B_M ⊓ N₀ := ⟨hzB, hzN0⟩
      rw [hBN0, Subgroup.mem_bot] at hbot
      exact Subgroup.mem_bot.mpr (Subtype.ext hbot)
    have h1 : Nat.card B' = Nat.card B_M := by
      have heq_range : πB.range = B' := by
        ext s; simp [B', πB, MonoidHom.mem_range, Subgroup.mem_map]
      rw [← heq_range]
      exact Nat.card_congr (MulEquiv.ofBijective _ ⟨fun a b h => hinj (congrArg Subtype.val h),
        πB.rangeRestrict_surjective⟩).symm.toEquiv
    have h2 : Nat.card B_M = Nat.card B := by
      apply Nat.card_congr
      exact
        { toFun := fun ⟨⟨z, _⟩, hz⟩ => ⟨z, hz⟩
          invFun := fun ⟨z, hz⟩ => ⟨⟨z, Subgroup.mem_sup_left hz⟩, hz⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h1, h2, hB_card]
  have hB'_comm : IsMulCommutative B' := by
    refine ⟨⟨fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_⟩⟩
    obtain ⟨⟨a, _⟩, haB, rfl⟩ := hu
    obtain ⟨⟨b, _⟩, hbB, rfl⟩ := hv
    apply Subtype.ext
    change π ⟨a, _⟩ * π ⟨b, _⟩ = π ⟨b, _⟩ * π ⟨a, _⟩
    rw [← map_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    exact congrArg (fun x : A => x.1) (mul_comm' (⟨a, haB.1⟩ : A) ⟨b, hbB.1⟩)
  -- `C'` has order `p` (`π h_M ≠ 1` because `h_M` acts nontrivially on `B` while `N₀` acts trivially!).
  have hC'_card : Nat.card C' = p := by
    have hord_p : orderOf (π h_M) = p := by
      have hpow1 : (π h_M) ^ p = 1 := by
        rw [← map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers (h_M ^ p))
      have hne1 : π h_M ≠ 1 := by
        intro h1
        have hhN0 : h_M ∈ N₀ := (QuotientGroup.eq_one_iff h_M).mp h1
        have hcent : h_M ∈ Subgroup.center M := hN₀_central hhN0
        -- Then `h` centralizes `B`, so `T` acts trivially on `V`, contradicting `V ≠ ⊥` and `hV_free`!
        have hV_bot : V = ⊥ := by
          rw [eq_bot_iff]
          intro v hv
          apply hV_free v hv
          have hzB : v.toMul.1 ∈ B := ⟨v.toMul.2, hv⟩
          have hcomm : v.toMul.1 * h.1 = h.1 * v.toMul.1 :=
            congrArg Subtype.val (Subgroup.mem_center_iff.mp hcent
              ⟨v.toMul.1, Subgroup.mem_sup_left hzB⟩)
          have hconj : h.1 * v.toMul.1 * h.1⁻¹ = v.toMul.1 := by
            rw [← hcomm]; group
          exact congrArg Additive.ofMul (Subtype.ext hconj)
        exact hV_ne_bot hV_bot
      exact (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hpow1)).resolve_left
        (fun h1 => hne1 (orderOf_eq_one_iff.mp h1))
    have hC'_eq : C' = Subgroup.zpowers (π h_M) := by
      ext s
      simp only [C', Subgroup.mem_map, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, map_zpow π h_M t⟩
      · rintro ⟨t, rfl⟩; exact ⟨h_M ^ t, ⟨t, rfl⟩, map_zpow π h_M t⟩
    rw [hC'_eq, Nat.card_zpowers, hord_p]
  have hcomp_S : IsComplement' B' C' := by
    apply isComplement'_of_normal_inf_sup
    · rw [eq_bot_iff]
      rintro s ⟨hsB, hsC⟩
      have h1 : orderOf s ∣ q ^ i := by
        rw [← hB'_card, ← Subgroup.orderOf_mk s hsB]
        exact _root_.orderOf_dvd_natCard (⟨s, hsB⟩ : B')
      have h2 : orderOf s ∣ p := by
        rw [← hC'_card, ← Subgroup.orderOf_mk s hsC]
        exact _root_.orderOf_dvd_natCard (⟨s, hsC⟩ : C')
      have hcop_pq : Nat.Coprime p (q ^ i) := ((Nat.coprime_primes hp hq).mpr hne).pow_right i
      have hord1 : orderOf s = 1 :=
        Nat.eq_one_of_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd h2 h1)
      exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hord1)
    · rw [← Subgroup.map_sup]
      have hsup_M : B_M ⊔ Subgroup.zpowers h_M = ⊤ := by
        rw [eq_top_iff]
        rintro ⟨z, hzM⟩ _
        have hM_le : M ≤ (B_M ⊔ Subgroup.zpowers h_M).map M.subtype := by
          apply sup_le
          · intro b hb
            exact ⟨⟨b, Subgroup.mem_sup_left hb⟩, Subgroup.mem_sup_left hb, rfl⟩
          · rw [Subgroup.zpowers_le]
            exact ⟨h_M, Subgroup.mem_sup_right (Subgroup.mem_zpowers h_M), rfl⟩
        obtain ⟨y, hy, hyz⟩ := hM_le hzM
        have : y = ⟨z, hzM⟩ := Subtype.ext hyz
        exact this ▸ hy
      rw [hsup_M, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N₀)]
  have hcop_S : Nat.Coprime (Nat.card B') (Nat.card C') := by
    rw [hB'_card, hC'_card]
    exact ((Nat.coprime_primes hq hp).mpr hne.symm).pow_left i
  -- Check that every nonidentity element of `C'` acts freely on `B' \ {1}`!
  have hker_C' : (conjAction B' C').ker = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨c, hc⟩ hker
    by_contra hne1
    have hc_ne1 : c ≠ 1 := fun h => hne1 (Subgroup.mem_bot.mpr (Subtype.ext h))
    -- Since `|C'| = p` is prime, `zpowers c = C'`, so `π h_M ∈ zpowers c` acts trivially on `B'`!
    have hc_ord : orderOf c = p := by
      have hdvd : orderOf c ∣ p := by
        rw [← hC'_card, ← Subgroup.orderOf_mk c hc]
        exact _root_.orderOf_dvd_natCard (⟨c, hc⟩ : C')
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 => hc_ne1 (orderOf_eq_one_iff.mp h1))
    have hc_gen : Subgroup.zpowers (⟨c, hc⟩ : C') = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hc_ord, hC'_card])
    have hh_ker : (⟨π h_M, ⟨h_M, Subgroup.mem_zpowers h_M, rfl⟩⟩ : C') ∈ (conjAction B' C').ker := by
      have hmem : (⟨π h_M, ⟨h_M, Subgroup.mem_zpowers h_M, rfl⟩⟩ : C') ∈ Subgroup.zpowers (⟨c, hc⟩ : C') :=
        hc_gen.symm ▸ Subgroup.mem_top _
      obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
      rw [← ht]
      exact (conjAction B' C').ker.zpow_mem hker t
    -- Then `h_M` acts trivially on `B'`, hence on `B` (since `B_M → B'` is injective), contradicting `V ≠ ⊥`!
    apply hV_ne_bot
    rw [eq_bot_iff]
    intro v hv
    apply hV_free v hv
    have hzB : v.toMul.1 ∈ B := ⟨v.toMul.2, hv⟩
    let zM : M := ⟨v.toMul.1, Subgroup.mem_sup_left hzB⟩
    have hfix_S : π h_M * π zM * (π h_M)⁻¹ = π zM :=
      congrArg (fun f : MulAut B' => (f ⟨π zM, ⟨zM, hzB, rfl⟩⟩).1) hh_ker
    rw [← map_inv, ← map_mul, ← map_mul] at hfix_S
    have hmem_N0 : zM⁻¹ * (h_M * zM * h_M⁻¹) ∈ N₀ := QuotientGroup.eq.mp hfix_S.symm
    have hmem_BM : zM⁻¹ * (h_M * zM * h_M⁻¹) ∈ B_M :=
      B_M.mul_mem (B_M.inv_mem hzB) (hh_norm_B _ hzB)
    have hbot : zM⁻¹ * (h_M * zM * h_M⁻¹) ∈ B_M ⊓ N₀ := ⟨hmem_BM, hmem_N0⟩
    rw [hBN0, Subgroup.mem_bot] at hbot
    have hconj : h.1 * v.toMul.1 * h.1⁻¹ = v.toMul.1 := by
      have h1 : v.toMul.1⁻¹ * (h.1 * v.toMul.1 * h.1⁻¹) = 1 := congrArg Subtype.val hbot
      calc h.1 * v.toMul.1 * h.1⁻¹ = v.toMul.1 * (v.toMul.1⁻¹ * (h.1 * v.toMul.1 * h.1⁻¹)) := by group
        _ = v.toMul.1 * 1 := by rw [h1]
        _ = v.toMul.1 := mul_one _
    exact congrArg Additive.ofMul (Subtype.ext hconj)
  have hfree_S : ∀ c : C', c ∉ (conjAction B' C').ker → ∀ z : B', c.1 * z.1 * c.1⁻¹ = z.1 → z = 1 := by
    intro c hcK z hzfix
    rw [hker_C', Subgroup.mem_bot] at hcK
    have hc_ne1 : c.1 ≠ 1 := fun h => hcK (Subtype.ext h)
    have hc_ord : orderOf c = p := by
      have hdvd : orderOf c ∣ p := by rw [← hC'_card]; exact _root_.orderOf_dvd_natCard c
      exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (fun h1 => hcK (orderOf_eq_one_iff.mp h1))
    have hc_gen : Subgroup.zpowers c = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hc_ord, hC'_card])
    -- Since `c` fixes `z`, every element of `C' = zpowers c`, in particular `π h_M`, fixes `z`!
    have hmem : (⟨π h_M, ⟨h_M, Subgroup.mem_zpowers h_M, rfl⟩⟩ : C') ∈ Subgroup.zpowers c :=
      hc_gen.symm ▸ Subgroup.mem_top _
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hh_fix_z : π h_M * z.1 * (π h_M)⁻¹ = z.1 := by
      have h1 : (conjAction B' C' c) z = z := Subtype.ext hzfix
      have hinv : (conjAction B' C' c)⁻¹ z = z := by
        have := congrArg (fun a : B' => (conjAction B' C' c)⁻¹ a) h1
        simpa using this.symm
      have hpow : (conjAction B' C' (c ^ t)) z = z := by
        rw [map_zpow]
        clear ht hmem
        induction t with
        | zero => simp
        | succ n ih => rw [zpow_add_one, MulAut.mul_apply, h1, ih]
        | pred n ih => rw [zpow_sub_one, MulAut.mul_apply, hinv, ih]
      rw [ht] at hpow
      exact congrArg Subtype.val hpow
    obtain ⟨⟨b, hbM⟩, hbB, hbz⟩ := z.2
    have hfix_S : π h_M * π ⟨b, hbM⟩ * (π h_M)⁻¹ = π ⟨b, hbM⟩ := by
      simpa [hbz] using hh_fix_z
    rw [← map_inv, ← map_mul, ← map_mul] at hfix_S
    have hmem_N0 : (⟨b, hbM⟩ : M)⁻¹ * (h_M * ⟨b, hbM⟩ * h_M⁻¹) ∈ N₀ := QuotientGroup.eq.mp hfix_S.symm
    have hmem_BM : (⟨b, hbM⟩ : M)⁻¹ * (h_M * ⟨b, hbM⟩ * h_M⁻¹) ∈ B_M :=
      B_M.mul_mem (B_M.inv_mem hbB) (hh_norm_B b hbB)
    have hbot : (⟨b, hbM⟩ : M)⁻¹ * (h_M * ⟨b, hbM⟩ * h_M⁻¹) ∈ B_M ⊓ N₀ := ⟨hmem_BM, hmem_N0⟩
    rw [hBN0, Subgroup.mem_bot] at hbot
    have hconj : h.1 * b * h.1⁻¹ = b := by
      have h1 : b⁻¹ * (h.1 * b * h.1⁻¹) = 1 := congrArg Subtype.val hbot
      calc h.1 * b * h.1⁻¹ = b * (b⁻¹ * (h.1 * b * h.1⁻¹)) := by group
        _ = b * 1 := by rw [h1]
        _ = b := mul_one _
    have hb_eq1 : (⟨b, hbB.1⟩ : A) = 1 := by
      have := hV_free (Additive.ofMul ⟨b, hbB.1⟩) hbB.2 (congrArg Additive.ofMul (Subtype.ext hconj))
      exact this
    apply Subtype.ext
    rw [← hbz]
    have hb1 : (⟨b, hbM⟩ : M) = 1 := Subtype.ext (congrArg (fun x : A => x.1) hb_eq1)
    rw [hb1, map_one]; rfl
  -- Apply Eq. (7) to `S = B' ⋊ C'`!
  obtain ⟨hd_dvd, hclass_S⟩ := coprime_semidirect_single_free B' C' hcomp_S hcop_S hfree_S
  rw [hker_C', Subgroup.index_bot, hC'_card, hB'_card] at hd_dvd hclass_S
  have hp_dvd_qi : p ∣ q ^ i - 1 := dvd_trans hd_dvd (Nat.gcd_dvd_right _ _)
  have hC'_comm : IsMulCommutative C' :=
    letI : IsCyclic C' := isCyclic_of_prime_card hC'_card
    inferInstance
  have hclass_S_val : classNum S = p + (q ^ i - 1) / p := by
    rw [hclass_S, cf_classNum_eq_card_of_comm C', hC'_card, cf_classNum_eq_card_of_comm,
      Subgroup.card_bot, mul_one]
  have hS_card : Nat.card S = q ^ i * p := by
    rw [← hcomp_S.card_mul_card, hB'_card, hC'_card]
  -- Combine with the section bound `a * |S| ≤ t * k(S)`!
  have hsec_M : classNum X * Nat.card M ≤ classNum M * Nat.card X := classNum_subgroup_bound M
  have hsec_S : classNum M * Nat.card S ≤ classNum S * Nat.card M := classNum_quotient_bound N₀
  have hsec_XS : classNum X * Nat.card S ≤ classNum S * Nat.card X := by
    have hMpos : 0 < Nat.card M := Nat.card_pos
    apply Nat.le_of_mul_le_mul_right _ hMpos
    calc classNum X * Nat.card S * Nat.card M
        = (classNum X * Nat.card M) * Nat.card S := by ring
      _ ≤ (classNum M * Nat.card X) * Nat.card S := Nat.mul_le_mul_right _ hsec_M
      _ = (classNum M * Nat.card S) * Nat.card X := by ring
      _ ≤ (classNum S * Nat.card M) * Nat.card X := Nat.mul_le_mul_right _ hsec_S
      _ = classNum S * Nat.card X * Nat.card M := by ring
  have haS : a * Nat.card S ≤ t * classNum S := by
    have hXpos : 0 < Nat.card X := Nat.card_pos
    apply Nat.le_of_mul_le_mul_right _ hXpos
    calc a * Nat.card S * Nat.card X
        = (a * Nat.card X) * Nat.card S := by ring
      _ ≤ (t * classNum X) * Nat.card S := Nat.mul_le_mul_right _ hbound
      _ = t * (classNum X * Nat.card S) := by ring
      _ ≤ t * (classNum S * Nat.card X) := Nat.mul_le_mul_left _ hsec_XS
      _ = t * classNum S * Nat.card X := by ring
  have hineq : a * p ^ 2 * q ^ i ≤ t * (q ^ i + p ^ 2 - 1) := by
    have h1 : p * (a * (q ^ i * p)) ≤ p * (t * (p + (q ^ i - 1) / p)) := by
      rw [← hS_card, ← hclass_S_val]
      exact Nat.mul_le_mul_left p haS
    have h2 : p * (p + (q ^ i - 1) / p) = q ^ i + p ^ 2 - 1 := by
      rw [mul_add, Nat.mul_div_cancel' hp_dvd_qi, ← sq]
      have hq1 : 1 ≤ q ^ i := Nat.one_le_pow i q hq.pos
      omega
    calc a * p ^ 2 * q ^ i = p * (a * (q ^ i * p)) := by ring
      _ ≤ p * (t * (p + (q ^ i - 1) / p)) := h1
      _ = t * (p * (p + (q ^ i - 1) / p)) := by ring
      _ = t * (q ^ i + p ^ 2 - 1) := by rw [h2]
  have hqi_dvd_t : q ^ i ∣ t := dvd_trans (hB_card ▸ Subgroup.card_subgroup_dvd_card B) hdiv
  have hq_dvd_t : q ∣ t := dvd_trans (dvd_pow_self q (by omega)) hqi_dvd_t
  have hp_dvd_t : p ∣ t := by
    have hp_dvd_X : p ∣ Nat.card X := by
      have h1 : p ∣ Nat.card S := by rw [hS_card]; exact dvd_mul_left p _
      have h2 : Nat.card S ∣ Nat.card M := Subgroup.card_quotient_dvd_card N₀
      have h3 : Nat.card M ∣ Nat.card X := Subgroup.card_subgroup_dvd_card M
      exact dvd_trans h1 (dvd_trans h2 h3)
    exact dvd_trans hp_dvd_X hdiv
  exact ⟨hp, hq, hp_dvd_t, hq_dvd_t, hne, i, hi_pos, hqi_dvd_t, hp_dvd_qi, hineq⟩

/-- Every nontrivial finite solvable group has a minimal normal subgroup, which is an
elementary abelian `q`-group for some prime `q`. -/
lemma exists_elemAbelian_normal_subgroup {X : Type*} [Group X] [Finite X] [Group.IsSolvable X]
    [Nontrivial X] :
    ∃ (q : ℕ) (A : Subgroup X), q.Prime ∧ A.Normal ∧ A ≠ ⊥ ∧ IsMulCommutative A ∧
      ∀ a : A, a ^ q = 1 := by
  classical
  have hex : ∃ m : ℕ, 1 < m ∧ ∃ A : Subgroup X, A.Normal ∧ Nat.card A = m :=
    ⟨Nat.card X, Finite.one_lt_card, ⊤, inferInstance, Subgroup.card_top⟩
  let m := Nat.find hex
  obtain ⟨hm_gt, A, hAnorm, hAcard⟩ := Nat.find_spec hex
  have hAmin : ∀ K : Subgroup X, K.Normal → K < A → K = ⊥ := by
    intro K hKnorm hKlt
    by_contra hKne
    have hKgt : 1 < Nat.card K := one_lt_card_iff_ne_bot.mpr hKne
    have hKcard_lt : Nat.card K < m := by
      change Nat.card K < Nat.find hex
      rw [← hAcard]
      have hsub_ne : K.subgroupOf A ≠ ⊤ := by
        intro htop
        apply hKlt.ne
        apply le_antisymm hKlt.le
        intro a ha
        have : (⟨a, ha⟩ : A) ∈ K.subgroupOf A := htop ▸ Subgroup.mem_top _
        exact this
      have hidx_gt : 1 < (K.subgroupOf A).index := by
        have hpos : 0 < (K.subgroupOf A).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        have hne1 : (K.subgroupOf A).index ≠ 1 := fun h1 => hsub_ne (Subgroup.index_eq_one.mp h1)
        omega
      have hcard_eq : Nat.card (K.subgroupOf A) = Nat.card K := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨⟨a, _⟩, haK⟩ => ⟨a, haK⟩
            invFun := fun ⟨a, haK⟩ => ⟨⟨a, hKlt.le haK⟩, haK⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hlag := Subgroup.card_mul_index (K.subgroupOf A)
      rw [hcard_eq] at hlag
      nlinarith
    exact Nat.find_min hex hKcard_lt ⟨hKgt, K, hKnorm, rfl⟩
  have hAne : A ≠ ⊥ := one_lt_card_iff_ne_bot.mp (hAcard.symm ▸ hm_gt)
  -- `[A, A]` is characteristic in `A` hence normal in `X`, and strictly smaller than `A` by solvability.
  have hA_comm : IsMulCommutative A := by
    let D : Subgroup X := (_root_.commutator A).map A.subtype
    have hD_norm : D.Normal := by
      have hchar : (_root_.commutator A).Characteristic := Subgroup.derivedSeries_characteristic A 1
      constructor
      intro d hd g
      obtain ⟨a, ha, rfl⟩ := hd
      let φ : MulAut A := cf_conjAutNormal A g
      have hmem : φ a ∈ _root_.commutator A := by
        have := (Subgroup.characteristic_iff_map_eq.mp hchar φ)
        rw [← this]
        exact ⟨a, ha, rfl⟩
      exact ⟨φ a, hmem, rfl⟩
    have hD_lt : D < A := by
      apply lt_of_le_of_ne (Subgroup.map_subtype_le _)
      intro hDeq
      have htop : _root_.commutator A = ⊤ := by
        have := congrArg (Subgroup.comap A.subtype) hDeq
        rw [Subgroup.comap_map_eq_self_of_injective A.subtype_injective] at this
        ext a; simp [this]
      have hall : ∀ n : ℕ, Subgroup.derivedSeries A n = ⊤ := by
        intro n
        induction n with
        | zero => exact Subgroup.derivedSeries_zero A
        | succ n ih =>
          rw [Subgroup.derivedSeries_succ, ih]
          exact htop
      obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable A).solvable
      rw [hall n] at hn
      apply hAne
      rw [eq_bot_iff]
      intro a ha
      have : (⟨a, ha⟩ : A) ∈ (⊥ : Subgroup A) := hn ▸ Subgroup.mem_top _
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val (Subgroup.mem_bot.mp this))
    have hD_bot : D = ⊥ := hAmin D hD_norm hD_lt
    refine ⟨⟨fun a b => ?_⟩⟩
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ _root_.commutator A :=
      Subgroup.commutator_mem_commutator (mem_top a) (mem_top b)
    have hbot : (a * b * a⁻¹ * b⁻¹ : A).1 ∈ D := ⟨a * b * a⁻¹ * b⁻¹, hmem, rfl⟩
    rw [hD_bot, Subgroup.mem_bot] at hbot
    have h1 : a * b * a⁻¹ * b⁻¹ = 1 := Subtype.ext hbot
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [h1]
      _ = b * a := one_mul _
  -- Pick a prime `q ∣ Nat.card A`, and let `Aq = { a ∈ A | a ^ q = 1 }`.
  obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card A ≠ 1)
  have : Fact q.Prime := ⟨hq⟩
  let Aq_sub : Subgroup A :=
    { carrier := { a : A | a ^ q = 1 }
      mul_mem' := fun {a b} ha hb => by
        change (a * b) ^ q = 1
        rw [(show Commute a b from mul_comm' a b).mul_pow, ha, hb, one_mul]
      one_mem' := one_pow q
      inv_mem' := fun {a} ha => by
        change a⁻¹ ^ q = 1
        rw [inv_pow, ha, inv_one] }
  let Aq : Subgroup X := Aq_sub.map A.subtype
  have hAq_norm : Aq.Normal := by
    constructor
    rintro _ ⟨a, ha, rfl⟩ g
    let φ : MulAut A := cf_conjAutNormal A g
    refine ⟨φ a, ?_, rfl⟩
    change (φ a) ^ q = 1
    rw [← map_pow, ha, map_one]
  have hAq_ne_bot : Aq ≠ ⊥ := by
    have : Fintype A := Fintype.ofFinite A
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card q (Nat.card_eq_fintype_card (α := A) ▸ hq_dvd)
    intro hbot
    have ha_pow : a ^ q = 1 := ha ▸ pow_orderOf_eq_one a
    have hmem : a.1 ∈ Aq := ⟨a, ha_pow, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have ha1 : a = 1 := Subtype.ext hmem
    rw [ha1, orderOf_one] at ha
    exact hq.ne_one ha.symm
  have hAq_eq : Aq = A := by
    by_contra hne
    exact hAq_ne_bot (hAmin Aq hAq_norm (lt_of_le_of_ne (Subgroup.map_subtype_le _) hne))
  refine ⟨q, A, hq, hAnorm, hAne, hA_comm, fun a => ?_⟩
  have hmem : a.1 ∈ Aq := hAq_eq.symm ▸ a.2
  obtain ⟨b, hb, hba⟩ := hmem
  have hab : b = a := Subtype.ext hba
  exact hab ▸ hb

/-- General (section-inductive) form of **Section 2 Arrow Lemma (Part 1)**. -/
theorem arrow_of_not_normal_sylow_of_bound {X : Type u} [Group X] [Finite X] [Group.IsSolvable X]
    {p t a : ℕ} (hp : p.Prime) (P : Sylow p X) (hP : ¬ (P : Subgroup X).Normal)
    (hdiv : Nat.card X ∣ t) (hbound : a * Nat.card X ≤ t * classNum X) :
    ∃ q, HasArrow t a p q := by
  induction hn : Nat.card X using Nat.strong_induction_on generalizing X with
  | ind m ih =>
    have : Fact p.Prime := ⟨hp⟩
    have hnt : Nontrivial X := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      apply hP
      constructor
      intro g hg x
      exact (Subsingleton.elim (x * g * x⁻¹) g).symm ▸ hg
    obtain ⟨q, A, hq, hAnorm, hAne, hAcomm, hAexp⟩ := exists_elemAbelian_normal_subgroup (X := X)
    let π : X →* X ⧸ A := QuotientGroup.mk' A
    let PA_img : Subgroup (X ⧸ A) := (P : Subgroup X).map π
    have hPA_idx : ¬ p ∣ PA_img.index := by
      intro hdvd
      have h1 : PA_img.index ∣ (P : Subgroup X).index := by
        have hcomap : (PA_img.comap π).index = PA_img.index :=
          Subgroup.index_comap_of_surjective PA_img (QuotientGroup.mk'_surjective A)
        rw [← hcomap]
        exact Subgroup.index_dvd_of_le (Subgroup.le_comap_map π (P : Subgroup X))
      exact P.not_dvd_index (dvd_trans hdvd h1)
    let Pquot : Sylow p (X ⧸ A) := (P.isPGroup.map π).toSylow hPA_idx
    by_cases hnormQ : (Pquot : Subgroup (X ⧸ A)).Normal
    · -- `P ⊔ A` is normal in `X`.
      have hPA_norm : ((P : Subgroup X) ⊔ A).Normal := by
        have heq : (P : Subgroup X) ⊔ A = PA_img.comap π := by
          rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
        rw [heq]
        have hnorm_img : PA_img.Normal := by
          rwa [IsPGroup.toSylow_coe] at hnormQ
        exact hnorm_img.comap π
      by_cases hqp : q = p
      · -- `A` is a normal `p`-subgroup, so `A ≤ P`, hence `P = P ⊔ A ◁ X`, contradiction!
        subst hqp
        have hA_pgroup : IsPGroup q A := by
          rw [isPGroup_iff_pow_pow_eq_one]
          intro x; exact ⟨1, by rw [pow_one]; exact hAexp x⟩
        obtain ⟨Q, hAQ⟩ := hA_pgroup.exists_le_sylow
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq X Q P
        have hAP : A ≤ (P : Subgroup X) := by
          intro a ha
          have haQ : g⁻¹ * a * g ∈ (Q : Subgroup X) := hAQ (by simpa using hAnorm.conj_mem a ha g⁻¹)
          rw [← hg, Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def]
          exact ⟨g⁻¹ * a * g, haQ, by change g * (g⁻¹ * a * g) * g⁻¹ = a; group⟩
        have hsup_eq : (P : Subgroup X) ⊔ A = (P : Subgroup X) := sup_eq_left.mpr hAP
        exact absurd (hsup_eq ▸ hPA_norm) hP
      · -- `q ≠ p`: if `P` centralizes `A`, `P` is normal in `X`; otherwise apply the section lemma!
        by_cases hcent : ∃ g ∈ (P : Subgroup X), ∃ x ∈ A, g * x * g⁻¹ ≠ x
        · exact ⟨q, hasArrow_of_noncentral_action_on_elemAbelian hp hq (Ne.symm hqp)
            A hAexp (P : Subgroup X) P.isPGroup hcent hdiv hbound⟩
        · push Not at hcent
          exfalso
          apply hP
          have : Fact q.Prime := ⟨hq⟩
          have hA_pgroup : IsPGroup q A := by
            rw [isPGroup_iff_pow_pow_eq_one]
            intro x; exact ⟨1, by rw [pow_one]; exact hAexp x⟩
          have hPA_inf : A ⊓ (P : Subgroup X) = ⊥ := by
            rw [eq_bot_iff]
            intro z ⟨hzA, hzP⟩
            obtain ⟨k₁, hk₁⟩ := IsPGroup.iff_orderOf.mp hA_pgroup ⟨z, hzA⟩
            obtain ⟨k₂, hk₂⟩ := IsPGroup.iff_orderOf.mp P.isPGroup ⟨z, hzP⟩
            rw [Subgroup.orderOf_mk] at hk₁ hk₂
            have hk10 : k₁ = 0 := by
              by_contra hne0
              have hdvd : q ∣ p ^ k₂ := hk₂ ▸ hk₁ ▸ dvd_pow_self q hne0
              exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd))
            rw [hk10, pow_zero] at hk₁
            exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hk₁)
          constructor
          intro x hxP g
          have hgx_mem : g * x * g⁻¹ ∈ (A ⊔ (P : Subgroup X) : Subgroup X) := by
            rw [sup_comm]
            exact hPA_norm.conj_mem x (Subgroup.mem_sup_left hxP) g
          rw [← SetLike.mem_coe, Subgroup.normal_mul A (P : Subgroup X)] at hgx_mem
          obtain ⟨a₀, ha₀, p₀, hp₀, hmul⟩ := hgx_mem
          have hcomm_ap : p₀ * a₀ = a₀ * p₀ := by
            have h1 := hcent p₀ hp₀ a₀ ha₀
            calc p₀ * a₀ = (p₀ * a₀ * p₀⁻¹) * p₀ := by group
              _ = a₀ * p₀ := by rw [h1]
          obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp P.isPGroup ⟨x, hxP⟩
          rw [Subgroup.orderOf_mk] at hk
          have hgx_pow : (g * x * g⁻¹) ^ (p ^ k) = 1 := by
            have h1 : (g * x * g⁻¹) ^ (p ^ k) = g * x ^ (p ^ k) * g⁻¹ := by
              have := (map_pow (MulAut.conj g) x (p ^ k)).symm
              simp only [MulAut.conj_apply] at this
              exact this
            rw [h1, ← hk, pow_orderOf_eq_one]; group
          rw [← hmul, (show Commute a₀ p₀ from hcomm_ap.symm).mul_pow] at hgx_pow
          have ha_pow_mem : a₀ ^ (p ^ k) ∈ A ⊓ (P : Subgroup X) := by
            refine ⟨A.pow_mem ha₀ _, ?_⟩
            have hinv : a₀ ^ (p ^ k) = (p₀ ^ (p ^ k))⁻¹ := eq_inv_of_mul_eq_one_left hgx_pow
            rw [hinv]
            exact P.toSubgroup.inv_mem (P.toSubgroup.pow_mem hp₀ _)
          rw [hPA_inf, Subgroup.mem_bot] at ha_pow_mem
          have ha_pow_q : a₀ ^ q = 1 := congrArg Subtype.val (hAexp ⟨a₀, ha₀⟩)
          have hcop_pq : Nat.Coprime (p ^ k) q :=
            ((Nat.coprime_primes hp hq).mpr (Ne.symm hqp)).pow_left k
          have ha_ord1 : orderOf a₀ = 1 :=
            Nat.eq_one_of_dvd_one (hcop_pq.gcd_eq_one ▸
              Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ha_pow_mem) (orderOf_dvd_of_pow_eq_one ha_pow_q))
          have ha0_eq1 : a₀ = 1 := orderOf_eq_one_iff.mp ha_ord1
          have hmul' : a₀ * p₀ = g * x * g⁻¹ := hmul
          rw [← hmul', ha0_eq1, one_mul]
          exact hp₀
    · -- `Pquot` is NOT normal in `X ⧸ A`: induct!
      have hlt : Nat.card (X ⧸ A) < m := by
        rw [← hn, ← Subgroup.index_eq_card]
        have hlag := Subgroup.card_mul_index A
        have hAgt : 1 < Nat.card A := one_lt_card_iff_ne_bot.mpr hAne
        have hipos : 0 < A.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        nlinarith
      have hdivQ : Nat.card (X ⧸ A) ∣ t := dvd_trans (Subgroup.card_quotient_dvd_card A) hdiv
      have hboundQ : a * Nat.card (X ⧸ A) ≤ t * classNum (X ⧸ A) := by
        have hsec := classNum_quotient_bound A
        have hXpos : 0 < Nat.card X := Nat.card_pos
        apply Nat.le_of_mul_le_mul_right _ hXpos
        calc a * Nat.card (X ⧸ A) * Nat.card X
            = (a * Nat.card X) * Nat.card (X ⧸ A) := by ring
          _ ≤ (t * classNum X) * Nat.card (X ⧸ A) := Nat.mul_le_mul_right _ hbound
          _ = t * (classNum X * Nat.card (X ⧸ A)) := by ring
          _ ≤ t * (classNum (X ⧸ A) * Nat.card X) := Nat.mul_le_mul_left _ hsec
          _ = t * classNum (X ⧸ A) * Nat.card X := by ring
      exact ih (Nat.card (X ⧸ A)) hlt Pquot hnormQ hdivQ hboundQ rfl

/-- **Section 2 Arrow Lemma (Part 1)**: If a Sylow `p`-subgroup `P` of a finite solvable group `X`
is NOT normal in `X`, and `a ≤ classNum X`, then an arrow `p → q` leaves `p`. -/
theorem arrow_of_not_normal_sylow {X : Type*} [Group X] [Finite X] [Group.IsSolvable X]
    {p a : ℕ} (hp : p.Prime) (P : Sylow p X) (hP : ¬ (P : Subgroup X).Normal)
    (ha : a ≤ classNum X) :
    ∃ q, HasArrow (Nat.card X) a p q :=
  arrow_of_not_normal_sylow_of_bound hp P hP dvd_rfl (by
    rw [mul_comm (Nat.card X)]
    exact Nat.mul_le_mul_right (Nat.card X) ha)

/-- General (section-inductive) form of **Section 2 Arrow Lemma (Part 2)**. -/
theorem arrow_of_noncentral_abelian_normal_sylow_of_bound {X : Type*} [Group X] [Finite X]
    {q t a : ℕ} (hq : q.Prime) (Q : Sylow q X)
    [hQnorm : (Q : Subgroup X).Normal] [hQcomm : IsMulCommutative Q]
    (hnoncent : ¬ (Q : Subgroup X) ≤ Subgroup.center X)
    (hdiv : Nat.card X ∣ t) (hbound : a * Nat.card X ≤ t * classNum X) :
    ∃ p, HasArrow t a p q := by
  have : Fact q.Prime := ⟨hq⟩
  have hQcop : Nat.Coprime (Nat.card Q) (Q : Subgroup X).index := by
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp Q.isPGroup
    rw [hm]
    exact (hq.coprime_iff_not_dvd.mpr Q.not_dvd_index).pow_left m
  obtain ⟨H, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hQcop
  let ψ : H →* MulAut Q := conjAction (Q : Subgroup X) H
  -- `H` must act nontrivially on `Q` (otherwise `Q ≤ center X` since `Q` is abelian and `Q ⊔ H = ⊤`).
  have hψ_nontriv : ψ.range ≠ ⊥ := by
    intro hbot
    apply hnoncent
    intro z hzQ
    rw [Subgroup.mem_center_iff]
    intro x
    obtain ⟨⟨u, h⟩, hxu⟩ := (Subgroup.isComplement'_def.mp hcomp).2 x
    have hxu' : u.1 * h.1 = x := hxu
    have hzu : u.1 * z = z * u.1 := congrArg Subtype.val (mul_comm' u ⟨z, hzQ⟩)
    have hmem : ψ h ∈ (⊥ : Subgroup (MulAut Q)) := hbot ▸ ⟨h, rfl⟩
    rw [Subgroup.mem_bot] at hmem
    have hzh : h.1 * z * h.1⁻¹ = z :=
      congrArg (fun f : MulAut Q => (f ⟨z, hzQ⟩).1) hmem
    have hzh' : h.1 * z = z * h.1 := by
      calc h.1 * z = (h.1 * z * h.1⁻¹) * h.1 := by group
        _ = z * h.1 := by rw [hzh]
    calc x * z = u.1 * (h.1 * z) := by rw [← hxu', mul_assoc]
      _ = u.1 * (z * h.1) := by rw [hzh']
      _ = (u.1 * z) * h.1 := by group
      _ = (z * u.1) * h.1 := by rw [hzu]
      _ = z * x := by rw [← hxu', mul_assoc]
  have : Finite (MulAut Q) := Finite.of_injective (fun f : MulAut Q => (f : Q → Q)) DFunLike.coe_injective
  have hrange_gt1 : 1 < Nat.card ψ.range := one_lt_card_iff_ne_bot.mpr hψ_nontriv
  obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card ψ.range ≠ 1)
  have : Fact p.Prime := ⟨hp⟩
  have hrange_dvd_H : Nat.card ψ.range ∣ Nat.card H := by
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [← h1, ← Subgroup.index_eq_card]
    exact Subgroup.index_dvd_card ψ.ker
  have hp_ne_q : p ≠ q := by
    intro hEq
    subst hEq
    have hHcard : Nat.card H = (Q : Subgroup X).index := hcomp.symm.index_eq_card.symm
    exact Q.not_dvd_index (hHcard ▸ dvd_trans hp_dvd hrange_dvd_H)
  -- Pick a Sylow `p`-subgroup `P_H` of `H`; it acts nontrivially on `Q`, hence on `Q ⧸ frattini Q`!
  obtain ⟨P_H⟩ := Sylow.nonempty (p := p) (G := H)
  have hPH_nontriv : ∃ g ∈ (P_H : Subgroup H), ψ g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle : (P_H : Subgroup H) ≤ ψ.ker := fun g hg => hall g hg
    have hdvd_idx : ψ.ker.index ∣ (P_H : Subgroup H).index := Subgroup.index_dvd_of_le hle
    have hidx_eq : ψ.ker.index = Nat.card ψ.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    exact P_H.not_dvd_index (dvd_trans hp_dvd (hidx_eq ▸ hdvd_idx))
  obtain ⟨g₀, hg₀P, hψg₀⟩ := hPH_nontriv
  -- By the Frattini `q`-group automorphism lemma, `g₀` acts nontrivially on `Q ⧸ frattini Q`!
  have hfrat_nontriv : autToFrattiniQuot Q (ψ g₀) ≠ 1 := by
    intro h1
    have hker : ψ g₀ ∈ (autToFrattiniQuot Q).ker := h1
    obtain ⟨k₁, hk₁⟩ := IsPGroup.iff_orderOf.mp (isPGroup_ker_autToFrattiniQuot hq Q.isPGroup) ⟨ψ g₀, hker⟩
    rw [Subgroup.orderOf_mk] at hk₁
    have hmem_map : ψ g₀ ∈ (P_H : Subgroup H).map ψ := ⟨g₀, hg₀P, rfl⟩
    obtain ⟨k₂, hk₂⟩ := IsPGroup.iff_orderOf.mp (P_H.isPGroup.map ψ) ⟨ψ g₀, hmem_map⟩
    rw [Subgroup.orderOf_mk] at hk₂
    have hk20 : k₂ = 0 := by
      by_contra hne0
      have hdvd : p ∣ q ^ k₁ := hk₁ ▸ hk₂ ▸ dvd_pow_self p hne0
      exact hp_ne_q ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hdvd))
    rw [hk20, pow_zero] at hk₂
    exact hψg₀ (orderOf_eq_one_iff.mp hk₂)
  -- Quotient `X` by `Φ := (frattini Q).map Q.subtype` (normal in `X` since `frattini Q` is characteristic in `Q`).
  let Φ : Subgroup X := (frattini Q).map (Q : Subgroup X).subtype
  have hΦ_norm : Φ.Normal := by
    constructor
    rintro _ ⟨z, hzΦ, rfl⟩ x
    let cQ : MulAut Q := cf_conjAutNormal (Q : Subgroup X) x
    have hmem : cQ z ∈ frattini Q := by
      have := Subgroup.characteristic_iff_map_eq.mp (inferInstance : (frattini Q).Characteristic) cQ
      rw [← this]
      exact ⟨z, hzΦ, rfl⟩
    exact ⟨cQ z, hmem, rfl⟩
  let π : X →* X ⧸ Φ := QuotientGroup.mk' Φ
  let A : Subgroup (X ⧸ Φ) := (Q : Subgroup X).map π
  have : A.Normal := Subgroup.Normal.map inferInstance π (QuotientGroup.mk'_surjective Φ)
  -- `A ≃* Q ⧸ frattini Q` is elementary abelian of exponent `q`.
  let πQ : Q →* X ⧸ Φ := π.comp (Q : Subgroup X).subtype
  have hQ_ker : πQ.ker = frattini Q := by
    ext z
    change π z.1 = 1 ↔ z ∈ frattini Q
    rw [show π z.1 = QuotientGroup.mk z.1 from rfl, QuotientGroup.eq_one_iff]
    simp only [Φ, Subgroup.mem_map, Subgroup.coe_subtype]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have : w = z := Subtype.ext hwz
      exact this ▸ hw
    · intro hz; exact ⟨z, hz, rfl⟩
  have hA_equiv : (Q ⧸ frattini Q) ≃* A :=
    (QuotientGroup.quotientMulEquivOfEq hQ_ker).symm.trans
      ((QuotientGroup.quotientKerEquivRange πQ).trans
        (MulEquiv.subgroupCongr (by ext s; simp [A, πQ, MonoidHom.mem_range, Subgroup.mem_map])))
  obtain ⟨hQfrat_comm, hQfrat_exp⟩ := frattini_quotient_comm_and_pow_eq_one hq Q.isPGroup
  have hA_comm : IsMulCommutative A :=
    ⟨⟨fun u v => by
      have h1 := mul_comm' (hA_equiv.symm u) (hA_equiv.symm v)
      have h2 := congrArg hA_equiv h1
      simpa using h2⟩⟩
  have hA_exp : ∀ u : A, u ^ q = 1 := fun u => by
    have h1 := hQfrat_exp (hA_equiv.symm u)
    have h2 := congrArg hA_equiv h1
    simpa [map_pow] using h2
  -- Image `P'` of `P_H` in `X ⧸ Φ` is a `p`-group acting nontrivially on `A`!
  let P' : Subgroup (X ⧸ Φ) := ((P_H : Subgroup H).map H.subtype).map π
  have hP'_pgroup : IsPGroup p P' := (P_H.isPGroup.map H.subtype).map π
  have hnoncent_A : ∃ g ∈ P', ∃ u ∈ A, g * u * g⁻¹ ≠ u := by
    -- Extract `z : Q` whose image in `Q ⧸ frattini Q` is moved by `autToFrattiniQuot Q (ψ g₀)`.
    have hex : ∃ z : Q, autToFrattiniQuot Q (ψ g₀) (QuotientGroup.mk z) ≠ QuotientGroup.mk z := by
      by_contra hall
      push Not at hall
      apply hfrat_nontriv
      ext qz
      obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective qz
      exact hall z
    obtain ⟨z, hz⟩ := hex
    refine ⟨π g₀.1, ⟨g₀.1, ⟨g₀, hg₀P, rfl⟩, rfl⟩, π z.1, ⟨z.1, z.2, rfl⟩, ?_⟩
    intro heq
    apply hz
    rw [autToFrattiniQuot_apply_mk]
    apply QuotientGroup.eq.mpr
    have h1 : π (g₀.1 * z.1 * g₀.1⁻¹) = π z.1 := by
      simpa [map_mul, map_inv] using heq
    have hmemΦ : (g₀.1 * z.1 * g₀.1⁻¹)⁻¹ * z.1 ∈ Φ := QuotientGroup.eq.mp h1
    obtain ⟨w, hwΦ, hw_eq⟩ := hmemΦ
    have hw_sub : w = ((ψ g₀ z)⁻¹ * z) := Subtype.ext hw_eq
    exact hw_sub ▸ hwΦ
  have hdiv' : Nat.card (X ⧸ Φ) ∣ t := dvd_trans (Subgroup.card_quotient_dvd_card Φ) hdiv
  have hbound' : a * Nat.card (X ⧸ Φ) ≤ t * classNum (X ⧸ Φ) := by
    have hsec := classNum_quotient_bound Φ
    have hXpos : 0 < Nat.card X := Nat.card_pos
    apply Nat.le_of_mul_le_mul_right _ hXpos
    calc a * Nat.card (X ⧸ Φ) * Nat.card X
        = (a * Nat.card X) * Nat.card (X ⧸ Φ) := by ring
      _ ≤ (t * classNum X) * Nat.card (X ⧸ Φ) := Nat.mul_le_mul_right _ hbound
      _ = t * (classNum X * Nat.card (X ⧸ Φ)) := by ring
      _ ≤ t * (classNum (X ⧸ Φ) * Nat.card X) := Nat.mul_le_mul_left _ hsec
      _ = t * classNum (X ⧸ Φ) * Nat.card X := by ring
  exact ⟨p, hasArrow_of_noncentral_action_on_elemAbelian hp hq hp_ne_q A hA_exp P' hP'_pgroup
    hnoncent_A hdiv' hbound'⟩

/-- **Section 2 Arrow Lemma (Part 2)**: If an abelian normal Sylow `q`-subgroup `Q` of a finite
group `X` is NOT contained in `center X`, and `a ≤ classNum X`, then an arrow `p → q` enters `q`. -/
theorem arrow_of_noncentral_abelian_normal_sylow {X : Type*} [Group X] [Finite X]
    {q a : ℕ} (hq : q.Prime) (Q : Sylow q X)
    [hQnorm : (Q : Subgroup X).Normal] [hQcomm : IsMulCommutative Q]
    (hnoncent : ¬ (Q : Subgroup X) ≤ Subgroup.center X)
    (ha : a ≤ classNum X) :
    ∃ p, HasArrow (Nat.card X) a p q :=
  arrow_of_noncentral_abelian_normal_sylow_of_bound hq Q hnoncent dvd_rfl (by
    rw [mul_comm (Nat.card X)]
    exact Nat.mul_le_mul_right (Nat.card X) ha)

end ArrowLemma

/-! ## Section 3.3: Normal Sylow Subgroup of Order `p` or `p^2` Dichotomy -/

section NormalSylowDichotomy

/-- Any finite group of order `p ^ 2` (`p` prime) is abelian. -/
lemma isMulCommutative_of_card_eq_prime_sq {G : Type*} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card G = p ^ 2) :
    IsMulCommutative G := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : IsPGroup p G := IsPGroup.of_card hcard
  let Z := Subgroup.center G
  -- By the class equation (`IsPGroup.card_modEq_card_fixedPoints` on conjugation), `p ∣ |Z|`.
  have hp_dvd_Z : p ∣ Nat.card Z := by
    let : MulAction G G :=
      { smul := fun g x => g * x * g⁻¹
        one_smul := fun x => by change 1 * x * 1⁻¹ = x; group
        mul_smul := fun a b x => by change (a * b) * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹; group }
    have hmod := hpg.card_modEq_card_fixedPoints G
    have hfix : Nat.card (MulAction.fixedPoints G G) = Nat.card Z := by
      apply Nat.card_congr
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨x, Subgroup.mem_center_iff.mpr fun g => by
            have h1 : g * x * g⁻¹ = x := hx g
            calc g * x = (g * x * g⁻¹) * g := by group
              _ = x * g := by rw [h1]⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, fun g => by
            have h1 := Subgroup.mem_center_iff.mp hx g
            calc g * x * g⁻¹ = (x * g) * g⁻¹ := by rw [h1]
              _ = x := by group⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hfix, hcard] at hmod
    have h0 : p ^ 2 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self p (by norm_num))
    exact Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans h0)
  have hZ_dvd : Nat.card Z ∣ p ^ 2 := hcard ▸ Subgroup.card_subgroup_dvd_card Z
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hZ_dvd
  have hk_ne0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk_eq
    exact hp.not_dvd_one (hk_eq ▸ hp_dvd_Z)
  have hquot_cyc : IsCyclic (G ⧸ Z) := by
    have hidx : Nat.card (G ⧸ Z) = p ^ (2 - k) := by
      rw [← Subgroup.index_eq_card]
      have hlag := Subgroup.card_mul_index Z
      rw [hk_eq, hcard] at hlag
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
      rw [hlag, ← pow_add, Nat.add_sub_cancel' hk_le]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact isCyclic_of_prime_card (by simpa using hidx)
    · have h1 : Nat.card (G ⧸ Z) = 1 := by simpa using hidx
      have : Subsingleton (G ⧸ Z) := (Nat.card_eq_one_iff_unique.mp h1).1
      exact ⟨⟨1, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩
  -- If `G ⧸ Z` is cyclic, then `G` is abelian!
  obtain ⟨q₀, hq₀⟩ := hquot_cyc.exists_generator
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q₀
  refine ⟨⟨fun x y => ?_⟩⟩
  obtain ⟨m, hm⟩ := hq₀ (QuotientGroup.mk x)
  obtain ⟨n, hn⟩ := hq₀ (QuotientGroup.mk y)
  have hzm : (g ^ m)⁻¹ * x ∈ Z := QuotientGroup.eq.mp (by rwa [QuotientGroup.mk_zpow])
  have hzn : (g ^ n)⁻¹ * y ∈ Z := QuotientGroup.eq.mp (by rwa [QuotientGroup.mk_zpow])
  set zx := (g ^ m)⁻¹ * x
  set zy := (g ^ n)⁻¹ * y
  have hx : x = g ^ m * zx := by simp [zx]
  have hy : y = g ^ n * zy := by simp [zy]
  have hzx_comm : ∀ a : G, a * zx = zx * a := Subgroup.mem_center_iff.mp hzm
  have hzy_comm : ∀ a : G, a * zy = zy * a := Subgroup.mem_center_iff.mp hzn
  have hg_comm : g ^ m * g ^ n = g ^ n * g ^ m := by rw [← zpow_add, ← zpow_add, add_comm]
  calc x * y = g ^ m * zx * (g ^ n * zy) := by rw [hx, hy]
    _ = g ^ m * (zx * g ^ n) * zy := by group
    _ = g ^ m * (g ^ n * zx) * zy := by rw [← hzx_comm]
    _ = (g ^ m * g ^ n) * (zx * zy) := by group
    _ = (g ^ n * g ^ m) * (zy * zx) := by rw [hg_comm, hzx_comm]
    _ = g ^ n * (g ^ m * zy) * zx := by group
    _ = g ^ n * (zy * g ^ m) * zx := by rw [hzy_comm]
    _ = (g ^ n * zy) * (g ^ m * zx) := by group
    _ = y * x := by rw [hx, hy]

/-- In `GaloisField p 2` (for an odd prime `p`), every element of `ZMod p` has a square root. -/
lemma exists_sq_in_galoisField2 {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hodd : Odd p) (a : ZMod p) :
    ∃ δ : GaloisField p 2, δ ^ 2 = algebraMap (ZMod p) (GaloisField p 2) a := by
  classical
  let K := GaloisField p 2
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  by_cases ha : a = 0
  · subst ha; exact ⟨0, by simp⟩
  · have hia : ι a ≠ 0 := by
      intro h0
      exact ha ((RingHom.injective ι) (h0.trans (map_zero ι).symm))
    let u : Kˣ := Units.mk0 (ι a) hia
    have hK_card : Nat.card K = p ^ 2 := GaloisField.card p 2 (by norm_num)
    have hKu_card : Nat.card Kˣ = p ^ 2 - 1 := by
      have : Fintype K := Fintype.ofFinite K
      rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card, hK_card]
    obtain ⟨γ, hγ⟩ := (inferInstance : IsCyclic Kˣ).exists_generator
    have hγ_ord : orderOf γ = p ^ 2 - 1 := by
      rw [← hKu_card, ← Nat.card_zpowers]
      have htop : Subgroup.zpowers γ = ⊤ := by
        rw [eq_top_iff]; intro x _; exact hγ x
      rw [htop, Subgroup.card_top]
    obtain ⟨t, ht⟩ := hγ u
    -- Replace `t : ℤ` by `k : ℕ` using `orderOf γ`.
    have hex_nat : ∃ k : ℕ, γ ^ k = u := by
      have hord_pos : (0 : ℤ) < orderOf γ := Int.natCast_pos.mpr (orderOf_pos γ)
      let k := (t % (orderOf γ : ℤ)).toNat
      have hmod_nonneg : 0 ≤ t % (orderOf γ : ℤ) := Int.emod_nonneg t (ne_of_gt hord_pos)
      refine ⟨k, ?_⟩
      rw [← zpow_natCast, show (k : ℤ) = t % (orderOf γ : ℤ) from Int.toNat_of_nonneg hmod_nonneg]
      rw [← ht]
      have hdiv := Int.emod_add_mul_ediv t (orderOf γ : ℤ)
      calc γ ^ (t % (orderOf γ : ℤ))
          = γ ^ (t % (orderOf γ : ℤ)) * (γ ^ (orderOf γ : ℤ)) ^ (t / (orderOf γ : ℤ)) := by
            rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
        _ = γ ^ (t % (orderOf γ : ℤ) + (orderOf γ : ℤ) * (t / (orderOf γ : ℤ))) := by
            rw [← zpow_mul, ← zpow_add]
        _ = γ ^ t := by rw [hdiv]
    obtain ⟨k, hk⟩ := hex_nat
    -- Since `a ^ (p - 1) = 1` in `ZMod p`, `u ^ (p - 1) = 1`, so `(p^2 - 1) ∣ k * (p - 1)`,
    -- hence `(p + 1) ∣ k`, and since `p` is odd, `2 ∣ p + 1`, so `2 ∣ k`!
    have hu_pow : u ^ (p - 1) = 1 := by
      apply Units.ext
      change (ι a) ^ (p - 1) = 1
      rw [← map_pow, ZMod.pow_card_sub_one_eq_one ha, map_one]
    have hγ_pow : γ ^ (k * (p - 1)) = 1 := by rw [pow_mul, hk, hu_pow]
    have hdvd1 : p ^ 2 - 1 ∣ k * (p - 1) := by
      rw [← hγ_ord]; exact orderOf_dvd_of_pow_eq_one hγ_pow
    have hfact : p ^ 2 - 1 = (p + 1) * (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      zify [hp1, show 1 ≤ p ^ 2 from Nat.one_le_pow 2 p hp.pos]
      ring
    rw [hfact] at hdvd1
    have hp1_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
    have hdvd2 : p + 1 ∣ k := (Nat.mul_dvd_mul_iff_right hp1_pos).mp hdvd1
    have h2_dvd_p1 : 2 ∣ p + 1 := by
      obtain ⟨m, rfl⟩ := hodd
      exact ⟨m + 1, by ring⟩
    obtain ⟨m, hm⟩ := dvd_trans h2_dvd_p1 hdvd2
    refine ⟨(γ ^ m : Kˣ).1, ?_⟩
    have hsq : ((γ ^ m : Kˣ) ^ 2 : Kˣ) = u := by
      rw [← pow_mul, mul_comm, ← hm, hk]
    exact congrArg Units.val hsq

/-- In `GaloisField p 2`, the fixed points of Frobenius `x ↦ x ^ p` are precisely
the image of `ZMod p`. -/
lemma galoisField2_pow_p_eq_self_iff {p : ℕ} [Fact p.Prime] (hp : p.Prime) (x : GaloisField p 2) :
    x ^ p = x ↔ ∃ a : ZMod p, algebraMap (ZMod p) (GaloisField p 2) a = x := by
  let K := GaloisField p 2
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  constructor
  · intro hx
    classical
    have : Fintype K := Fintype.ofFinite K
    let f : Polynomial K := Polynomial.X ^ p - Polynomial.X
    have hf_deg : f.natDegree = p := by
      have hp_gt1 : 1 < p := hp.one_lt
      have hdeg1 : (Polynomial.X ^ p : Polynomial K).natDegree = p := Polynomial.natDegree_X_pow p
      have hdeg2 : (Polynomial.X : Polynomial K).natDegree = 1 := Polynomial.natDegree_X
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [hdeg1, hdeg2]; exact hp_gt1), hdeg1]
    have hf_ne : f ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hf_deg
      exact hp.ne_zero hf_deg.symm
    let S : Finset K := Finset.univ.filter (fun y : K => y ^ p = y)
    let Im : Finset K := Finset.univ.image ι
    have hIm_sub : Im ⊆ S := by
      intro y hy
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← map_pow, ZMod.pow_card]
    have hIm_card : Im.card = p := by
      rw [Finset.card_image_of_injective _ (RingHom.injective ι), Finset.card_univ, ZMod.card]
    have hS_sub_roots : S ⊆ f.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
      have hy' : y ^ p = y := (Finset.mem_filter.mp hy).2
      simp [f, hy']
    have hS_card_le : S.card ≤ p := by
      calc S.card ≤ f.roots.toFinset.card := Finset.card_le_card hS_sub_roots
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
        _ = p := hf_deg
    have hEq : Im = S := Finset.eq_of_subset_of_card_le hIm_sub (by rw [hIm_card]; exact hS_card_le)
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    rw [← hEq] at hxS
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxS
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    rw [← map_pow, ZMod.pow_card]

/-- **Section 3.3 Burnside fixed-point lemma**: if a finite group `L` of odd order (`|L| > 1`)
acts on a finite set `α` such that every `g ≠ 1` fixes exactly `2` points of `α`, then there
are exactly `2` global fixed points `x₁ ≠ x₂` of `L` in `α`. -/
lemma odd_group_two_fixed_points_has_two_global_fixed {L α : Type*}
    [Group L] [Finite L] [Finite α] [MulAction L α]
    (hodd : Odd (Nat.card L)) (hgt1 : 1 < Nat.card L)
    (htwo : ∀ g : L, g ≠ 1 → Nat.card { x : α // g • x = x } = 2) :
    ∃ x₁ x₂ : α, x₁ ≠ x₂ ∧ ∀ x : α, (∀ g : L, g • x = x) ↔ x = x₁ ∨ x = x₂ := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have : Fintype α := Fintype.ofFinite α
  let n := Fintype.card L
  have hn_eq : n = Nat.card L := (Nat.card_eq_fintype_card (α := L)).symm
  have hn_gt1 : 1 < n := hn_eq ▸ hgt1
  have hn_odd : Odd n := hn_eq ▸ hodd
  -- Count `Pairs = { (g, x) : L × α | g ≠ 1 ∧ g • x = x }` in two ways!
  let Pairs : Finset (L × α) := Finset.univ.filter (fun p : L × α => p.1 ≠ 1 ∧ p.1 • p.2 = p.2)
  -- Way 1: sum over `g ≠ 1`.
  have hway1 : Pairs.card = 2 * (n - 1) := by
    have hpairs_eq : Pairs.card = ∑ g : L, if g ≠ 1 then
        (Finset.univ.filter (fun x : α => g • x = x)).card else 0 := by
      calc Pairs.card
          = ∑ p : L × α, if p.1 ≠ 1 ∧ p.1 • p.2 = p.2 then 1 else 0 := by
            rw [Finset.card_filter]
        _ = ∑ g : L, ∑ x : α, if g ≠ 1 ∧ g • x = x then 1 else 0 := Fintype.sum_prod_type _
        _ = ∑ g : L, if g ≠ 1 then (Finset.univ.filter (fun x : α => g • x = x)).card else 0 := by
            refine Finset.sum_congr rfl (fun g _ => ?_)
            by_cases hg : g ≠ 1
            · rw [ite_eq_left_iff.mpr (fun h => absurd hg h), Finset.card_filter]
              refine Finset.sum_congr rfl (fun x _ => by simp [hg])
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]
              refine Finset.sum_eq_zero (fun x _ => by simp [hg])
    rw [hpairs_eq]
    have hterm : ∀ g : L, (if g ≠ 1 then (Finset.univ.filter (fun x : α => g • x = x)).card else 0) =
        if g ≠ 1 then 2 else 0 := by
      intro g
      split_ifs with hg
      · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, htwo g hg]
      · rfl
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have hcard_ne1 : (Finset.univ.filter (fun g : L => g ≠ 1)).card = n - 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L)) (p := fun g : L => g ≠ 1)
      have h2 : (Finset.univ.filter (fun g : L => ¬ g ≠ 1)).card = 1 := by
        have : Finset.univ.filter (fun g : L => ¬ g ≠ 1) = {1} := by ext g; simp
        rw [this, Finset.card_singleton]
      rw [h2, Finset.card_univ] at h1
      omega
    rw [hcard_ne1, mul_comm]
  -- Way 2: group by orbits `ω : MulAction.orbitRel.Quotient L α`.
  let Q := MulAction.orbitRel.Quotient L α
  have : Fintype Q := Fintype.ofFinite Q
  let orbSize (ω : Q) : ℕ := Fintype.card (MulAction.orbit L (Quotient.out ω))
  let stabSize (ω : Q) : ℕ := Fintype.card (MulAction.stabilizer L (Quotient.out ω))
  have horb_stab : ∀ ω : Q, orbSize ω * stabSize ω = n :=
    fun ω => MulAction.card_orbit_mul_card_stabilizer_eq_card_group L (Quotient.out ω)
  have horb_pos : ∀ ω : Q, 0 < orbSize ω := fun ω => Fintype.card_pos_iff.mpr
    ⟨⟨Quotient.out ω, MulAction.mem_orbit_self _⟩⟩
  have hstab_pos : ∀ ω : Q, 0 < stabSize ω := fun ω => Fintype.card_pos_iff.mpr
    ⟨⟨1, one_mem _⟩⟩
  have hway2 : Pairs.card = ∑ ω : Q, (n - orbSize ω) := by
    -- Sum over `x : α` first: each `x` contributes `|stab L x| - 1`.
    have hx_sum : Pairs.card = ∑ x : α, (Fintype.card (MulAction.stabilizer L x) - 1) := by
      calc Pairs.card
          = ∑ p : L × α, if p.1 ≠ 1 ∧ p.1 • p.2 = p.2 then 1 else 0 := by
            rw [Finset.card_filter]
        _ = ∑ x : α, ∑ g : L, if g ≠ 1 ∧ g • x = x then 1 else 0 := by
            rw [Fintype.sum_prod_type_right]
        _ = ∑ x : α, (Fintype.card (MulAction.stabilizer L x) - 1) := by
            refine Finset.sum_congr rfl (fun x _ => ?_)
            have h1 : (∑ g : L, if g ≠ 1 ∧ g • x = x then 1 else 0) + 1 =
                Fintype.card (MulAction.stabilizer L x) := by
              rw [Fintype.card_subtype]
              have hsplit : ∑ g : L, (if g • x = x then 1 else 0) =
                  (∑ g : L, if g ≠ 1 ∧ g • x = x then 1 else 0) +
                  (∑ g : L, if g = 1 ∧ g • x = x then 1 else 0) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl (fun g _ => ?_)
                by_cases hg : g = 1 <;> by_cases hgx : g • x = x <;> simp [hg, hgx]
              have h1term : ∑ g : L, (if g = 1 ∧ g • x = x then 1 else 0) = 1 := by
                rw [Finset.sum_eq_single (1 : L)]
                · simp
                · intro g _ hg; simp [hg]
                · intro h; exact absurd (Finset.mem_univ _) h
              have hcard_eq : (Finset.univ.filter (fun g : L => g ∈ MulAction.stabilizer L x)).card =
                  ∑ g : L, if g • x = x then 1 else 0 := by
                rw [Finset.card_filter]
                refine Finset.sum_congr rfl (fun g _ => by simp [MulAction.mem_stabilizer_iff])
              rw [hcard_eq, hsplit, h1term]
            omega
    rw [hx_sum]
    -- Group `∑ x : α` by orbit `qmap x : Q`!
    let qmap : α → Q := Quotient.mk''
    have hgroup : ∑ x : α, (Fintype.card (MulAction.stabilizer L x) - 1) =
        ∑ ω : Q, ∑ x ∈ Finset.univ.filter (fun x : α => qmap x = ω),
          (Fintype.card (MulAction.stabilizer L x) - 1) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := qmap) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hgroup]
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    have hconst : ∀ x ∈ Finset.univ.filter (fun x : α => qmap x = ω),
        Fintype.card (MulAction.stabilizer L x) = stabSize ω := by
      intro x hx
      have hrel : MulAction.orbitRel L α x (Quotient.out ω) :=
        Quotient.exact' ((Finset.mem_filter.mp hx).2.trans (Quotient.out_eq' ω).symm)
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp hrel
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨h, hh⟩ => ⟨g⁻¹ * h * g, by
            rw [MulAction.mem_stabilizer_iff] at hh ⊢
            rw [mul_smul, mul_smul, hh, inv_smul_smul]⟩
          invFun := fun ⟨h, hh⟩ => ⟨g * h * g⁻¹, by
            rw [MulAction.mem_stabilizer_iff] at hh ⊢
            rw [mul_smul, mul_smul, inv_smul_smul, hh]⟩
          left_inv := fun ⟨h, _⟩ => Subtype.ext (by group)
          right_inv := fun ⟨h, _⟩ => Subtype.ext (by group) }
    have hfilt_card : (Finset.univ.filter (fun x : α => qmap x = ω)).card = orbSize ω := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨x, hx⟩ => ⟨x, MulAction.orbitRel_apply.mp
            (Quotient.exact' (hx.trans (Quotient.out_eq' ω).symm))⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, (Quotient.sound' (MulAction.orbitRel_apply.mpr hx)).trans
            (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Finset.sum_congr rfl (fun x hx => congrArg (· - 1) (hconst x hx)),
      Finset.sum_const, hfilt_card, smul_eq_mul, Nat.mul_sub_left_distrib, horb_stab ω, mul_one]
  -- Now restrict the sum to `Ω' := { ω : Q | 1 < stabSize ω }`!
  let Ω' : Finset Q := Finset.univ.filter (fun ω : Q => 1 < stabSize ω)
  have hsum_Ω' : 2 * (n - 1) = ∑ ω ∈ Ω', (n - orbSize ω) := by
    rw [← hway1, hway2, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω : Q => 1 < stabSize ω)]
    have hzero : ∑ ω ∈ Finset.univ.filter (fun ω : Q => ¬ 1 < stabSize ω), (n - orbSize ω) = 0 := by
      apply Finset.sum_eq_zero
      intro ω hω
      have hs1 : stabSize ω = 1 := by
        have := hstab_pos ω; have := (Finset.mem_filter.mp hω).2; omega
      have ho : orbSize ω = n := by have := horb_stab ω; rw [hs1, mul_one] at this; exact this
      omega
    rw [hzero, add_zero]
  -- Every `ω ∈ Ω'` has `3 ≤ stabSize ω` (since `stabSize ω ∣ n`, `Odd n`, `1 < stabSize ω`),
  -- so `2 * n ≤ 3 * (n - orbSize ω)` and `n - orbSize ω ≤ n - 1`!
  have hlower : ∀ ω ∈ Ω', 2 * n ≤ 3 * (n - orbSize ω) := by
    intro ω hω
    have hs_gt1 : 1 < stabSize ω := (Finset.mem_filter.mp hω).2
    have hs_dvd : stabSize ω ∣ n := ⟨orbSize ω, by rw [mul_comm]; exact (horb_stab ω).symm⟩
    have hs_odd : Odd (stabSize ω) := hn_odd.of_dvd_nat hs_dvd
    have hs_ge3 : 3 ≤ stabSize ω := by
      obtain ⟨k, hk⟩ := hs_odd; omega
    have h3o : 3 * orbSize ω ≤ n := by
      calc 3 * orbSize ω ≤ stabSize ω * orbSize ω := Nat.mul_le_mul_right _ hs_ge3
        _ = n := by rw [mul_comm]; exact horb_stab ω
    omega
  have hupper : ∀ ω ∈ Ω', n - orbSize ω ≤ n - 1 := by
    intro ω _
    have := horb_pos ω; omega
  have hΩ'_le2 : Ω'.card ≤ 2 := by
    have h1 : Ω'.card * (2 * n) ≤ 3 * (2 * (n - 1)) := by
      calc Ω'.card * (2 * n) = ∑ _ω ∈ Ω', (2 * n) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ ω ∈ Ω', 3 * (n - orbSize ω) := Finset.sum_le_sum hlower
        _ = 3 * ∑ ω ∈ Ω', (n - orbSize ω) := by rw [Finset.mul_sum]
        _ = 3 * (2 * (n - 1)) := by rw [← hsum_Ω']
    by_contra hgt
    have h3 : 3 ≤ Ω'.card := by omega
    have h2 : 3 * (2 * n) ≤ Ω'.card * (2 * n) := Nat.mul_le_mul_right (2 * n) h3
    omega
  have hΩ'_ge2 : 2 ≤ Ω'.card := by
    have h1 : 2 * (n - 1) ≤ Ω'.card * (n - 1) := by
      calc 2 * (n - 1) = ∑ ω ∈ Ω', (n - orbSize ω) := hsum_Ω'
        _ ≤ ∑ _ω ∈ Ω', (n - 1) := Finset.sum_le_sum hupper
        _ = Ω'.card * (n - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hpos : 0 < n - 1 := by omega
    exact Nat.le_of_mul_le_mul_right h1 hpos
  have hΩ'_card : Ω'.card = 2 := le_antisymm hΩ'_le2 hΩ'_ge2
  obtain ⟨ω₁, ω₂, hωne, hΩ'_eq⟩ := Finset.card_eq_two.mp hΩ'_card
  have hsum2 : 2 * (n - 1) = (n - orbSize ω₁) + (n - orbSize ω₂) := by
    rw [hsum_Ω', hΩ'_eq, Finset.sum_pair hωne]
  have ho1_pos := horb_pos ω₁
  have ho2_pos := horb_pos ω₂
  have ho1_le : orbSize ω₁ ≤ n := by have := horb_stab ω₁; have := hstab_pos ω₁; nlinarith
  have ho2_le : orbSize ω₂ ≤ n := by have := horb_stab ω₂; have := hstab_pos ω₂; nlinarith
  have ho1_eq1 : orbSize ω₁ = 1 := by omega
  have ho2_eq1 : orbSize ω₂ = 1 := by omega
  let x₁ := Quotient.out ω₁
  let x₂ := Quotient.out ω₂
  have hx_ne : x₁ ≠ x₂ := fun h => hωne (by
    have h' : Quotient.out ω₁ = Quotient.out ω₂ := h
    rw [← Quotient.out_eq' ω₁, ← Quotient.out_eq' ω₂, h'])
  have hx1_fix : ∀ g : L, g • x₁ = x₁ := by
    intro g
    have hsub : Subsingleton (MulAction.orbit L x₁) :=
      Fintype.card_le_one_iff_subsingleton.mp (by change orbSize ω₁ ≤ 1; omega)
    exact congrArg Subtype.val (Subsingleton.elim ⟨g • x₁, MulAction.mem_orbit x₁ g⟩ ⟨x₁, MulAction.mem_orbit_self x₁⟩)
  have hx2_fix : ∀ g : L, g • x₂ = x₂ := by
    intro g
    have hsub : Subsingleton (MulAction.orbit L x₂) :=
      Fintype.card_le_one_iff_subsingleton.mp (by change orbSize ω₂ ≤ 1; omega)
    exact congrArg Subtype.val (Subsingleton.elim ⟨g • x₂, MulAction.mem_orbit x₂ g⟩ ⟨x₂, MulAction.mem_orbit_self x₂⟩)
  refine ⟨x₁, x₂, hx_ne, fun x => ⟨fun hxfix => ?_, fun h => by rcases h with rfl | rfl <;> assumption⟩⟩
  -- Pick any `g₀ ≠ 1` in `L`; `{ y | g₀ • y = y }` has size 2 and contains `x₁ ≠ x₂`, so `x ∈ {x₁, x₂}`!
  have hex_g : ∃ g₀ : L, g₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    have : Subsingleton L := ⟨fun a b => by rw [hall a, hall b]⟩
    have : Fintype.card L ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  obtain ⟨g₀, hg₀⟩ := hex_g
  let Fg : Finset α := Finset.univ.filter (fun y : α => g₀ • y = y)
  have hFg_card : Fg.card = 2 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]; exact htwo g₀ hg₀
  have hpair_sub : ({x₁, x₂} : Finset α) ⊆ Fg := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hy with rfl | rfl
    · exact hx1_fix g₀
    · exact hx2_fix g₀
  have hpair_card : ({x₁, x₂} : Finset α).card = 2 := Finset.card_pair hx_ne
  have hEq : ({x₁, x₂} : Finset α) = Fg := Finset.eq_of_subset_of_card_le hpair_sub (by omega)
  have hx_in : x ∈ ({x₁, x₂} : Finset α) := by
    rw [hEq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hxfix g₀⟩
  simpa using hx_in

/-- Concrete nonzero vectors in `K^2` and projective line `ℙ¹(K)` via determinant equivalence. -/
abbrev Vec2NZ (K : Type*) [Field K] := { v : Fin 2 → K // v ≠ 0 }

def projLineSetoid (K : Type*) [Field K] : Setoid (Vec2NZ K) where
  r u v := u.1 0 * v.1 1 = u.1 1 * v.1 0
  iseqv :=
    { refl := fun u => mul_comm _ _
      symm := fun {u v} h => by linear_combination -h
      trans := fun {u v w} h1 h2 => by
        by_cases hv0 : v.1 0 = 0
        · have hv1 : v.1 1 ≠ 0 := by
            intro hv1
            apply v.2; ext i; fin_cases i <;> assumption
          have hmul : v.1 1 * (u.1 0 * w.1 1) = v.1 1 * (u.1 1 * w.1 0) := by
            calc v.1 1 * (u.1 0 * w.1 1) = (u.1 0 * v.1 1) * w.1 1 := by ring
              _ = (u.1 1 * v.1 0) * w.1 1 := by rw [h1]
              _ = u.1 1 * (v.1 0 * w.1 1) := by ring
              _ = u.1 1 * (v.1 1 * w.1 0) := by rw [h2]
              _ = v.1 1 * (u.1 1 * w.1 0) := by ring
          exact mul_left_cancel₀ hv1 hmul
        · have hmul : v.1 0 * (u.1 0 * w.1 1) = v.1 0 * (u.1 1 * w.1 0) := by
            calc v.1 0 * (u.1 0 * w.1 1) = u.1 0 * (v.1 0 * w.1 1) := by ring
              _ = u.1 0 * (v.1 1 * w.1 0) := by rw [h2]
              _ = (u.1 0 * v.1 1) * w.1 0 := by ring
              _ = (u.1 1 * v.1 0) * w.1 0 := by rw [h1]
              _ = v.1 0 * (u.1 1 * w.1 0) := by ring
          exact mul_left_cancel₀ hv0 hmul }

abbrev ProjLine (K : Type*) [Field K] := Quotient (projLineSetoid K)

lemma projLine_mk_eq_iff {K : Type*} [Field K] (u v : Vec2NZ K) :
    (Quotient.mk (projLineSetoid K) u : ProjLine K) = Quotient.mk (projLineSetoid K) v ↔
      u.1 0 * v.1 1 = u.1 1 * v.1 0 :=
  Quotient.eq (r := projLineSetoid K)

/-- `GL (Fin 2) K` acts on `ProjLine K` by matrix-vector multiplication. -/
def mulVecNZ {K : Type*} [Field K] (A : GL (Fin 2) K) (v : Vec2NZ K) : Vec2NZ K :=
  ⟨A.1.mulVec v.1, fun h0 => v.2 (by
    have h1 : A.2.mulVec (A.1.mulVec v.1) = A.2.mulVec 0 := congrArg A.2.mulVec h0
    rw [Matrix.mulVec_mulVec, A.inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1)⟩

instance projLineMulAction {K : Type*} [Field K] : MulAction (GL (Fin 2) K) (ProjLine K) where
  smul A := Quotient.lift (fun v => Quotient.mk (projLineSetoid K) (mulVecNZ A v)) (fun u v huv => by
    apply Quotient.sound
    change u.1 0 * v.1 1 = u.1 1 * v.1 0 at huv
    change (A.1.mulVec u.1) 0 * (A.1.mulVec v.1) 1 = (A.1.mulVec u.1) 1 * (A.1.mulVec v.1) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) * huv)
  one_smul q := by
    induction q using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      change ((1 : Matrix (Fin 2) (Fin 2) K).mulVec v.1) 0 * v.1 1 =
        ((1 : Matrix (Fin 2) (Fin 2) K).mulVec v.1) 1 * v.1 0
      rw [Matrix.one_mulVec, mul_comm]
  mul_smul A B q := by
    induction q using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      change ((A.1 * B.1).mulVec v.1) 0 * (A.1.mulVec (B.1.mulVec v.1)) 1 =
        ((A.1 * B.1).mulVec v.1) 1 * (A.1.mulVec (B.1.mulVec v.1)) 0
      rw [Matrix.mulVec_mulVec, mul_comm]

lemma projLine_smul_mk {K : Type*} [Field K] (A : GL (Fin 2) K) (v : Vec2NZ K) :
    A • (Quotient.mk (projLineSetoid K) v : ProjLine K) =
      Quotient.mk (projLineSetoid K) (mulVecNZ A v) :=
  rfl

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by omega

/-- 2×2 Cramer's rule decomposition over any field. -/
lemma cramer2_decomp {K : Type*} [Field K] (v₁ v₂ w : Fin 2 → K)
    (hΔ : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 ≠ 0) :
    w = ((w 0 * v₂ 1 - w 1 * v₂ 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)) • v₁ +
        ((v₁ 0 * w 1 - v₁ 1 * w 0) / (v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0)) • v₂ := by
  ext i
  rcases fin2_cases i with rfl | rfl <;>
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ]
    ring

/-- If `u, v : Vec2NZ K` have `u ≈ v`, then `v` is a nonzero scalar multiple of `u`. -/
lemma projLine_eq_imp_exists_smul {K : Type*} [Field K] {u v : Vec2NZ K}
    (h : u.1 0 * v.1 1 = u.1 1 * v.1 0) :
    ∃ c : Kˣ, c.1 • u.1 = v.1 := by
  by_cases hu0 : u.1 0 = 0
  · have hu1 : u.1 1 ≠ 0 := by
      intro hu1; apply u.2; ext i; fin_cases i <;> assumption
    have hv0 : v.1 0 = 0 := by
      rw [hu0, zero_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hu1
    have hv1 : v.1 1 ≠ 0 := by
      intro hv1; apply v.2; ext i; fin_cases i <;> assumption
    refine ⟨Units.mk0 (v.1 1 / u.1 1) (div_ne_zero hv1 hu1), ?_⟩
    ext i; fin_cases i
    · simp [hu0, hv0]
    · simp [div_mul_cancel₀ _ hu1]
  · have hv0 : v.1 0 ≠ 0 := by
      intro hv0
      rw [hv0, mul_zero] at h
      have hv1 : v.1 1 = 0 := (mul_eq_zero.mp h).resolve_left hu0
      apply v.2; ext i; fin_cases i <;> assumption
    refine ⟨Units.mk0 (v.1 0 / u.1 0) (div_ne_zero hv0 hu0), ?_⟩
    ext i
    rcases fin2_cases i with rfl | rfl
    · simp [div_mul_cancel₀ _ hu0]
    · simp only [Units.val_mk0, Pi.smul_apply, smul_eq_mul]
      field_simp [hu0]
      linear_combination -h

/-- Ring homomorphism lifting `GL (Fin 2) (ZMod p) →* GL (Fin 2) (GaloisField p 2)`. -/
def glMapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    GL (Fin 2) R →* GL (Fin 2) S where
  toFun M :=
    { val := M.val.map f
      inv := M.inv.map f
      val_inv := by
        rw [← Matrix.map_mul, M.val_inv]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      inv_val := by
        rw [← Matrix.map_mul, M.inv_val]
        ext i j; fin_cases i <;> fin_cases j <;> simp }
  map_one' := by
    apply Units.ext
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' A B := by
    apply Units.ext
    change (A.val * B.val).map f = A.val.map f * B.val.map f
    exact Matrix.map_mul

/-- A matrix `M ∈ GL (Fin 2) (ZMod p)` fixes every point of `ProjLine (GaloisField p 2)`
if and only if `M` is scalar (`∃ s : ZMod p, M.1 = s • 1`). -/
lemma projLine_fix_all_iff_scalar {p : ℕ} [Fact p.Prime] (M : GL (Fin 2) (ZMod p)) :
    (∀ q : ProjLine (GaloisField p 2), glMapRingHom (algebraMap (ZMod p) (GaloisField p 2)) M • q = q) ↔
      ∃ s : ZMod p, M.val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  let K := GaloisField p 2
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  let A := glMapRingHom ι M
  constructor
  · intro hall
    let e1 : Vec2NZ K := ⟨![(1 : K), 0], fun h => one_ne_zero (congrFun h 0)⟩
    let e2 : Vec2NZ K := ⟨![(0 : K), 1], fun h => one_ne_zero (congrFun h 1)⟩
    let e12 : Vec2NZ K := ⟨![(1 : K), 1], fun h => one_ne_zero (congrFun h 0)⟩
    have h1 := (projLine_mk_eq_iff _ _).mp (hall (Quotient.mk (projLineSetoid K) e1))
    have h2 := (projLine_mk_eq_iff _ _).mp (hall (Quotient.mk (projLineSetoid K) e2))
    have h12 := (projLine_mk_eq_iff _ _).mp (hall (Quotient.mk (projLineSetoid K) e12))
    simp only [mulVecNZ, glMapRingHom, e1, e2, e12, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h12
    have hc : M.val 1 0 = 0 := RingHom.injective ι (by simpa [map_zero] using h1.symm)
    have hb : M.val 0 1 = 0 := RingHom.injective ι (by simpa [map_zero] using h2)
    have had : M.val 0 0 = M.val 1 1 := RingHom.injective ι (by
      have h12' : ι (M.val 0 0) + ι (M.val 0 1) = ι (M.val 1 0) + ι (M.val 1 1) := h12
      rw [hb, hc, map_zero, add_zero, zero_add] at h12'
      exact h12')
    refine ⟨M.val 0 0, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, had]
  · rintro ⟨s, hs⟩ q
    induction q using Quotient.inductionOn with
    | h v =>
      apply Quotient.sound
      change (A.val.mulVec v.1) 0 * v.1 1 = (A.val.mulVec v.1) 1 * v.1 0
      have hA : A.val = (ι s) • (1 : Matrix (Fin 2) (Fin 2) K) := by
        change M.val.map ι = _
        rw [hs]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      rw [hA, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp [Pi.smul_apply, smul_eq_mul]; ring

/-- Every nonscalar `M ∈ GL (Fin 2) (ZMod p)` of order coprime to `p` (`p` odd prime) fixes
**exact 2** points of `ProjLine (GaloisField p 2)`. -/
lemma projLine_card_fixed_eq_two_of_nonscalar {p : ℕ} [Fact p.Prime] (hp : p.Prime) (hodd : Odd p)
    (M : GL (Fin 2) (ZMod p)) (hcop : Nat.Coprime (orderOf M) p)
    (hnonscalar : ¬ ∃ s : ZMod p, M.val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) :
    Nat.card { q : ProjLine (GaloisField p 2) //
      glMapRingHom (algebraMap (ZMod p) (GaloisField p 2)) M • q = q } = 2 := by
  classical
  let K := GaloisField p 2
  let ι : ZMod p →+* K := algebraMap (ZMod p) K
  let A := glMapRingHom ι M
  have h2_ne0 : (2 : K) ≠ 0 := by
    intro h0
    have h2z : (2 : ZMod p) = 0 := RingHom.injective ι (by rw [map_ofNat, map_zero]; exact h0)
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
    obtain ⟨m, hm⟩ := hodd; omega
  let a : K := ι (M.val 0 0)
  let b : K := ι (M.val 0 1)
  let c : K := ι (M.val 1 0)
  let d : K := ι (M.val 1 1)
  have hA00 : A.val 0 0 = a := rfl
  have hA01 : A.val 0 1 = b := rfl
  have hA10 : A.val 1 0 = c := rfl
  have hA11 : A.val 1 1 = d := rfl
  -- Discriminant `Δ = (a - d)^2 + 4 b c` is a square `δ^2` in `K`.
  let Δ_z : ZMod p := (M.val 0 0 - M.val 1 1) ^ 2 + 4 * M.val 0 1 * M.val 1 0
  obtain ⟨δ, hδ⟩ := exists_sq_in_galoisField2 hp hodd Δ_z
  have hδ_sq : δ ^ 2 = (a - d) ^ 2 + 4 * b * c := by
    simp only [Δ_z, map_add, map_sub, map_mul, map_pow, map_ofNat] at hδ
    exact hδ
  -- If `δ = 0`, then `N := A.val - λ • 1` satisfies `N^2 = 0`, hence `A^p = λ^p • 1` is scalar,
  -- contradicting `Nat.Coprime (orderOf M) p` and `hnonscalar`!
  have hδ_ne0 : δ ≠ 0 := by
    intro hδ0
    rw [hδ0, zero_pow (by norm_num)] at hδ_sq
    let lam : K := (a + d) / 2
    let N : Matrix (Fin 2) (Fin 2) K := A.val - lam • 1
    have hN_sq : N * N = 0 := by
      ext i j
      rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl
      · simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_zero, sub_zero, Matrix.zero_apply,
          hA00, hA01, hA10, lam, ite_true, ite_false, one_ne_zero, zero_ne_one, mul_one]
        field_simp [h2_ne0]; linear_combination -hδ_sq
      · simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_zero, sub_zero, Matrix.zero_apply,
          hA00, hA01, hA11, lam, ite_true, ite_false, zero_ne_one, mul_one]
        field_simp [h2_ne0]; ring
      · simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_zero, sub_zero, Matrix.zero_apply,
          hA00, hA10, hA11, lam, ite_true, ite_false, one_ne_zero, mul_one]
        field_simp [h2_ne0]; ring
      · simp only [N, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, mul_zero, sub_zero, Matrix.zero_apply,
          hA01, hA10, hA11, lam, ite_true, ite_false, one_ne_zero, zero_ne_one, mul_one]
        field_simp [h2_ne0]; linear_combination -hδ_sq
    have hA_pow : ∀ k : ℕ, A.val ^ k = (lam ^ k) • (1 : Matrix (Fin 2) (Fin 2) K) +
        ((k : K) * lam ^ (k - 1)) • N := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hdecomp : A.val = lam • 1 + N := by simp [N]
        rw [pow_succ, ih, hdecomp]
        cases k with
        | zero => simp
        | succ k' =>
          have hsub1 : k' + 1 - 1 = k' := rfl
          have hsub2 : k' + 1 + 1 - 1 = k' + 1 := rfl
          rw [hsub1, hsub2]
          have h1 : (lam ^ (k' + 1) • (1 : Matrix (Fin 2) (Fin 2) K) +
              ((↑(k' + 1) : K) * lam ^ k') • N) * (lam • 1 + N) =
              (lam ^ (k' + 1) * lam) • (1 : Matrix (Fin 2) (Fin 2) K) +
              (lam ^ (k' + 1) + (↑(k' + 1) : K) * lam ^ k' * lam) • N +
              ((↑(k' + 1) : K) * lam ^ k') • (N * N) := by
            simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
              smul_smul, add_smul]
            rw [mul_comm lam (lam ^ (k' + 1)), mul_comm lam ((↑(k' + 1) : K) * lam ^ k')]
            abel
          rw [h1, hN_sq, smul_zero, add_zero]
          congr 1
          congr 1
          rw [pow_succ]; push_cast; ring
    have hAp_scalar : A.val ^ p = (lam ^ p) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [hA_pow p, CharP.cast_eq_zero K p, zero_mul, zero_smul, add_zero]
    -- Hence `M ^ p` fixes every point of `ProjLine K`, AND `M ^ (orderOf M) = 1` fixes every point!
    -- Since `Nat.Coprime (orderOf M) p`, Bézout gives `M` fixes every point, contradicting `hnonscalar`!
    have hMp_fix : ∀ q : ProjLine K, (A ^ p) • q = q := by
      intro q
      induction q using Quotient.inductionOn with
      | h v =>
        apply Quotient.sound
        change ((A ^ p).val.mulVec v.1) 0 * v.1 1 = ((A ^ p).val.mulVec v.1) 1 * v.1 0
        have hval : (A ^ p).val = A.val ^ p := Units.val_pow_eq_pow_val A p
        rw [hval, hAp_scalar, Matrix.smul_mulVec, Matrix.one_mulVec]
        simp [Pi.smul_apply, smul_eq_mul]; ring
    have hMord_fix : ∀ q : ProjLine K, (A ^ orderOf M) • q = q := by
      intro q
      have h1 : A ^ orderOf M = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
      rw [h1, one_smul]
    -- Use `Nat.gcdA / Nat.gcdB` on `orderOf M` and `p` to conclude `A • q = q` for all `q`!
    have hA_fix_all : ∀ q : ProjLine K, A • q = q := by
      let m := orderOf M
      have hbez : (m : ℤ) * m.gcdA p + (p : ℤ) * m.gcdB p = 1 := by
        have := Nat.gcd_eq_gcd_ab m p; rw [hcop.gcd_eq_one] at this; push_cast at this; linarith
      have hpow_z : ∀ (B : GL (Fin 2) K), (∀ q : ProjLine K, B • q = q) →
          ∀ (t : ℤ) (q : ProjLine K), (B ^ t) • q = q := by
        intro B hB t
        have hBinv : ∀ q : ProjLine K, B⁻¹ • q = q := fun q => by
          have := congrArg (B⁻¹ • ·) (hB q)
          simpa [inv_smul_smul] using this.symm
        induction t with
        | zero => intro q; simp
        | succ n ih => intro q; rw [zpow_add_one, mul_smul, ih, hB]
        | pred n ih => intro q; rw [zpow_sub_one, mul_smul, ih, hBinv]
      intro q
      calc A • q = (A ^ (1 : ℤ)) • q := by rw [zpow_one]
        _ = (A ^ ((m : ℤ) * m.gcdA p + (p : ℤ) * m.gcdB p)) • q := by rw [hbez]
        _ = ((A ^ m) ^ (m.gcdA p) * (A ^ p) ^ (m.gcdB p)) • q := by
          rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = q := by rw [mul_smul, hpow_z (A ^ p) hMp_fix _ q, hpow_z (A ^ m) hMord_fix _ q]
    exact hnonscalar ((projLine_fix_all_iff_scalar M).mp hA_fix_all)
  -- Now `δ ≠ 0`: construct the two distinct eigenvalues `λ₁ ≠ λ₂` and eigenvectors `v₁, v₂ : Vec2NZ K`!
  let lam1 : K := (a + d + δ) / 2
  let lam2 : K := (a + d - δ) / 2
  have hlam_ne : lam1 ≠ lam2 := by
    intro h
    have : δ = 0 := by
      have h1 : a + d + δ = a + d - δ := by
        have := congrArg (· * 2) h
        simpa [lam1, lam2, div_mul_cancel₀ _ h2_ne0] using this
      have h2 : 2 * δ = 0 := by linear_combination h1
      exact (mul_eq_zero.mp h2).resolve_left h2_ne0
    exact hδ_ne0 this
  have hchar1 : lam1 ^ 2 - (a + d) * lam1 + (a * d - b * c) = 0 := by
    simp only [lam1]; field_simp [h2_ne0]; linear_combination hδ_sq
  have hchar2 : lam2 ^ 2 - (a + d) * lam2 + (a * d - b * c) = 0 := by
    simp only [lam2]; field_simp [h2_ne0]; linear_combination hδ_sq
  -- Build two linearly independent eigenvectors `(v₁, μ₁)` and `(v₂, μ₂)` with `μ₁ ≠ μ₂`!
  have hex_eig : ∃ (v₁ v₂ : Vec2NZ K) (μ₁ μ₂ : K), μ₁ ≠ μ₂ ∧
      v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0 ≠ 0 ∧
      A.val.mulVec v₁.1 = μ₁ • v₁.1 ∧ A.val.mulVec v₂.1 = μ₂ • v₂.1 := by
    by_cases hb : b = 0
    · have had_ne : a - d ≠ 0 := by
        intro h0
        rw [hb, mul_zero, zero_mul, add_zero, h0, zero_pow (by norm_num)] at hδ_sq
        exact hδ_ne0 (sq_eq_zero_iff.mp hδ_sq)
      let v₁ : Vec2NZ K := ⟨![(0 : K), 1], fun h => one_ne_zero (congrFun h 1)⟩
      let v₂ : Vec2NZ K := ⟨![a - d, c], fun h => had_ne (congrFun h 0)⟩
      refine ⟨v₁, v₂, d, a, fun h => had_ne (sub_eq_zero.mpr h.symm), ?_, ?_, ?_⟩
      · simp [v₁, v₂]; exact sub_ne_zero.mpr (fun h => had_ne (sub_eq_zero.mpr h.symm))
      · ext i; fin_cases i <;>
          simp [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hA10, hA11, hb]
      · ext i; fin_cases i
        · simp [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hb]
        · simp [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]; ring
    · let v₁ : Vec2NZ K := ⟨![b, lam1 - a], fun h => hb (congrFun h 0)⟩
      let v₂ : Vec2NZ K := ⟨![b, lam2 - a], fun h => hb (congrFun h 0)⟩
      refine ⟨v₁, v₂, lam1, lam2, hlam_ne, ?_, ?_, ?_⟩
      · simp only [v₁, v₂, Matrix.cons_val_zero, Matrix.cons_val_one]
        have h1 : b * (lam2 - a) - (lam1 - a) * b = b * (lam2 - lam1) := by ring
        rw [h1]
        exact mul_ne_zero hb (sub_ne_zero.mpr hlam_ne.symm)
      · ext i; fin_cases i
        · simp [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]; ring
        · simp [v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]
          linear_combination -hchar1
      · ext i; fin_cases i
        · simp [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01]; ring
        · simp [v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11]
          linear_combination -hchar2
  obtain ⟨v₁, v₂, μ₁, μ₂, hμ_ne, hdet_ne, hv₁_eig, hv₂_eig⟩ := hex_eig
  let q₁ : ProjLine K := Quotient.mk (projLineSetoid K) v₁
  let q₂ : ProjLine K := Quotient.mk (projLineSetoid K) v₂
  have hq_ne : q₁ ≠ q₂ := fun h => hdet_ne (sub_eq_zero.mpr ((projLine_mk_eq_iff v₁ v₂).mp h))
  have hfix_iff : ∀ q : ProjLine K, A • q = q ↔ q = q₁ ∨ q = q₂ := by
    intro q
    induction q using Quotient.inductionOn with
    | h w =>
      constructor
      · intro hfix
        have hrel : (A.val.mulVec w.1) 0 * w.1 1 = (A.val.mulVec w.1) 1 * w.1 0 :=
          (projLine_mk_eq_iff _ _).mp hfix
        obtain ⟨μu, hμu⟩ := projLine_eq_imp_exists_smul (u := w) (v := mulVecNZ A w)
          (by change w.1 0 * (A.val.mulVec w.1) 1 = w.1 1 * (A.val.mulVec w.1) 0; linear_combination -hrel)
        have hμu' : μu.1 • w.1 = A.val.mulVec w.1 := hμu
        -- Express `w = α • v₁ + β • v₂` by 2×2 Cramer's rule!
        let Δ := v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0
        let α := (w.1 0 * v₂.1 1 - w.1 1 * v₂.1 0) / Δ
        let β := (v₁.1 0 * w.1 1 - v₁.1 1 * w.1 0) / Δ
        have hw_comb : w.1 = α • v₁.1 + β • v₂.1 := cramer2_decomp v₁.1 v₂.1 w.1 hdet_ne
        have hAw : A.val.mulVec w.1 = (α * μ₁) • v₁.1 + (β * μ₂) • v₂.1 := by
          rw [hw_comb, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₁_eig, hv₂_eig,
            smul_smul, smul_smul]
        have hdiff : (α * (μ₁ - μu.1)) • v₁.1 + (β * (μ₂ - μu.1)) • v₂.1 = 0 := by
          have h1 : (α * μ₁) • v₁.1 + (β * μ₂) • v₂.1 = (α * μu.1) • v₁.1 + (β * μu.1) • v₂.1 := by
            rw [← hAw, ← hμu', hw_comb, smul_add, smul_smul, smul_smul, mul_comm μu.1 α, mul_comm μu.1 β]
          ext i
          have hi := congrFun h1 i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          linear_combination hi
        have hd0 := congrFun hdiff 0
        have hd1 := congrFun hdiff 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hd0 hd1
        have hα_zero : α * (μ₁ - μu.1) = 0 := by
          have hmul : α * (μ₁ - μu.1) * Δ = 0 := by
            simp only [Δ]; linear_combination v₂.1 1 * hd0 - v₂.1 0 * hd1
          exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
        have hβ_zero : β * (μ₂ - μu.1) = 0 := by
          have hmul : β * (μ₂ - μu.1) * Δ = 0 := by
            simp only [Δ]; linear_combination v₁.1 0 * hd1 - v₁.1 1 * hd0
          exact (mul_eq_zero.mp hmul).resolve_right hdet_ne
        rcases mul_eq_zero.mp hα_zero with hα0 | hμ1
        · right
          apply Quotient.sound
          change w.1 0 * v₂.1 1 = w.1 1 * v₂.1 0
          rw [hw_comb, hα0, zero_smul, zero_add]
          simp [Pi.smul_apply, smul_eq_mul]; ring
        · left
          have hμ2_ne : μ₂ - μu.1 ≠ 0 := by
            intro h2; exact hμ_ne ((sub_eq_zero.mp hμ1).trans (sub_eq_zero.mp h2).symm)
          have hβ0 : β = 0 := (mul_eq_zero.mp hβ_zero).resolve_right hμ2_ne
          apply Quotient.sound
          change w.1 0 * v₁.1 1 = w.1 1 * v₁.1 0
          rw [hw_comb, hβ0, zero_smul, add_zero]
          simp [Pi.smul_apply, smul_eq_mul]; ring
      · rintro (hq1 | hq2)
        · rw [hq1]
          apply Quotient.sound
          change (A.val.mulVec v₁.1) 0 * v₁.1 1 = (A.val.mulVec v₁.1) 1 * v₁.1 0
          rw [hv₁_eig]; simp [Pi.smul_apply, smul_eq_mul]; ring
        · rw [hq2]
          apply Quotient.sound
          change (A.val.mulVec v₂.1) 0 * v₂.1 1 = (A.val.mulVec v₂.1) 1 * v₂.1 0
          rw [hv₂_eig]; simp [Pi.smul_apply, smul_eq_mul]; ring
  have : Fintype (ProjLine K) := Fintype.ofFinite (ProjLine K)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hfilt : Finset.univ.filter (fun q : ProjLine K => A • q = q) = {q₁, q₂} := by
    ext q; simp [hfix_iff]
  rw [hfilt, Finset.card_pair hq_ne]

/-- **Section 3.3 Dichotomy Theorem**: If `X` is a finite group of odd order with a normal
Sylow `p`-subgroup `P` of order `p` or `p^2` (`p` prime), then for a Schur-Zassenhaus
complement `H` of order `h = P.index`, either Eq. (7) holds (single free cyclic action on `P`),
or `|P| = p^2` and Eq. (8) holds with `x = y = p` and `d ≤ e`. -/
theorem normal_sylow_p_or_p2_dichotomy {X : Type*} [Group X] [Finite X]
    (hodd : Odd (Nat.card X)) {p : ℕ} (hp : p.Prime)
    (P : Subgroup X) [hP : P.Normal] (hcop : Nat.Coprime (Nat.card P) P.index)
    (hPcard : Nat.card P = p ∨ Nat.card P = p ^ 2) :
    ∃ (H : Subgroup X), IsComplement' P H ∧ Nat.card H = P.index ∧
      ((∃ (d : ℕ) (A : Subgroup H) (_ : A.Normal), IsCyclic (H ⧸ A) ∧
          Nat.card (H ⧸ A) = d ∧ d ∣ Nat.gcd P.index (Nat.card P - 1) ∧
          classNum X = classNum H + (Nat.card P - 1) / d * classNum A) ∨
       (Nat.card P = p ^ 2 ∧
        ∃ (d e z : ℕ) (A B : Subgroup H) (_ : A.Normal) (_ : B.Normal),
          d ≤ e ∧
          d ∣ Nat.gcd P.index (p - 1) ∧
          e ∣ Nat.gcd P.index (p - 1) ∧
          d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd P.index (d * e) ∧
          IsCyclic (H ⧸ A) ∧ Nat.card (H ⧸ A) = d ∧
          IsCyclic (H ⧸ B) ∧ Nat.card (H ⧸ B) = e ∧
          IsCyclic (A ⧸ ((A ⊓ B).subgroupOf A)) ∧ Nat.card (A ⧸ ((A ⊓ B).subgroupOf A)) = z / d ∧
          IsCyclic (B ⧸ ((A ⊓ B).subgroupOf B)) ∧ Nat.card (B ⧸ ((A ⊓ B).subgroupOf B)) = z / e ∧
          classNum X = classNum H + (p - 1) / d * classNum A + (p - 1) / e * classNum B +
            (p - 1) * (p - 1) / z * classNum (A ⊓ B : Subgroup H))) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨H, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hHcard : Nat.card H = P.index := hcomp.symm.index_eq_card.symm
  have hcop_PH : Nat.Coprime (Nat.card P) (Nat.card H) := hHcard.symm ▸ hcop
  have hp_dvd_P : p ∣ Nat.card P := by
    rcases hPcard with h | h
    · rw [h]
    · rw [h]; exact dvd_pow_self p (by norm_num)
  have hp_odd : Odd p := hodd.of_dvd_nat (dvd_trans hp_dvd_P (Subgroup.card_subgroup_dvd_card P))
  have hH_odd : Odd (Nat.card H) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card H)
  have hP_comm : IsMulCommutative P := by
    rcases hPcard with h | h
    · have : IsCyclic P := isCyclic_of_prime_card h; infer_instance
    · exact isMulCommutative_of_card_eq_prime_sq hp h
  refine ⟨H, hcomp, hHcard, ?_⟩
  by_cases hP_cyc : IsCyclic P
  · -- **Case 1: `P` is cyclic (of order `p` or `p^2`)** -> Left branch (Eq. 7)!
    left
    obtain ⟨g, hg⟩ := hP_cyc.exists_generator
    have hg_ord : orderOf g = Nat.card P := by
      rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x,
        Subgroup.card_top]
    let n := Nat.card P
    have hn_pos : 0 < n := Nat.card_pos
    have hp_dvd_n : p ∣ n := hp_dvd_P
    let g₀ : P := g ^ (n / p)
    have hg0_ord : orderOf g₀ = p := by
      change orderOf (g ^ (n / p)) = p
      rw [orderOf_pow, hg_ord]
      have hdvd : n / p ∣ n := Nat.div_dvd_of_dvd hp_dvd_n
      rw [Nat.gcd_eq_right hdvd]
      exact Nat.div_div_self hp_dvd_n (by omega)
    -- Every `h : H` acts on `g` by `g ^ (m h)`, inducing a homomorphism `ρ : H →* (ZMod p)ˣ` via `g₀`!
    have hex_pow : ∀ h : H, ∃ k : ℕ, (conjAction P H h) g = g ^ k := by
      intro h
      obtain ⟨t, ht⟩ := hg ((conjAction P H h) g)
      have hord_pos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr (orderOf_pos g)
      let k := (t % (orderOf g : ℤ)).toNat
      refine ⟨k, ?_⟩
      rw [← zpow_natCast, show (k : ℤ) = t % (orderOf g : ℤ) from
        Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hord_pos)), ← ht]
      have hdiv := Int.emod_add_mul_ediv t (orderOf g : ℤ)
      calc g ^ t = g ^ (t % (orderOf g : ℤ) + (orderOf g : ℤ) * (t / (orderOf g : ℤ))) := by rw [hdiv]
        _ = g ^ (t % (orderOf g : ℤ)) * (g ^ (orderOf g : ℤ)) ^ (t / (orderOf g : ℤ)) := by
          rw [zpow_add, zpow_mul]
        _ = g ^ (t % (orderOf g : ℤ)) := by rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    have hpow_g0 : ∀ (h : H) (k : ℕ), (conjAction P H h) g = g ^ k →
        (conjAction P H h) g₀ = g₀ ^ k := fun h k hk => by
      change (conjAction P H h) (g ^ (n / p)) = (g ^ (n / p)) ^ k
      rw [map_pow, hk, ← pow_mul, mul_comm, pow_mul]
    have hk_cop : ∀ (h : H) (k : ℕ), (conjAction P H h) g = g ^ k → Nat.Coprime k p := by
      intro h k hk
      have hord1 : orderOf (g₀ ^ k) = p := by
        rw [← hpow_g0 h k hk]
        exact (MulEquiv.orderOf_eq (conjAction P H h) g₀).trans hg0_ord
      rw [orderOf_pow, hg0_ord] at hord1
      have hgcd : Nat.gcd p k = 1 := by
        have hpos : 0 < Nat.gcd p k := Nat.gcd_pos_of_pos_left k hp.pos
        have hdvd : Nat.gcd p k ∣ p := Nat.gcd_dvd_left p k
        have hmul := Nat.mul_div_cancel' hdvd
        rw [hord1] at hmul
        nlinarith [hp.pos]
      exact Nat.coprime_comm.mp hgcd
    let kOf (h : H) : ℕ := Classical.choose (hex_pow h)
    have hkOf_spec (h : H) : (conjAction P H h) g = g ^ (kOf h) := Classical.choose_spec (hex_pow h)
    let ρ : H →* (ZMod p)ˣ :=
      { toFun := fun h => Units.mk0 ((kOf h : ZMod p)) (by
          intro h0
          have hdvd : p ∣ kOf h := (ZMod.natCast_eq_zero_iff (kOf h) p).mp h0
          have hcop_k := hk_cop h (kOf h) (hkOf_spec h)
          exact hp.not_dvd_one (hcop_k.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl))
        map_one' := by
          apply Units.ext
          change (kOf 1 : ZMod p) = 1
          have h1 : g₀ ^ (kOf 1) = g₀ := by rw [← hpow_g0 1 _ (hkOf_spec 1), map_one]; rfl
          have h2 : g₀ ^ (kOf 1) = g₀ ^ 1 := by simpa using h1
          have hmod' : kOf 1 ≡ 1 [MOD p] := by rw [← hg0_ord]; exact pow_eq_pow_iff_modEq.mp h2
          simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod'
        map_mul' := fun h₁ h₂ => by
          apply Units.ext
          change (kOf (h₁ * h₂) : ZMod p) = (kOf h₁ : ZMod p) * (kOf h₂ : ZMod p)
          rw [← Nat.cast_mul]
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          rw [← hg0_ord, ← pow_eq_pow_iff_modEq]
          rw [← hpow_g0 (h₁ * h₂) _ (hkOf_spec (h₁ * h₂)), map_mul, MulAut.mul_apply,
            hpow_g0 h₂ _ (hkOf_spec h₂), map_pow, hpow_g0 h₁ _ (hkOf_spec h₁), ← pow_mul] }
    -- Prove `ρ.ker = (conjAction P H).ker`!
    have hker_eq : ρ.ker = (conjAction P H).ker := by
      ext h
      constructor
      · intro hker
        have hk_mod : kOf h ≡ 1 [MOD p] := by
          have h1 : (kOf h : ZMod p) = (1 : ℕ) := by
            have h0 : ρ h = 1 := hker
            simpa [ρ] using congrArg Units.val h0
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
        -- `kOf h ^ p ≡ 1 [MOD n]` (both for `n = p` and `n = p^2`!)
        have hk_pow_mod : kOf h ^ p ≡ 1 [MOD n] := by
          rcases hPcard with hn | hn
          · rw [show n = p from hn]
            simpa using hk_mod.pow p
          · rw [show n = p ^ 2 from hn]
            have h1_le : 1 ≤ kOf h := by
              by_contra h0
              have : kOf h = 0 := by omega
              rw [this] at hk_mod
              exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hk_mod.symm)
            obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h1_le).mp hk_mod.symm
            have hk_eq : kOf h = 1 + p * c := by omega
            rw [hk_eq]
            -- `(1 + p * c) ^ p = 1 + p * (p * c) + ... ≡ 1 [MOD p^2]`!
            have hbin : ∀ m : ℕ, (1 + p * c) ^ m ≡ 1 + m * (p * c) [MOD p ^ 2] := by
              intro m
              induction m with
              | zero => simp [Nat.ModEq.refl]
              | succ m ih =>
                rw [pow_succ]
                calc (1 + p * c) ^ m * (1 + p * c)
                    ≡ (1 + m * (p * c)) * (1 + p * c) [MOD p ^ 2] := ih.mul_right _
                  _ = 1 + (m + 1) * (p * c) + (m * c * c) * p ^ 2 := by ring
                  _ ≡ 1 + (m + 1) * (p * c) + 0 [MOD p ^ 2] :=
                    (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
                  _ = 1 + (m + 1) * (p * c) := by rw [add_zero]
            have hbp := hbin p
            have hdiv : p * (p * c) = c * p ^ 2 := by ring
            rw [hdiv] at hbp
            exact hbp.trans (by
              have h0 : 1 + c * p ^ 2 ≡ 1 + 0 [MOD p ^ 2] :=
                (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _))
              simp only [add_zero] at h0; exact h0)
        -- Therefore `(conjAction P H h) ^ p = 1`!
        have hact_p : (conjAction P H h) ^ p = 1 := by
          have hiter : ∀ m : ℕ, ((conjAction P H h) ^ m) g = g ^ (kOf h ^ m) := by
            intro m
            induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ', MulAut.mul_apply, ih, map_pow, hkOf_spec h, ← pow_mul, ← pow_succ']
          have hgp : ((conjAction P H h) ^ p) g = g := by
            rw [hiter p]
            have : g ^ (kOf h ^ p) = g ^ 1 := pow_eq_pow_iff_modEq.mpr (hg_ord.symm ▸ hk_pow_mod)
            simpa using this
          ext x
          obtain ⟨t, rfl⟩ := hg x
          change (((conjAction P H h) ^ p) (g ^ t)).1 = (g ^ t).1
          rw [map_zpow, hgp]
        -- Since `orderOf (conjAction P H h)` divides both `p` and `|H|` (which is coprime to `p`), it is `1`!
        have hord_dvd_p : orderOf (conjAction P H h) ∣ p := orderOf_dvd_of_pow_eq_one hact_p
        have hord_dvd_H : orderOf (conjAction P H h) ∣ Nat.card H := by
          have h1 : (conjAction P H h) ^ Nat.card H = 1 := by
            rw [← map_pow]
            have : Fintype H := Fintype.ofFinite H
            rw [Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
          exact orderOf_dvd_of_pow_eq_one h1
        have hcop_pH : Nat.Coprime p (Nat.card H) := hcop_PH.coprime_dvd_left hp_dvd_P
        have hord1 : orderOf (conjAction P H h) = 1 :=
          Nat.eq_one_of_dvd_one (hcop_pH.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd_p hord_dvd_H)
        exact orderOf_eq_one_iff.mp hord1
      · intro hker
        apply Units.ext
        simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_one]
        have h1 : ((kOf h : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          apply (ZMod.natCast_eq_natCast_iff _ _ _).mpr
          rw [← hg0_ord, ← pow_eq_pow_iff_modEq, pow_one, ← hpow_g0 h _ (hkOf_spec h), hker]
          rfl
        simpa using h1
    -- Every `h ∉ (conjAction P H).ker` fixes only `1 ∈ P`!
    have hfree : ∀ h : H, h ∉ (conjAction P H).ker → ∀ z : P, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1 := by
      intro h hhA z hfix
      have hne1 : ρ h ≠ 1 := fun h1 => hhA (hker_eq ▸ h1)
      have hk_nmod : ¬ (kOf h ≡ 1 [MOD p]) := by
        intro hmod
        apply hne1
        apply Units.ext
        simp only [ρ, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk0, Units.val_one]
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      have hcop_k1_p : Nat.Coprime (kOf h - 1) p := by
        have hk_ge1 : 1 ≤ kOf h := by
          by_contra h0
          have hk0 : kOf h = 0 := by omega
          have hcop0 := hk_cop h (kOf h) (hkOf_spec h)
          rw [hk0, Nat.coprime_zero_left] at hcop0
          exact hp.ne_one hcop0
        rw [Nat.coprime_comm]
        exact hp.coprime_iff_not_dvd.mpr (fun hdvd => hk_nmod ((Nat.modEq_iff_dvd' hk_ge1).mpr hdvd).symm)
      have hcop_k1_n : Nat.Coprime (kOf h - 1) n := by
        rcases hPcard with hn | hn
        · rwa [show n = p from hn]
        · rw [show n = p ^ 2 from hn]; exact hcop_k1_p.pow_right 2
      -- Write `z = g ^ r` (`r : ℕ`); then `g ^ (r * (kOf h - 1)) = 1`, so `n ∣ r`!
      obtain ⟨t, rfl⟩ := hg z
      have hord_pos : (0 : ℤ) < orderOf g := Int.natCast_pos.mpr (orderOf_pos g)
      let r := (t % (orderOf g : ℤ)).toNat
      have hz_eq : g ^ t = g ^ r := by
        rw [← zpow_natCast, show (r : ℤ) = t % (orderOf g : ℤ) from
          Int.toNat_of_nonneg (Int.emod_nonneg t (ne_of_gt hord_pos))]
        have hdiv := Int.emod_add_mul_ediv t (orderOf g : ℤ)
        calc g ^ t = g ^ (t % (orderOf g : ℤ) + (orderOf g : ℤ) * (t / (orderOf g : ℤ))) := by rw [hdiv]
          _ = g ^ (t % (orderOf g : ℤ)) * (g ^ (orderOf g : ℤ)) ^ (t / (orderOf g : ℤ)) := by
            rw [zpow_add, zpow_mul]
          _ = g ^ (t % (orderOf g : ℤ)) := by rw [zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
      dsimp only at hfix ⊢
      rw [hz_eq] at hfix ⊢
      have hact : (conjAction P H h) (g ^ r) = g ^ r := Subtype.ext hfix
      rw [map_pow, hkOf_spec h, ← pow_mul] at hact
      have hk_ge1 : 1 ≤ kOf h := by
        by_contra h0
        have hk0 : kOf h = 0 := by omega
        have hcop0 := hk_cop h (kOf h) (hkOf_spec h)
        rw [hk0, Nat.coprime_zero_left] at hcop0
        exact hp.ne_one hcop0
      have hpow1 : g ^ (r * (kOf h - 1)) = 1 := by
        have hmul_eq : kOf h * r = r * (kOf h - 1) + r := by
          zify [hk_ge1]; ring
        rw [hmul_eq, pow_add] at hact
        exact mul_right_cancel (hact.trans (one_mul _).symm)
      have hn_dvd_prod : n ∣ r * (kOf h - 1) := by
        change Nat.card P ∣ _; rw [← hg_ord]; exact orderOf_dvd_of_pow_eq_one hpow1
      have hn_dvd_r : n ∣ r := hcop_k1_n.symm.dvd_of_dvd_mul_right hn_dvd_prod
      have hord_dvd_r : orderOf g ∣ r := by rw [hg_ord]; exact hn_dvd_r
      exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd_r
    -- Apply Eq. (7)!
    let A := (conjAction P H).ker
    let d := A.index
    obtain ⟨hd_dvd, hclass⟩ := coprime_semidirect_single_free P H hcomp hcop_PH hfree
    have hcyc_HA : IsCyclic (H ⧸ A) := by
      have hquot : (H ⧸ A) ≃* ρ.range :=
        (QuotientGroup.quotientMulEquivOfEq hker_eq.symm).trans (QuotientGroup.quotientKerEquivRange ρ)
      have : IsCyclic ρ.range := inferInstance
      exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
    refine ⟨d, A, inferInstance, hcyc_HA, (Subgroup.index_eq_card A).symm, hHcard ▸ hd_dvd, hclass⟩
  · -- **Case 2: `P` is NOT cyclic, so `|P| = p^2` and `P ≅ (ZMod p)^2`**!
    have hP_sq : Nat.card P = p ^ 2 := hPcard.resolve_left (fun h => hP_cyc (isCyclic_of_prime_card h))
    have hP_exp : ∀ x : P, x ^ p = 1 := by
      intro x
      have hdvd : orderOf x ∣ p ^ 2 := hP_sq ▸ _root_.orderOf_dvd_natCard x
      obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
      have hk_ne2 : k ≠ 2 := by
        intro h2
        rw [h2] at hk_eq
        apply hP_cyc
        have htop : Subgroup.zpowers x = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hk_eq, hP_sq])
        exact ⟨⟨x, fun y => Subgroup.mem_zpowers_iff.mp (htop.symm ▸ Subgroup.mem_top y)⟩⟩
      have hdvd_p : orderOf x ∣ p := by
        rw [hk_eq]
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> simp
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd_p
    -- View `W = Additive P` as a 2-dimensional `ZMod p`-vector space with basis `b : Fin 2 → W`.
    let : CommGroup P := commGroupOfIsMulCommutative hP_comm
    let : Module (ZMod p) (Additive P) := zmodModuleOfExpPrime hp hP_exp
    let W := Additive P
    have : Module.Finite (ZMod p) W := Module.Finite.of_finite
    have hW_finrank : Module.finrank (ZMod p) W = 2 := by
      let bW := Module.finBasis (ZMod p) W
      have h1 : Nat.card W = p ^ Module.finrank (ZMod p) W := by
        have h2 : Nat.card W = Nat.card (Fin (Module.finrank (ZMod p) W) → ZMod p) :=
          Nat.card_congr bW.equivFun.toEquiv
        rwa [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h2
      have h2 : p ^ Module.finrank (ZMod p) W = p ^ 2 := by
        rw [← h1, ← hP_sq]
        exact Nat.card_congr Additive.toMul
      exact Nat.pow_right_injective hp.two_le h2
    let b : Module.Basis (Fin 2) (ZMod p) W := Module.finBasisOfFinrankEq (ZMod p) W hW_finrank
    -- Convert `conjAction P H` to a homomorphism `mat : H →* GL (Fin 2) (ZMod p)`!
    let autToLin (φ : MulAut P) : W ≃ₗ[ZMod p] W :=
      { toFun := fun v => Additive.ofMul (φ v.toMul)
        invFun := fun v => Additive.ofMul (φ.symm v.toMul)
        left_inv := fun v => by simp
        right_inv := fun v => by simp
        map_add' := fun u v => by
          change Additive.ofMul (φ (u.toMul * v.toMul)) =
            Additive.ofMul (φ u.toMul * φ v.toMul)
          rw [map_mul]
        map_smul' := fun c v => by
          change Additive.ofMul (φ (v.toMul ^ c.val)) =
            Additive.ofMul ((φ v.toMul) ^ c.val)
          rw [map_pow] }
    let mat : H →* GL (Fin 2) (ZMod p) :=
      { toFun := fun h =>
          { val := LinearMap.toMatrix b b (autToLin (conjAction P H h)).toLinearMap
            inv := LinearMap.toMatrix b b (autToLin (conjAction P H h)).symm.toLinearMap
            val_inv := by
              rw [← LinearMap.toMatrix_comp]
              have hcomp_id : (autToLin (conjAction P H h)).toLinearMap.comp
                  (autToLin (conjAction P H h)).symm.toLinearMap = LinearMap.id := by
                ext v; simp
              rw [hcomp_id, LinearMap.toMatrix_id]
            inv_val := by
              rw [← LinearMap.toMatrix_comp]
              have hcomp_id : (autToLin (conjAction P H h)).symm.toLinearMap.comp
                  (autToLin (conjAction P H h)).toLinearMap = LinearMap.id := by
                ext v; simp
              rw [hcomp_id, LinearMap.toMatrix_id] }
        map_one' := by
          apply Units.ext
          change LinearMap.toMatrix b b (autToLin (conjAction P H 1)).toLinearMap = 1
          have h1 : (autToLin (conjAction P H 1)).toLinearMap = LinearMap.id := by
            ext v; simp [autToLin]
          rw [h1, LinearMap.toMatrix_id]
        map_mul' := fun h₁ h₂ => by
          apply Units.ext
          change LinearMap.toMatrix b b (autToLin (conjAction P H (h₁ * h₂))).toLinearMap =
            LinearMap.toMatrix b b (autToLin (conjAction P H h₁)).toLinearMap *
            LinearMap.toMatrix b b (autToLin (conjAction P H h₂)).toLinearMap
          rw [← LinearMap.toMatrix_comp]
          congr 1; apply LinearMap.ext; intro v
          change Additive.ofMul (conjAction P H (h₁ * h₂) v.toMul) =
            Additive.ofMul (conjAction P H h₁ (conjAction P H h₂ v.toMul))
          rw [map_mul]; rfl }
    have hmat_mulVec : ∀ (h : H) (v : W),
        (mat h).val.mulVec (b.equivFun v) = b.equivFun (Additive.ofMul (conjAction P H h v.toMul)) :=
      fun h v => LinearMap.toMatrix_mulVec_repr b b (autToLin (conjAction P H h)).toLinearMap v
    have hmat_ker : mat.ker = (conjAction P H).ker := by
      ext h
      constructor
      · intro hker
        ext z
        have hv : (mat h).val.mulVec (b.equivFun (Additive.ofMul z)) = b.equivFun (Additive.ofMul z) := by
          have h1 : (mat h).val = 1 := congrArg Units.val hker
          rw [h1, Matrix.one_mulVec]
        rw [hmat_mulVec] at hv
        have heq := b.equivFun.injective hv
        exact congrArg (fun w : W => w.toMul.1) heq
      · intro hker
        apply Units.ext
        change LinearMap.toMatrix b b (autToLin (conjAction P H h)).toLinearMap = 1
        have h1 : (autToLin (conjAction P H h)).toLinearMap = LinearMap.id := by
          apply LinearMap.ext; intro v
          change Additive.ofMul (conjAction P H h v.toMul) = v
          rw [hker]; rfl
        rw [h1, LinearMap.toMatrix_id]
    -- Lift `mat` to `K := GaloisField p 2` and act on `ProjLine K`!
    let K := GaloisField p 2
    let ι : ZMod p →+* K := algebraMap (ZMod p) K
    let matK : H →* GL (Fin 2) K := (glMapRingHom ι).comp mat
    let actProj : H →* Equiv.Perm (ProjLine K) :=
      (MulAction.toPermHom (GL (Fin 2) K) (ProjLine K)).comp matK
    let S_H : Subgroup H := actProj.ker
    let L := H ⧸ S_H
    have hS_H_mem : ∀ h : H, h ∈ S_H ↔ ∃ s : ZMod p, (mat h).val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
      intro h
      rw [← projLine_fix_all_iff_scalar (mat h)]
      constructor
      · intro hker q
        exact congrFun (congrArg DFunLike.coe hker) q
      · intro hall
        ext q; exact hall q
    have hL_odd : Odd (Nat.card L) := hH_odd.of_dvd_nat (Subgroup.card_quotient_dvd_card S_H)
    by_cases hL1 : Nat.card L = 1
    · -- **Subcase 2a: `|L| = 1`** -> every `mat h` is scalar -> Left branch (Eq. 7)!
      left
      have hall_scalar : ∀ h : H, ∃ s : ZMod p, (mat h).val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        intro h
        have htop : S_H = ⊤ := Subgroup.index_eq_one.mp (by rw [Subgroup.index_eq_card]; exact hL1)
        exact (hS_H_mem h).mp (htop ▸ Subgroup.mem_top h)
      -- Define scalar character `μ : H →* (ZMod p)ˣ` via `(mat h).val 0 0`!
      let μ : H →* (ZMod p)ˣ :=
        { toFun := fun h => Units.mk0 ((mat h).val 0 0) (by
            obtain ⟨s, hs⟩ := hall_scalar h
            have h00 : (mat h).val 0 0 = s := by simp [hs]
            rw [h00]
            intro hs0
            have hm0 : (mat h).val = 0 := by rw [hs, hs0, zero_smul]
            have h1 := (mat h).val_inv
            rw [hm0, zero_mul] at h1
            exact one_ne_zero (congrFun (congrFun h1 0) 0).symm)
          map_one' := by apply Units.ext; simp
          map_mul' := fun h₁ h₂ => by
            apply Units.ext
            obtain ⟨s₁, hs₁⟩ := hall_scalar h₁
            obtain ⟨s₂, hs₂⟩ := hall_scalar h₂
            simp only [map_mul, Units.val_mk0, Units.val_mul]
            change ((mat h₁).val * (mat h₂).val) 0 0 = (mat h₁).val 0 0 * (mat h₂).val 0 0
            rw [hs₁, hs₂]; simp [mul_comm] }
      have hμ_ker : μ.ker = (conjAction P H).ker := by
        rw [← hmat_ker]
        ext h
        obtain ⟨s, hs⟩ := hall_scalar h
        constructor
        · intro hker
          have hs1 : s = 1 := by
            have := congrArg Units.val hker
            simpa [μ, hs] using this
          apply Units.ext; rw [hs, hs1, one_smul]; rfl
        · intro hker
          apply Units.ext
          have h1 : (mat h).val = 1 := congrArg Units.val hker
          simp [μ, h1]
      have hfree : ∀ h : H, h ∉ (conjAction P H).ker → ∀ z : P, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1 := by
        intro h hhA z hfix
        obtain ⟨s, hs⟩ := hall_scalar h
        have hs_ne1 : s ≠ 1 := by
          intro hs1
          apply hhA
          rw [← hμ_ker]
          apply Units.ext
          simp [μ, hs, hs1]
        have hv : (mat h).val.mulVec (b.equivFun (Additive.ofMul z)) = b.equivFun (Additive.ofMul z) := by
          rw [hmat_mulVec]
          have hcz : (conjAction P H h) z = z := Subtype.ext hfix
          change b.equivFun (Additive.ofMul ((conjAction P H h) z)) = b.equivFun (Additive.ofMul z)
          rw [hcz]
        rw [hs, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
        have hsub : (s - 1) • b.equivFun (Additive.ofMul z) = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero]; exact hv
        have hrepr0 : b.equivFun (Additive.ofMul z) = 0 :=
          (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hs_ne1)
        have hw0 : Additive.ofMul z = 0 :=
          b.equivFun.injective (hrepr0.trans (map_zero _).symm)
        exact hw0
      let A := (conjAction P H).ker
      let d := A.index
      obtain ⟨hd_dvd, hclass⟩ := coprime_semidirect_single_free P H hcomp hcop_PH hfree
      have hcyc_HA : IsCyclic (H ⧸ A) := by
        have hquot : (H ⧸ A) ≃* μ.range :=
          (QuotientGroup.quotientMulEquivOfEq hμ_ker.symm).trans (QuotientGroup.quotientKerEquivRange μ)
        have : IsCyclic μ.range := inferInstance
        exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
      refine ⟨d, A, inferInstance, hcyc_HA, (Subgroup.index_eq_card A).symm, hHcard ▸ hd_dvd, hclass⟩
    · -- **Subcase 2b: `1 < |L|`** -> Burnside gives 2 global fixed lines `q₁ ≠ q₂` in `ProjLine K`!
      have hL_gt1 : 1 < Nat.card L := by
        have hpos : 0 < Nat.card L := Nat.card_pos; omega
      -- Define the faithful `MulAction L (ProjLine K)` via `QuotientGroup.lift S_H actProj`.
      let actL : L →* Equiv.Perm (ProjLine K) := QuotientGroup.lift S_H actProj (fun _ h => h)
      let : MulAction L (ProjLine K) :=
        { smul := fun g q => actL g q
          one_smul := fun q => by change actL 1 q = q; rw [map_one]; rfl
          mul_smul := fun g₁ g₂ q => by change actL (g₁ * g₂) q = actL g₁ (actL g₂ q); rw [map_mul]; rfl }
      have htwo : ∀ g : L, g ≠ 1 → Nat.card { q : ProjLine K // g • q = q } = 2 := by
        intro g hg
        obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective g
        have hh_not_S : h ∉ S_H := fun hm => hg ((QuotientGroup.eq_one_iff h).mpr hm)
        have hnonsc : ¬ ∃ s : ZMod p, (mat h).val = s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
          fun hs => hh_not_S ((hS_H_mem h).mpr hs)
        have hcop_ord : Nat.Coprime (orderOf (mat h)) p := by
          have hdvd_H : orderOf (mat h) ∣ Nat.card H := by
            have h1 : (mat h) ^ Nat.card H = 1 := by
              rw [← map_pow]
              have : Fintype H := Fintype.ofFinite H
              rw [Nat.card_eq_fintype_card, pow_card_eq_one, map_one]
            exact orderOf_dvd_of_pow_eq_one h1
          exact ((hcop_PH.symm.coprime_dvd_left hdvd_H).coprime_dvd_right hp_dvd_P)
        exact projLine_card_fixed_eq_two_of_nonscalar hp hp_odd (mat h) hcop_ord hnonsc
      obtain ⟨q₁, q₂, hq_ne, hfix_iff⟩ :=
        odd_group_two_fixed_points_has_two_global_fixed hL_odd hL_gt1 htwo
      -- Pick representatives `v₁, v₂ : Vec2NZ K` of `q₁, q₂`, and eigencharacters `χ₁, χ₂ : H →* Kˣ`!
      obtain ⟨v₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨v₂, rfl⟩ := Quotient.exists_rep q₂
      have hdet_ne : v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0 ≠ 0 :=
        sub_ne_zero.mpr (fun h => hq_ne ((projLine_mk_eq_iff v₁ v₂).mpr h))
      have hH_fix : ∀ q : ProjLine K, (∀ h : H, matK h • q = q) ↔
          q = Quotient.mk (projLineSetoid K) v₁ ∨ q = Quotient.mk (projLineSetoid K) v₂ := by
        intro q
        rw [← hfix_iff q]
        constructor
        · intro hall g
          obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective g
          exact hall h
        · intro hall h
          exact hall (QuotientGroup.mk h)
      have hv1_fix : ∀ h : H, ∃ c : Kˣ, (matK h).val.mulVec v₁.1 = c.1 • v₁.1 := by
        intro h
        have h1 : matK h • Quotient.mk (projLineSetoid K) v₁ = Quotient.mk (projLineSetoid K) v₁ :=
          (hH_fix _).mpr (Or.inl rfl) h
        have hrel : ((matK h).val.mulVec v₁.1) 0 * v₁.1 1 = ((matK h).val.mulVec v₁.1) 1 * v₁.1 0 :=
          (projLine_mk_eq_iff _ _).mp h1
        obtain ⟨c, hc⟩ := projLine_eq_imp_exists_smul (u := v₁) (v := mulVecNZ (matK h) v₁)
          (by change v₁.1 0 * ((matK h).val.mulVec v₁.1) 1 = v₁.1 1 * ((matK h).val.mulVec v₁.1) 0
              linear_combination -hrel)
        exact ⟨c, hc.symm⟩
      have hv2_fix : ∀ h : H, ∃ c : Kˣ, (matK h).val.mulVec v₂.1 = c.1 • v₂.1 := by
        intro h
        have h1 : matK h • Quotient.mk (projLineSetoid K) v₂ = Quotient.mk (projLineSetoid K) v₂ :=
          (hH_fix _).mpr (Or.inr rfl) h
        have hrel : ((matK h).val.mulVec v₂.1) 0 * v₂.1 1 = ((matK h).val.mulVec v₂.1) 1 * v₂.1 0 :=
          (projLine_mk_eq_iff _ _).mp h1
        obtain ⟨c, hc⟩ := projLine_eq_imp_exists_smul (u := v₂) (v := mulVecNZ (matK h) v₂)
          (by change v₂.1 0 * ((matK h).val.mulVec v₂.1) 1 = v₂.1 1 * ((matK h).val.mulVec v₂.1) 0
              linear_combination -hrel)
        exact ⟨c, hc.symm⟩
      have hsmul_uniq : ∀ (v : Vec2NZ K) (c₁ c₂ : Kˣ), c₁.1 • v.1 = c₂.1 • v.1 → c₁ = c₂ := by
        intro v c₁ c₂ heq
        apply Units.ext
        by_contra hne
        apply v.2; ext i
        have hi := congrFun heq i
        simp only [Pi.smul_apply, smul_eq_mul] at hi
        have hsub : (c₁.1 - c₂.1) * v.1 i = 0 := by linear_combination hi
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
      let χ₁ : H →* Kˣ :=
        { toFun := fun h => Classical.choose (hv1_fix h)
          map_one' := hsmul_uniq v₁ _ 1 (by
            rw [← Classical.choose_spec (hv1_fix 1)]; simp [Matrix.one_mulVec])
          map_mul' := fun h₁ h₂ => hsmul_uniq v₁ _ _ (by
            set c₁ := Classical.choose (hv1_fix h₁)
            set c₂ := Classical.choose (hv1_fix h₂)
            have hc1 : (matK h₁).val.mulVec v₁.1 = c₁.1 • v₁.1 := Classical.choose_spec (hv1_fix h₁)
            have hc2 : (matK h₂).val.mulVec v₁.1 = c₂.1 • v₁.1 := Classical.choose_spec (hv1_fix h₂)
            rw [← Classical.choose_spec (hv1_fix (h₁ * h₂)), map_mul]
            calc ((matK h₁).val * (matK h₂).val).mulVec v₁.1
                = (matK h₁).val.mulVec ((matK h₂).val.mulVec v₁.1) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = (matK h₁).val.mulVec (c₂.1 • v₁.1) := by rw [hc2]
              _ = c₂.1 • (c₁.1 • v₁.1) := by rw [Matrix.mulVec_smul, hc1]
              _ = (c₁ * c₂).1 • v₁.1 := by rw [smul_smul, Units.val_mul, mul_comm]) }
      let χ₂ : H →* Kˣ :=
        { toFun := fun h => Classical.choose (hv2_fix h)
          map_one' := hsmul_uniq v₂ _ 1 (by
            rw [← Classical.choose_spec (hv2_fix 1)]; simp [Matrix.one_mulVec])
          map_mul' := fun h₁ h₂ => hsmul_uniq v₂ _ _ (by
            set c₁ := Classical.choose (hv2_fix h₁)
            set c₂ := Classical.choose (hv2_fix h₂)
            have hc1 : (matK h₁).val.mulVec v₂.1 = c₁.1 • v₂.1 := Classical.choose_spec (hv2_fix h₁)
            have hc2 : (matK h₂).val.mulVec v₂.1 = c₂.1 • v₂.1 := Classical.choose_spec (hv2_fix h₂)
            rw [← Classical.choose_spec (hv2_fix (h₁ * h₂)), map_mul]
            calc ((matK h₁).val * (matK h₂).val).mulVec v₂.1
                = (matK h₁).val.mulVec ((matK h₂).val.mulVec v₂.1) := (Matrix.mulVec_mulVec _ _ _).symm
              _ = (matK h₁).val.mulVec (c₂.1 • v₂.1) := by rw [hc2]
              _ = c₂.1 • (c₁.1 • v₂.1) := by rw [Matrix.mulVec_smul, hc1]
              _ = (c₁ * c₂).1 • v₂.1 := by rw [smul_smul, Units.val_mul, mul_comm]) }
      have hχ1_spec (h : H) : (matK h).val.mulVec v₁.1 = (χ₁ h).1 • v₁.1 := Classical.choose_spec (hv1_fix h)
      have hχ2_spec (h : H) : (matK h).val.mulVec v₂.1 = (χ₂ h).1 • v₂.1 := Classical.choose_spec (hv2_fix h)
      -- Frobenius action on `Vec2NZ K`: `frobVec v := fun i => (v i) ^ p` commutes with `matK h`!
      let frobVec (v : Vec2NZ K) : Vec2NZ K :=
        ⟨fun i => (v.1 i) ^ p, fun h0 => v.2 (by
          ext i; exact eq_zero_of_pow_eq_zero (congrFun h0 i))⟩
      have hfrob_comm : ∀ (h : H) (v : Vec2NZ K),
          (matK h).val.mulVec (frobVec v).1 = (frobVec (mulVecNZ (matK h) v)).1 := by
        intro h v
        ext i
        simp only [frobVec, mulVecNZ, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [add_pow_char _ _ p, mul_pow, mul_pow]
        have hf0 : (matK h).val i 0 ^ p = (matK h).val i 0 :=
          (galoisField2_pow_p_eq_self_iff hp _).mpr ⟨(mat h).val i 0, rfl⟩
        have hf1 : (matK h).val i 1 ^ p = (matK h).val i 1 :=
          (galoisField2_pow_p_eq_self_iff hp _).mpr ⟨(mat h).val i 1, rfl⟩
        rw [hf0, hf1]
      have hfrob_v1_fixed : ∀ h : H,
          matK h • Quotient.mk (projLineSetoid K) (frobVec v₁) =
            Quotient.mk (projLineSetoid K) (frobVec v₁) := by
        intro h
        apply Quotient.sound
        change ((matK h).val.mulVec (frobVec v₁).1) 0 * (frobVec v₁).1 1 =
          ((matK h).val.mulVec (frobVec v₁).1) 1 * (frobVec v₁).1 0
        rw [hfrob_comm h v₁]
        simp only [frobVec, mulVecNZ, hχ1_spec h, Pi.smul_apply, smul_eq_mul, mul_pow]
        ring
      have hfrob_v2_fixed : ∀ h : H,
          matK h • Quotient.mk (projLineSetoid K) (frobVec v₂) =
            Quotient.mk (projLineSetoid K) (frobVec v₂) := by
        intro h
        apply Quotient.sound
        change ((matK h).val.mulVec (frobVec v₂).1) 0 * (frobVec v₂).1 1 =
          ((matK h).val.mulVec (frobVec v₂).1) 1 * (frobVec v₂).1 0
        rw [hfrob_comm h v₂]
        simp only [frobVec, mulVecNZ, hχ2_spec h, Pi.smul_apply, smul_eq_mul, mul_pow]
        ring
      have hfrob_cases := (hH_fix _).mp hfrob_v1_fixed
      rcases hfrob_cases with hf1_self | hf1_swap
      · -- **Case F1: Frobenius fixes `q₁` (and hence also `q₂`!)** -> Right branch (Eq. 8 with `x = y = p`)!
        right
        -- First show Frobenius fixes `q₂` too (if `frobVec v₂` equaled `v₁`, applying `frob` again would give `v₂ = v₁`).
        have hf2_self : Quotient.mk (projLineSetoid K) (frobVec v₂) =
            Quotient.mk (projLineSetoid K) v₂ := by
          rcases (hH_fix _).mp hfrob_v2_fixed with h21 | h22
          · exfalso
            apply hq_ne
            have hrel_frob : (frobVec v₁).1 0 * (frobVec v₂).1 1 =
                (frobVec v₁).1 1 * (frobVec v₂).1 0 :=
              (projLine_mk_eq_iff (frobVec v₁) (frobVec v₂)).mp (hf1_self.trans h21.symm)
            apply Quotient.sound
            change v₁.1 0 * v₂.1 1 = v₁.1 1 * v₂.1 0
            have hpow : (v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0) ^ p = 0 := by
              rw [sub_pow_char, mul_pow, mul_pow]
              exact sub_eq_zero.mpr hrel_frob
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hpow)
          · exact h22
        -- Extract `u₁, u₂ : Fin 2 → ZMod p` representing `q₁, q₂`!
        have hdesc : ∀ v : Vec2NZ K,
            Quotient.mk (projLineSetoid K) (frobVec v) = Quotient.mk (projLineSetoid K) v →
            ∃ u : Fin 2 → ZMod p, u ≠ 0 ∧ ι (u 0) * v.1 1 = ι (u 1) * v.1 0 := by
          intro v hv
          by_cases hv1 : v.1 1 = 0
          · refine ⟨![1, 0], fun h => one_ne_zero (congrFun h 0), ?_⟩
            simp [hv1]
          · have hrel : (v.1 0) ^ p * v.1 1 = (v.1 1) ^ p * v.1 0 :=
              (projLine_mk_eq_iff _ _).mp hv
            have hrat : (v.1 0 / v.1 1) ^ p = v.1 0 / v.1 1 := by
              rw [div_pow, div_eq_div_iff (pow_ne_zero p hv1) hv1]
              exact hrel.trans (mul_comm _ _)
            obtain ⟨t, ht⟩ := (galoisField2_pow_p_eq_self_iff hp _).mp hrat
            refine ⟨![t, 1], fun h => one_ne_zero (congrFun h 1), ?_⟩
            change ι t * v.1 1 = ι 1 * v.1 0
            rw [ht, map_one, one_mul, div_mul_cancel₀ _ hv1]
        obtain ⟨u₁, hu₁_ne, hu₁_rel⟩ := hdesc v₁ hf1_self
        obtain ⟨u₂, hu₂_ne, hu₂_rel⟩ := hdesc v₂ hf2_self
        -- `u₁, u₂` are linearly independent over `ZMod p` and are eigenvectors of `mat h` for all `h : H`!
        have hu_det_ne : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 ≠ 0 := by
          intro h0
          apply hq_ne
          have h1 : ι (u₁ 0) * ι (u₂ 1) = ι (u₁ 1) * ι (u₂ 0) := by
            have := congrArg ι h0; simp only [map_sub, map_mul, map_zero] at this
            exact sub_eq_zero.mp this
          let u₁K : Vec2NZ K := ⟨fun i => ι (u₁ i), fun h => hu₁_ne (by
            ext i; exact RingHom.injective ι (by simpa [map_zero] using congrFun h i))⟩
          let u₂K : Vec2NZ K := ⟨fun i => ι (u₂ i), fun h => hu₂_ne (by
            ext i; exact RingHom.injective ι (by simpa [map_zero] using congrFun h i))⟩
          have eq1 : Quotient.mk (projLineSetoid K) u₁K = Quotient.mk (projLineSetoid K) v₁ :=
            Quotient.sound hu₁_rel
          have eq2 : Quotient.mk (projLineSetoid K) u₂K = Quotient.mk (projLineSetoid K) v₂ :=
            Quotient.sound hu₂_rel
          have eq12 : Quotient.mk (projLineSetoid K) u₁K = Quotient.mk (projLineSetoid K) u₂K :=
            Quotient.sound h1
          exact eq1.symm.trans (eq12.trans eq2)
        have hu_eig : ∀ (u : Fin 2 → ZMod p) (v : Vec2NZ K),
            u ≠ 0 → ι (u 0) * v.1 1 = ι (u 1) * v.1 0 →
            (∀ h : H, matK h • Quotient.mk (projLineSetoid K) v = Quotient.mk (projLineSetoid K) v) →
            ∀ h : H, ∃ c : (ZMod p)ˣ, (mat h).val.mulVec u = c.1 • u := by
          intro u v hu_ne hrel hvfix h
          let uK : Vec2NZ K := ⟨fun i => ι (u i), fun h0 => hu_ne (by
            ext i; exact RingHom.injective ι (by simpa [map_zero] using congrFun h0 i))⟩
          have heq : Quotient.mk (projLineSetoid K) uK = Quotient.mk (projLineSetoid K) v :=
            Quotient.sound hrel
          have huK_fix : matK h • Quotient.mk (projLineSetoid K) uK = Quotient.mk (projLineSetoid K) uK := by
            rw [heq]; exact hvfix h
          have hrelK : ((matK h).val.mulVec uK.1) 0 * uK.1 1 =
              ((matK h).val.mulVec uK.1) 1 * uK.1 0 := (projLine_mk_eq_iff _ _).mp huK_fix
          have hmul_comm_ι : ∀ i, ((matK h).val.mulVec uK.1) i = ι (((mat h).val.mulVec u) i) := by
            intro i
            simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul]
            rfl
          have hrelZ : ((mat h).val.mulVec u) 0 * u 1 = ((mat h).val.mulVec u) 1 * u 0 :=
            RingHom.injective ι (by simpa [hmul_comm_ι, uK, map_mul] using hrelK)
          have hmu_ne : (mat h).val.mulVec u ≠ 0 := fun h0 => hu_ne (by
            have h1 := congrArg (mat h).inv.mulVec h0
            rw [Matrix.mulVec_mulVec, (mat h).inv_val, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
            exact h1)
          obtain ⟨c, hc⟩ := projLine_eq_imp_exists_smul (K := ZMod p)
            (u := ⟨u, hu_ne⟩) (v := ⟨(mat h).val.mulVec u, hmu_ne⟩)
            (by change u 0 * ((mat h).val.mulVec u) 1 = u 1 * ((mat h).val.mulVec u) 0
                linear_combination -hrelZ)
          exact ⟨c, hc.symm⟩
        have hu1_eig := hu_eig u₁ v₁ hu₁_ne hu₁_rel (fun h => (hH_fix _).mpr (Or.inl rfl) h)
        have hu2_eig := hu_eig u₂ v₂ hu₂_ne hu₂_rel (fun h => (hH_fix _).mpr (Or.inr rfl) h)
        -- Build the two `H`-invariant (hence normal in `X`) subgroups `P₁, P₂ ≤ P` of order `p`!
        let makeSub (u : Fin 2 → ZMod p) (hu_ne : u ≠ 0)
            (heig : ∀ h : H, ∃ c : (ZMod p)ˣ, (mat h).val.mulVec u = c.1 • u) :
            { Q : Subgroup X // ∃ (_ : Q.Normal), Q ≤ P ∧ Nat.card Q = p ∧
              (∀ z : X, z ∈ Q ↔ ∃ (hz : z ∈ P) (t : ZMod p), b.equivFun (Additive.ofMul ⟨z, hz⟩) = t • u) ∧
              IsCyclic (H ⧸ (conjAction Q H).ker) ∧
              (∀ h : H, h ∉ (conjAction Q H).ker → ∀ z : Q, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) } := by
          let Q : Subgroup X :=
            { carrier := { z : X | ∃ (hz : z ∈ P) (t : ZMod p), b.equivFun (Additive.ofMul ⟨z, hz⟩) = t • u }
              mul_mem' := fun {x y} ⟨hxP, tx, htx⟩ ⟨hyP, ty, hty⟩ => by
                refine ⟨P.mul_mem hxP hyP, tx + ty, ?_⟩
                change b.equivFun (Additive.ofMul ⟨x, hxP⟩ + Additive.ofMul ⟨y, hyP⟩) = (tx + ty) • u
                rw [map_add, htx, hty, add_smul]
              one_mem' := ⟨P.one_mem, 0, by change b.equivFun 0 = 0 • u; simp⟩
              inv_mem' := fun {x} ⟨hxP, tx, htx⟩ => by
                refine ⟨P.inv_mem hxP, -tx, ?_⟩
                change b.equivFun (-Additive.ofMul ⟨x, hxP⟩) = (-tx) • u
                rw [map_neg, htx, neg_smul] }
          have hQ_le : Q ≤ P := fun _ hz => hz.1
          have hQ_norm : Q.Normal := by
            constructor
            rintro z ⟨hzP, t, ht⟩ x
            obtain ⟨⟨a, h⟩, hax⟩ := (Subgroup.isComplement'_def.mp hcomp).2 x
            have hax' : a.1 * h.1 = x := hax
            have hconj_eq : x * z * x⁻¹ = h.1 * z * h.1⁻¹ := by
              have hcomm : a.1 * (h.1 * z * h.1⁻¹) = (h.1 * z * h.1⁻¹) * a.1 :=
                congrArg Subtype.val (mul_comm' a ⟨h.1 * z * h.1⁻¹, hP.conj_mem z hzP h.1⟩)
              calc x * z * x⁻¹ = a.1 * (h.1 * z * h.1⁻¹) * a.1⁻¹ := by rw [← hax']; group
                _ = (h.1 * z * h.1⁻¹) * a.1 * a.1⁻¹ := by rw [hcomm]
                _ = h.1 * z * h.1⁻¹ := by group
            rw [hconj_eq]
            obtain ⟨c, hc⟩ := heig h
            refine ⟨hP.conj_mem z hzP h.1, t * c.1, ?_⟩
            have h1 := hmat_mulVec h (Additive.ofMul ⟨z, hzP⟩)
            rw [ht, Matrix.mulVec_smul, hc, smul_smul] at h1
            exact h1.symm
          have hQ_card : Nat.card Q = p := by
            rw [← Nat.card_zmod p]
            apply Nat.card_congr
            exact
              { toFun := fun q => Classical.choose q.2.2
                invFun := fun t => ⟨(b.equivFun.symm (t • u)).toMul.1,
                  (b.equivFun.symm (t • u)).toMul.2, t, by rw [ofMul_toMul, b.equivFun.apply_symm_apply]⟩
                left_inv := fun q => by
                  apply Subtype.ext
                  set t := Classical.choose q.2.2
                  have hspec : b.equivFun (Additive.ofMul ⟨q.1, q.2.1⟩) = t • u :=
                    Classical.choose_spec q.2.2
                  have h1 : Additive.ofMul (⟨q.1, q.2.1⟩ : P) = b.equivFun.symm (t • u) := by
                    apply b.equivFun.injective; rw [b.equivFun.apply_symm_apply]; exact hspec
                  exact congrArg (fun w : W => w.toMul.1) h1.symm
                right_inv := fun t => by
                  let q : Q := ⟨(b.equivFun.symm (t • u)).toMul.1,
                    (b.equivFun.symm (t • u)).toMul.2, t, by rw [ofMul_toMul, b.equivFun.apply_symm_apply]⟩
                  change Classical.choose q.2.2 = t
                  set s := Classical.choose q.2.2
                  have hspec : b.equivFun (Additive.ofMul ⟨q.1, q.2.1⟩) = s • u :=
                    Classical.choose_spec q.2.2
                  have hq : b.equivFun (Additive.ofMul ⟨q.1, q.2.1⟩) = t • u := by
                    change b.equivFun (Additive.ofMul (b.equivFun.symm (t • u)).toMul) = t • u
                    rw [ofMul_toMul, b.equivFun.apply_symm_apply]
                  have hts : t • u = s • u := hq.symm.trans hspec
                  by_contra hne
                  apply hu_ne
                  have hsub : (t - s) • u = 0 := by rw [sub_smul, sub_eq_zero]; exact hts
                  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hne)) }
          -- Define the eigencharacter `χ : H →* (ZMod p)ˣ` on `Q`!
          have hc_uniq : ∀ (c₁ c₂ : (ZMod p)ˣ), c₁.1 • u = c₂.1 • u → c₁ = c₂ := by
            intro c₁ c₂ h1
            apply Units.ext
            by_contra hne
            have hsub : (c₁.1 - c₂.1) • u = 0 := by rw [sub_smul, sub_eq_zero]; exact h1
            exact hu_ne ((smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne))
          let χ : H →* (ZMod p)ˣ :=
            { toFun := fun h => Classical.choose (heig h)
              map_one' := hc_uniq _ 1 (by rw [← Classical.choose_spec (heig 1)]; simp [Matrix.one_mulVec])
              map_mul' := fun h₁ h₂ => hc_uniq _ _ (by
                set c₁ := Classical.choose (heig h₁)
                set c₂ := Classical.choose (heig h₂)
                have hc1 : (mat h₁).val.mulVec u = c₁.1 • u := Classical.choose_spec (heig h₁)
                have hc2 : (mat h₂).val.mulVec u = c₂.1 • u := Classical.choose_spec (heig h₂)
                rw [← Classical.choose_spec (heig (h₁ * h₂)), map_mul]
                calc ((mat h₁).val * (mat h₂).val).mulVec u
                    = (mat h₁).val.mulVec ((mat h₂).val.mulVec u) := (Matrix.mulVec_mulVec _ _ _).symm
                  _ = (mat h₁).val.mulVec (c₂.1 • u) := by rw [hc2]
                  _ = c₂.1 • (c₁.1 • u) := by rw [Matrix.mulVec_smul, hc1]
                  _ = (c₁ * c₂).1 • u := by rw [smul_smul, Units.val_mul, mul_comm]) }
          have hχ_ker : χ.ker = (conjAction Q H).ker := by
            ext h
            constructor
            · intro hker
              have hc1 : (Classical.choose (heig h)).1 = 1 := congrArg Units.val hker
              have hmu : (mat h).val.mulVec u = u := by
                rw [Classical.choose_spec (heig h), hc1, one_smul]
              ext ⟨z, hzQ⟩
              obtain ⟨hzP, t, ht⟩ := hzQ
              have h1 := hmat_mulVec h (Additive.ofMul ⟨z, hzP⟩)
              rw [ht, Matrix.mulVec_smul, hmu, ← ht] at h1
              have heq := b.equivFun.injective h1
              exact congrArg (fun w : W => w.toMul.1) heq.symm
            · intro hker
              let z₀ : Q := ⟨(b.equivFun.symm u).toMul.1, (b.equivFun.symm u).toMul.2, 1, by
                rw [ofMul_toMul, b.equivFun.apply_symm_apply, one_smul]⟩
              have hfix : h.1 * z₀.1 * h.1⁻¹ = z₀.1 :=
                congrArg (fun f : MulAut Q => (f z₀).1) hker
              have h1 := hmat_mulVec h (Additive.ofMul ⟨z₀.1, z₀.2.1⟩)
              have hz_repr : b.equivFun (Additive.ofMul ⟨z₀.1, z₀.2.1⟩) = u := by
                change b.equivFun (Additive.ofMul (b.equivFun.symm u).toMul) = u
                rw [ofMul_toMul, b.equivFun.apply_symm_apply]
              rw [hz_repr, Classical.choose_spec (heig h)] at h1
              have h2 : (conjAction P H h) ⟨z₀.1, z₀.2.1⟩ = ⟨z₀.1, z₀.2.1⟩ := Subtype.ext hfix
              simp only [toMul_ofMul] at h1
              rw [h2, hz_repr] at h1
              exact hc_uniq (χ h) 1 (by
                change (Classical.choose (heig h)).1 • u = (1 : (ZMod p)ˣ).1 • u
                rw [Units.val_one, one_smul]; exact h1)
          have hcyc_Q : IsCyclic (H ⧸ (conjAction Q H).ker) := by
            have hquot : (H ⧸ (conjAction Q H).ker) ≃* χ.range :=
              (QuotientGroup.quotientMulEquivOfEq hχ_ker.symm).trans (QuotientGroup.quotientKerEquivRange χ)
            have : IsCyclic χ.range := inferInstance
            exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
          have hfree_Q : ∀ h : H, h ∉ (conjAction Q H).ker → ∀ z : Q, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1 := by
            intro h hh z hfix
            have hc_ne1 : (χ h).1 ≠ 1 := fun h1 => hh (hχ_ker ▸ Units.ext h1)
            obtain ⟨hzP, t, ht⟩ := z.2
            have h1 := hmat_mulVec h (Additive.ofMul ⟨z.1, hzP⟩)
            have h2 : (conjAction P H h) ⟨z.1, hzP⟩ = ⟨z.1, hzP⟩ := Subtype.ext hfix
            simp only [toMul_ofMul] at h1
            rw [h2, ht, Matrix.mulVec_smul, Classical.choose_spec (heig h), smul_smul] at h1
            have hsub : (t * ((χ h).1 - 1)) • u = 0 := by
              rw [mul_sub, mul_one, sub_smul, sub_eq_zero]; exact h1
            have ht0 : t = 0 := (mul_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hu_ne)).resolve_right
              (sub_ne_zero.mpr hc_ne1)
            rw [ht0, zero_smul] at ht
            have hw0 : Additive.ofMul (⟨z.1, hzP⟩ : P) = 0 := b.equivFun.injective (ht.trans (map_zero _).symm)
            exact Subtype.ext (congrArg (fun w : W => w.toMul.1) hw0)
          exact ⟨Q, hQ_norm, hQ_le, hQ_card, fun _ => Iff.rfl, hcyc_Q, hfree_Q⟩
        obtain ⟨P₁, hP1_norm, hP1_le, hP1_card, hP1_mem, hcyc1, hfree1⟩ := makeSub u₁ hu₁_ne hu1_eig
        obtain ⟨P₂, hP2_norm, hP2_le, hP2_card, hP2_mem, hcyc2, hfree2⟩ := makeSub u₂ hu₂_ne hu2_eig
        have hinf12 : P₁ ⊓ P₂ = ⊥ := by
          rw [eq_bot_iff]
          rintro z ⟨hz1, hz2⟩
          obtain ⟨hzP, t₁, ht₁⟩ := (hP1_mem z).mp hz1
          obtain ⟨_, t₂, ht₂⟩ := (hP2_mem z).mp hz2
          have heq : t₁ • u₁ = t₂ • u₂ := ht₁.symm.trans ht₂
          have h0 := congrFun heq 0
          have h1 := congrFun heq 1
          simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
          have ht1_zero : t₁ = 0 := by
            have hmul : t₁ * (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) = 0 := by
              linear_combination u₂ 1 * h0 - u₂ 0 * h1
            exact (mul_eq_zero.mp hmul).resolve_right hu_det_ne
          rw [ht1_zero, zero_smul] at ht₁
          have hw0 : Additive.ofMul (⟨z, hzP⟩ : P) = 0 := b.equivFun.injective (ht₁.trans (map_zero _).symm)
          exact Subgroup.mem_bot.mpr (congrArg (fun w : W => w.toMul.1) hw0)
        have hsup12 : P₁ ⊔ P₂ = P := by
          apply le_antisymm (sup_le hP1_le hP2_le)
          intro z hzP
          let w := b.equivFun (Additive.ofMul ⟨z, hzP⟩)
          let Δ := u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0
          let α := (w 0 * u₂ 1 - w 1 * u₂ 0) / Δ
          let β := (u₁ 0 * w 1 - u₁ 1 * w 0) / Δ
          have hw_eq : w = α • u₁ + β • u₂ := cramer2_decomp u₁ u₂ w hu_det_ne
          let z₁ : P := (b.equivFun.symm (α • u₁)).toMul
          let z₂ : P := (b.equivFun.symm (β • u₂)).toMul
          have hz1_mem : z₁.1 ∈ P₁ := (hP1_mem z₁.1).mpr ⟨z₁.2, α, by
            change b.equivFun (Additive.ofMul (b.equivFun.symm (α • u₁)).toMul) = α • u₁
            rw [ofMul_toMul, b.equivFun.apply_symm_apply]⟩
          have hz2_mem : z₂.1 ∈ P₂ := (hP2_mem z₂.1).mpr ⟨z₂.2, β, by
            change b.equivFun (Additive.ofMul (b.equivFun.symm (β • u₂)).toMul) = β • u₂
            rw [ofMul_toMul, b.equivFun.apply_symm_apply]⟩
          have hz_mul : z = z₁.1 * z₂.1 := by
            have h1 : Additive.ofMul (⟨z, hzP⟩ : P) = Additive.ofMul z₁ + Additive.ofMul z₂ := by
              apply b.equivFun.injective
              rw [map_add]; simp only [z₁, z₂, ofMul_toMul, LinearEquiv.apply_symm_apply]
              exact hw_eq
            exact congrArg (fun w : W => w.toMul.1) h1
          rw [hz_mul]
          exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hz1_mem) (Subgroup.mem_sup_right hz2_mem)
        -- Helper to finish the Right branch given an ordered pair `(Q₁, Q₂)` with `d ≤ e`!
        have hfinish : ∀ (Q₁ Q₂ : Subgroup X) [Q₁.Normal] [Q₂.Normal],
            Q₁ ⊓ Q₂ = ⊥ → Q₁ ⊔ Q₂ = P → Nat.card Q₁ = p → Nat.card Q₂ = p →
            IsCyclic (H ⧸ (conjAction Q₁ H).ker) → IsCyclic (H ⧸ (conjAction Q₂ H).ker) →
            (∀ h : H, h ∉ (conjAction Q₁ H).ker → ∀ z : Q₁, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) →
            (∀ h : H, h ∉ (conjAction Q₂ H).ker → ∀ z : Q₂, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1) →
            (conjAction Q₁ H).ker.index ≤ (conjAction Q₂ H).ker.index →
            Nat.card P = p ^ 2 ∧
              ∃ (d e z : ℕ) (A B : Subgroup H) (_ : A.Normal) (_ : B.Normal),
                d ≤ e ∧
                d ∣ Nat.gcd P.index (p - 1) ∧ e ∣ Nat.gcd P.index (p - 1) ∧
                d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd P.index (d * e) ∧
                IsCyclic (H ⧸ A) ∧ Nat.card (H ⧸ A) = d ∧
                IsCyclic (H ⧸ B) ∧ Nat.card (H ⧸ B) = e ∧
                IsCyclic (A ⧸ ((A ⊓ B).subgroupOf A)) ∧ Nat.card (A ⧸ ((A ⊓ B).subgroupOf A)) = z / d ∧
                IsCyclic (B ⧸ ((A ⊓ B).subgroupOf B)) ∧ Nat.card (B ⧸ ((A ⊓ B).subgroupOf B)) = z / e ∧
                classNum X = classNum H + (p - 1) / d * classNum A + (p - 1) / e * classNum B +
                  (p - 1) * (p - 1) / z * classNum (A ⊓ B : Subgroup H) := by
          intro Q₁ Q₂ _ _ hinfQ hsupQ hQ1c hQ2c hcycQ1 hcycQ2 hfreeQ1 hfreeQ2 hle
          obtain ⟨hd_dvd, he_dvd, hdz, hez, hz_dvd, hAC, hBC, hclass8⟩ :=
            coprime_semidirect_double_free P Q₁ Q₂ H hcomp hcop_PH hinfQ hsupQ hfreeQ1 hfreeQ2
          rw [hHcard] at hd_dvd he_dvd hz_dvd
          rw [hQ1c] at hd_dvd hclass8
          rw [hQ2c] at he_dvd hclass8
          obtain ⟨hcycAC, hcardAC⟩ := hAC hcycQ2
          obtain ⟨hcycBC, hcardBC⟩ := hBC hcycQ1
          exact ⟨hP_sq, (conjAction Q₁ H).ker.index, (conjAction Q₂ H).ker.index,
            ((conjAction Q₁ H).ker ⊓ (conjAction Q₂ H).ker).index,
            (conjAction Q₁ H).ker, (conjAction Q₂ H).ker, inferInstance, inferInstance,
            hle, hd_dvd, he_dvd, hdz, hez, hz_dvd,
            hcycQ1, (Subgroup.index_eq_card _).symm,
            hcycQ2, (Subgroup.index_eq_card _).symm,
            hcycAC, hcardAC, hcycBC, hcardBC, hclass8⟩
        by_cases hle : (conjAction P₁ H).ker.index ≤ (conjAction P₂ H).ker.index
        · exact hfinish P₁ P₂ hinf12 hsup12 hP1_card hP2_card hcyc1 hcyc2 hfree1 hfree2 hle
        · exact hfinish P₂ P₁ (by rw [inf_comm]; exact hinf12) (by rw [sup_comm]; exact hsup12)
            hP2_card hP1_card hcyc2 hcyc1 hfree2 hfree1 (by omega)
      · -- **Case F2: Frobenius swaps `q₁` and `q₂`** -> `χ₂ = χ₁^p`, `H/A ↪ Kˣ` cyclic, free -> Left branch (Eq. 7)!
        left
        have hχ2_eq : ∀ h : H, χ₂ h = (χ₁ h) ^ p := by
          intro h
          have hrel := (projLine_mk_eq_iff _ _).mp hf1_swap
          obtain ⟨c, hc⟩ := projLine_eq_imp_exists_smul hrel
          -- `c.1 • (frobVec v₁).1 = v₂.1`, so `matK h *ᵥ v₂ = (χ₁ h)^p • v₂`!
          have hmul : (matK h).val.mulVec v₂.1 = ((χ₁ h) ^ p).1 • v₂.1 := by
            rw [← hc, Matrix.mulVec_smul, hfrob_comm h v₁]
            ext i
            simp only [frobVec, mulVecNZ, hχ1_spec h, Pi.smul_apply, smul_eq_mul, mul_pow,
              Units.val_pow_eq_pow_val]
            ring
          exact hsmul_uniq v₂ (χ₂ h) ((χ₁ h) ^ p) ((hχ2_spec h).symm.trans hmul)
        have hχ1_ker : χ₁.ker = (conjAction P H).ker := by
          rw [← hmat_ker]
          ext h
          constructor
          · intro hker
            have hc1 : (χ₁ h).1 = 1 := congrArg Units.val hker
            have hc2 : (χ₂ h).1 = 1 := by
              rw [hχ2_eq h, Units.val_pow_eq_pow_val, hc1, one_pow]
            have hfix_all : ∀ w : Fin 2 → K, (matK h).val.mulVec w = w := by
              intro w
              let Δ := v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0
              let α := (w 0 * v₂.1 1 - w 1 * v₂.1 0) / Δ
              let β := (v₁.1 0 * w 1 - v₁.1 1 * w 0) / Δ
              have hw : w = α • v₁.1 + β • v₂.1 := cramer2_decomp v₁.1 v₂.1 w hdet_ne
              rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                hχ1_spec h, hχ2_spec h, hc1, hc2, one_smul, one_smul]
            have hcol0 := hfix_all ![1, 0]
            have hcol1 := hfix_all ![0, 1]
            apply Units.ext
            ext i j
            rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
            · apply RingHom.injective ι
              first
              | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matK, glMapRingHom] using congrFun hcol0 0
              | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matK, glMapRingHom] using congrFun hcol1 0
              | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matK, glMapRingHom] using congrFun hcol0 1
              | simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matK, glMapRingHom] using congrFun hcol1 1
          · intro hker
            have h1 : (matK h).val = 1 := by
              have hm1 : mat h = 1 := hker
              change (glMapRingHom ι (mat h)).val = 1
              rw [hm1, map_one]; rfl
            have h2 := hχ1_spec h
            rw [h1, Matrix.one_mulVec] at h2
            exact hsmul_uniq v₁ (χ₁ h) 1 (h2.symm.trans (one_smul K v₁.1).symm)
        have hfree : ∀ h : H, h ∉ (conjAction P H).ker → ∀ z : P, h.1 * z.1 * h.1⁻¹ = z.1 → z = 1 := by
          intro h hhA z hfix
          have hc1_ne : (χ₁ h).1 ≠ 1 := fun h1 => hhA (hχ1_ker ▸ Units.ext h1)
          have hc2_ne : (χ₂ h).1 ≠ 1 := by
            rw [hχ2_eq h, Units.val_pow_eq_pow_val]
            intro h1
            apply hc1_ne
            have hsub : ((χ₁ h).1 - 1) ^ p = 0 := by rw [sub_pow_char, one_pow, h1, sub_self]
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
          let w : Fin 2 → K := fun i => ι (b.equivFun (Additive.ofMul z) i)
          have hAw : (matK h).val.mulVec w = w := by
            have h1 := hmat_mulVec h (Additive.ofMul z)
            have h2 : (conjAction P H h) z = z := Subtype.ext hfix
            simp only [toMul_ofMul] at h1
            rw [h2] at h1
            ext i
            have hi := congrArg ι (congrFun h1 i)
            simpa [matK, glMapRingHom, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              Matrix.map_apply, map_add, map_mul] using hi
          -- Expand `w = α • v₁ + β • v₂`; since `χ₁ h ≠ 1` and `χ₂ h ≠ 1`, `α = β = 0`, so `w = 0`!
          let Δ := v₁.1 0 * v₂.1 1 - v₁.1 1 * v₂.1 0
          let α := (w 0 * v₂.1 1 - w 1 * v₂.1 0) / Δ
          let β := (v₁.1 0 * w 1 - v₁.1 1 * w 0) / Δ
          have hw : w = α • v₁.1 + β • v₂.1 := cramer2_decomp v₁.1 v₂.1 w hdet_ne
          have hdiff : (α * ((χ₁ h).1 - 1)) • v₁.1 + (β * ((χ₂ h).1 - 1)) • v₂.1 = 0 := by
            have h1 : (α * (χ₁ h).1) • v₁.1 + (β * (χ₂ h).1) • v₂.1 = α • v₁.1 + β • v₂.1 := by
              calc (α * (χ₁ h).1) • v₁.1 + (β * (χ₂ h).1) • v₂.1
                  = (matK h).val.mulVec (α • v₁.1 + β • v₂.1) := by
                    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
                      hχ1_spec h, hχ2_spec h, smul_smul, smul_smul]
                _ = (matK h).val.mulVec w := by rw [← hw]
                _ = w := hAw
                _ = α • v₁.1 + β • v₂.1 := hw
            ext i
            have hi := congrFun h1 i
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
            linear_combination hi
          have hd0 := congrFun hdiff 0
          have hd1 := congrFun hdiff 1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hd0 hd1
          have hα0 : α = 0 := by
            have hmul : α * ((χ₁ h).1 - 1) * Δ = 0 := by
              simp only [Δ]; linear_combination v₂.1 1 * hd0 - v₂.1 0 * hd1
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)).resolve_right
              (sub_ne_zero.mpr hc1_ne)
          have hβ0 : β = 0 := by
            have hmul : β * ((χ₂ h).1 - 1) * Δ = 0 := by
              simp only [Δ]; linear_combination v₁.1 0 * hd1 - v₁.1 1 * hd0
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdet_ne)).resolve_right
              (sub_ne_zero.mpr hc2_ne)
          have hw0 : w = 0 := by rw [hw, hα0, hβ0]; simp
          have hrepr0 : b.equivFun (Additive.ofMul z) = 0 := by
            ext i; exact RingHom.injective ι (by simpa [w, map_zero] using congrFun hw0 i)
          exact b.equivFun.injective (hrepr0.trans (map_zero _).symm)
        let A := (conjAction P H).ker
        let d := A.index
        obtain ⟨hd_dvd, hclass⟩ := coprime_semidirect_single_free P H hcomp hcop_PH hfree
        have hcyc_HA : IsCyclic (H ⧸ A) := by
          have hquot : (H ⧸ A) ≃* χ₁.range :=
            (QuotientGroup.quotientMulEquivOfEq hχ1_ker.symm).trans (QuotientGroup.quotientKerEquivRange χ₁)
          have : IsCyclic χ₁.range := inferInstance
          exact isCyclic_of_surjective hquot.symm.toMonoidHom hquot.symm.surjective
        refine ⟨d, A, inferInstance, hcyc_HA, (Subgroup.index_eq_card A).symm, hHcard ▸ hd_dvd, hclass⟩

end NormalSylowDichotomy

end Kourovka2052
