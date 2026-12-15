module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Conj
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Step D: the dihedral count

Let `τ, t` be fixed-point-free involutions of a set of 8 points and `g = τ t`. If `g` has exactly
two fixed points, then `g` has order 3.

The union of the two perfect matchings `τ` and `t` is a disjoint union of alternating cycles, and
`g` rotates each cycle of length `2m` by two steps. Here we argue directly with orbits:

* every "reflection" `τ g^k` is conjugate to `τ` or to `t`, hence fixed point free
  (`refl_apply_ne`);
* for a point `y` not fixed by `g`, if `g² y = y` then the six points `p, q, y, g y, τ y, τ g y`
  together with any further point `z`, `τ z` and `t z` give nine distinct points;
* otherwise, if `g³ y ≠ y`, then `p, q, g^i y, τ g^i y` (`0 ≤ i ≤ 3`) give ten distinct points.

Both contradict `|X| = 8`, so `g³ = 1`.
-/

namespace SemiClifford4Q

namespace Dihedral

open Equiv

variable {α : Type*} {τ t : Perm α}

lemma inv_eq_self_of_mul_self (h : τ * τ = 1) : τ⁻¹ = τ :=
  inv_eq_of_mul_eq_one_right h

/-- `τ g^k = g^{-k} τ` for `g = τ t`. -/
lemma mul_zpow_eq (hτ : τ * τ = 1) (ht : t * t = 1) (k : ℤ) :
    τ * (τ * t) ^ k = (τ * t) ^ (-k) * τ := by
  have h1 : τ * (τ * t) * τ⁻¹ = (τ * t)⁻¹ := by
    rw [mul_inv_rev, inv_eq_self_of_mul_self hτ, inv_eq_self_of_mul_self ht, ← mul_assoc, hτ,
      one_mul]
  have h2 := conj_zpow (i := k) (a := τ) (b := τ * t)
  rw [h1, inv_zpow, ← zpow_neg] at h2
  rw [h2, inv_eq_self_of_mul_self hτ, mul_assoc, mul_assoc, hτ, mul_one]

/-- An even reflection `τ g^{2m} = g^{-m} τ g^m` is conjugate to `τ`, hence fixed point free. -/
lemma even_refl_ne (hτ : τ * τ = 1) (ht : t * t = 1) (hτf : ∀ y, τ y ≠ y) (m : ℤ) (w : α) :
    τ (((τ * t) ^ (2 * m)) w) ≠ w := by
  have e : τ * (τ * t) ^ (2 * m) = (τ * t) ^ (-m) * τ * (τ * t) ^ m := by
    rw [two_mul, zpow_add, ← mul_assoc, mul_zpow_eq hτ ht m]
  intro h
  have h' := congrArg (· w) e
  simp only [Perm.mul_apply] at h'
  rw [h'] at h
  rw [zpow_neg, Perm.inv_eq_iff_eq] at h
  exact hτf _ h

/-- Every reflection `τ g^k` (`g = τ t`) is fixed point free: `τ g^{2m}` is conjugate to `τ` and
`τ g^{2m+1} = t g^{2m}` is conjugate to `t`. -/
lemma refl_apply_ne (hτ : τ * τ = 1) (ht : t * t = 1) (hτf : ∀ y, τ y ≠ y) (htf : ∀ y, t y ≠ y)
    (k : ℤ) (w : α) : τ (((τ * t) ^ k) w) ≠ w := by
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
  · exact even_refl_ne hτ ht hτf m w
  · have h1 : (τ * t) ^ (2 * m + 1) = (τ * t) * (τ * t) ^ (2 * m) := by
      rw [add_comm, zpow_one_add]
    have h2 : (τ * t) ^ (2 * m) = (t * τ) ^ (2 * -m) := by
      have : t * τ = (τ * t)⁻¹ := by
        rw [mul_inv_rev, inv_eq_self_of_mul_self hτ, inv_eq_self_of_mul_self ht]
      rw [this, inv_zpow, ← zpow_neg, mul_neg, neg_neg]
    have hττ : ∀ x, τ (τ x) = x := fun x => by rw [← Perm.mul_apply, hτ, Perm.one_apply]
    rw [h1, Perm.mul_apply, Perm.mul_apply, hττ, h2]
    exact even_refl_ne ht hτ htf (-m) w

/-- A point outside a short list, in a type of size `8`. -/
lemma exists_not_mem [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 8) (l : List α)
    (hl : l.length < 8) : ∃ z, z ∉ l := by
  have hlt : l.toFinset.card < (Finset.univ : Finset α).card := by
    rw [Finset.card_univ, hcard]
    exact lt_of_le_of_lt (List.toFinset_card_le l) hl
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨z, by simpa using hz⟩

/-- **Step D.** Let `τ, t` be fixed-point-free involutions of a set of `8` points. If `g = τ t`
has exactly two fixed points `p ≠ q`, then `g` has order `3`. -/
theorem orderOf_eq_three [Fintype α] [DecidableEq α] (hcard : Fintype.card α = 8)
    (hτ : τ * τ = 1) (ht : t * t = 1) (hτf : ∀ y, τ y ≠ y) (htf : ∀ y, t y ≠ y)
    {p q : α} (hpq : p ≠ q) (hfix : ∀ y, (τ * t) y = y ↔ y = p ∨ y = q) :
    orderOf (τ * t) = 3 := by
  have hττ : ∀ x, τ (τ x) = x := fun x => by rw [← Perm.mul_apply, hτ, Perm.one_apply]
  have htt : ∀ x, t (t x) = x := fun x => by rw [← Perm.mul_apply, ht, Perm.one_apply]
  have hg : ∀ x, (τ * t) x = τ (t x) := fun _ => rfl
  -- `g (τ (g w)) = τ w`
  have hR : ∀ w, (τ * t) (τ ((τ * t) w)) = τ w := fun w => by rw [hg, hg, hττ, htt]
  -- `τ` maps fixed points of `g` to fixed points of `g`
  have hfixτ : ∀ w, (τ * t) w = w → (τ * t) (τ w) = τ w := by
    intro w hw
    have := hR w
    rwa [hw] at this
  have hne : ∀ w, (τ * t) w ≠ w → w ≠ p ∧ w ≠ q := fun w hw =>
    ⟨fun h => hw ((hfix w).2 (Or.inl h)), fun h => hw ((hfix w).2 (Or.inr h))⟩
  have key : ∀ y, ((τ * t) ^ 3) y = y := by
    intro y
    by_cases hy : (τ * t) y = y
    · generalize τ * t = g at hy ⊢
      rw [pow_three, Perm.mul_apply, Perm.mul_apply, hy, hy, hy]
    have nf : ∀ k : ℕ, (τ * t) (((τ * t) ^ k) y) ≠ ((τ * t) ^ k) y := by
      intro k h
      apply hy
      apply ((τ * t) ^ k).injective
      rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, h]
    have nfτ : ∀ k : ℕ, (τ * t) (τ (((τ * t) ^ k) y)) ≠ τ (((τ * t) ^ k) y) := by
      intro k h
      apply nf k
      have := hfixτ _ h
      rwa [hττ] at this
    have hPQ : ∀ i j : ℕ, ((τ * t) ^ i) y ≠ τ (((τ * t) ^ j) y) := by
      intro i j h
      have hz : ((τ * t) ^ ((j : ℤ) - i)) (((τ * t) ^ i) y) = ((τ * t) ^ j) y := by
        rw [← Perm.mul_apply, ← zpow_natCast (τ * t) i, ← zpow_add, sub_add_cancel,
          zpow_natCast]
      apply refl_apply_ne hτ ht hτf htf ((j : ℤ) - i) (((τ * t) ^ i) y)
      rw [hz]
      exact h.symm
    by_cases h2 : ((τ * t) ^ 2) y = y
    · -- Case `g² y = y`: nine distinct points.
      exfalso
      have hgg : (τ * t) ((τ * t) y) = y := by rwa [pow_two, Perm.mul_apply] at h2
      have nf1 : (τ * t) ((τ * t) y) ≠ (τ * t) y := by simpa only [pow_one] using nf 1
      have nfτ0 : (τ * t) (τ y) ≠ τ y := by simpa only [pow_zero, Perm.one_apply] using nfτ 0
      have nfτ1 : (τ * t) (τ ((τ * t) y)) ≠ τ ((τ * t) y) := by
        simpa only [pow_one] using nfτ 1
      have hP10 : (τ * t) y ≠ τ y := by simpa only [pow_one, pow_zero, Perm.one_apply] using hPQ 1 0
      have hP01 : y ≠ τ ((τ * t) y) := by
        simpa only [pow_one, pow_zero, Perm.one_apply] using hPQ 0 1
      set S6 : List α := [p, q, y, (τ * t) y, τ y, τ ((τ * t) y)] with hS6
      have hS6nd : S6.Nodup := by
        simp only [hS6, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨hpq, (hne y hy).1.symm, (hne _ nf1).1.symm, (hne _ nfτ0).1.symm,
          (hne _ nfτ1).1.symm⟩, ⟨(hne y hy).2.symm, (hne _ nf1).2.symm, (hne _ nfτ0).2.symm,
          (hne _ nfτ1).2.symm⟩, ⟨fun h => hy h.symm, fun h => hτf y h.symm, hP01⟩,
          ⟨hP10, fun h => hτf _ h.symm⟩, fun h => hy (τ.injective h).symm⟩
      have hτS : ∀ s ∈ S6, τ s ∈ S6 := by
        intro s hs
        simp only [hS6, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · rcases (hfix _).1 (hfixτ _ ((hfix _).2 (Or.inl rfl))) with h | h <;> simp [h]
        · rcases (hfix _).1 (hfixτ _ ((hfix _).2 (Or.inr rfl))) with h | h <;> simp [h]
        · simp
        · simp
        · simp [hττ]
        · simp [hττ]
      have hgS : ∀ s ∈ S6, ∃ s' ∈ S6, (τ * t) s' = s := by
        intro s hs
        simp only [hS6, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨s, by simp [hS6], (hfix _).2 (Or.inl rfl)⟩
        · exact ⟨s, by simp [hS6], (hfix _).2 (Or.inr rfl)⟩
        · exact ⟨(τ * t) s, by simp [hS6], hgg⟩
        · exact ⟨y, by simp [hS6], rfl⟩
        · exact ⟨τ ((τ * t) y), by simp [hS6], hR y⟩
        · refine ⟨τ y, by simp [hS6], ?_⟩
          have := hR ((τ * t) y)
          rwa [hgg] at this
      obtain ⟨z, hz⟩ := exists_not_mem hcard S6 (by simp [hS6])
      have hτz : τ z ∉ S6 := fun h => hz (by simpa [hττ] using hτS _ h)
      have htz : t z ∉ S6 := by
        intro h
        have h1 : (τ * t) z ∈ S6 := by simpa [hg, hττ] using hτS _ h
        obtain ⟨s', hs', hs'z⟩ := hgS _ h1
        exact hz ((τ * t).injective hs'z ▸ hs')
      have hzτt : τ z ≠ t z := by
        intro h
        have hfz : (τ * t) z = z := by rw [hg, ← h, hττ]
        rcases (hfix z).1 hfz with rfl | rfl <;> simp [hS6] at hz
      have hL : (S6 ++ [z, τ z, t z]).Nodup := by
        refine List.nodup_append.2 ⟨hS6nd, ?_, ?_⟩
        · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true]
          exact ⟨⟨fun h => hτf z h.symm, fun h => htf z h.symm⟩, hzτt⟩
        · intro a ha b hb hab
          subst hab
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact hz ha
          · exact hτz ha
          · exact htz ha
      have := hL.length_le_card
      simp [hS6, hcard] at this
    · by_contra h3
      have hPP : ∀ i j : ℕ, i < j → j ≤ 3 → ((τ * t) ^ i) y ≠ ((τ * t) ^ j) y := by
        intro i j hij hj h
        have hd : ((τ * t) ^ (j - i)) y = y := by
          apply ((τ * t) ^ i).injective
          rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
          exact h.symm
        have : j - i = 1 ∨ j - i = 2 ∨ j - i = 3 := by omega
        rcases this with hji | hji | hji <;> rw [hji] at hd
        · exact hy (by simpa only [pow_one] using hd)
        · exact h2 hd
        · exact h3 hd
      have hL : ([p, q] ++ ((List.range 4).map fun i => ((τ * t) ^ i) y) ++
          ((List.range 4).map fun i => τ (((τ * t) ^ i) y))).Nodup := by
        refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨by simpa using hpq, ?_, ?_⟩, ?_, ?_⟩
        · refine List.Nodup.map_on ?_ List.nodup_range
          intro i hi j hj hij
          simp only [List.mem_range] at hi hj
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with h | h
          · exact hPP i j h (by omega) hij
          · exact hPP j i h (by omega) hij.symm
        · intro a ha b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            List.mem_range] at ha hb
          obtain ⟨i, -, rfl⟩ := hb
          rcases ha with rfl | rfl
          · exact fun h => (hne _ (nf i)).1 h.symm
          · exact fun h => (hne _ (nf i)).2 h.symm
        · refine List.Nodup.map_on ?_ List.nodup_range
          intro i hi j hj hij
          simp only [List.mem_range] at hi hj
          by_contra hne'
          rcases lt_or_gt_of_ne hne' with h | h
          · exact hPP i j h (by omega) (τ.injective hij)
          · exact hPP j i h (by omega) (τ.injective hij).symm
        · intro a ha b hb
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
            List.mem_range] at ha hb
          obtain ⟨j, -, rfl⟩ := hb
          rcases ha with (rfl | rfl) | ⟨i, -, rfl⟩
          · exact fun h => (hne _ (nfτ j)).1 h.symm
          · exact fun h => (hne _ (nfτ j)).2 h.symm
          · exact hPQ i j
      have := hL.length_le_card
      simp [hcard] at this
  have hg3 : (τ * t) ^ 3 = 1 := Perm.ext key
  have hg1 : τ * t ≠ 1 := by
    obtain ⟨y, hy⟩ := exists_not_mem hcard [p, q] (by simp)
    intro h1
    have : (τ * t) y = y := by rw [h1, Perm.one_apply]
    rcases (hfix y).1 this with rfl | rfl <;> simp at hy
  exact orderOf_eq_prime hg3 hg1

end Dihedral

end SemiClifford4Q
