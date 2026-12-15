module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact finite permutation counting for relative order around a pivot

This module proves the exact counting lemma (`card_perm_lt_and_gt`) and its rational probability
corollary (`prob_perm_lt_and_gt`): for a pivot `v : Fin n` and disjoint finsets `A, B : Finset (Fin n)`
not containing `v`, the number of permutations `L : Equiv.Perm (Fin n)` placing all of `A` below `v`
and all of `B` above `v` satisfies

`card(good) * (|A| + |B| + 1)! = n! * |A|! * |B|!`,

so the probability under a uniform permutation is `|A|! * |B|! / (|A| + |B| + 1)!`.
-/

namespace Bonsai69

open scoped BigOperators

private lemma card_equiv_fin {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : Fintype.card α = m) :
    Fintype.card (α ≃ Fin m) = Nat.factorial m := by
  let e : α ≃ Fin m := Fintype.equivFinOfCardEq hm
  have h : (α ≃ Fin m) ≃ Equiv.Perm (Fin m) :=
    { toFun := fun f => e.symm.trans f
      invFun := fun g => e.trans g
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }
  rw [Fintype.card_congr h, Fintype.card_perm, Fintype.card_fin]

private lemma card_fin_lt {k : ℕ} (c : Fin k) :
    (Finset.univ.filter (fun i : Fin k => i < c)).card = c.val := by
  have h : {i : Fin k // i < c} ≃ Fin c.val :=
    { toFun := fun i => ⟨i.1.val, i.2⟩
      invFun := fun j => ⟨⟨j.val, Nat.lt_trans j.isLt c.isLt⟩, j.isLt⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun j => by ext; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr h, Fintype.card_fin]

private lemma card_fin_gt {k : ℕ} (c : Fin k) :
    (Finset.univ.filter (fun i : Fin k => c < i)).card = k - 1 - c.val := by
  have h : {i : Fin k // c < i} ≃ Fin (k - 1 - c.val) :=
    { toFun := fun i => ⟨i.1.val - (c.val + 1), by
        have h1 : c.val < i.1.val := i.2
        have h2 : i.1.val < k := i.1.isLt
        omega⟩
      invFun := fun j => ⟨⟨c.val + 1 + j.val, by
        have h1 : j.val < k - 1 - c.val := j.isLt
        have h2 : c.val < k := c.isLt
        omega⟩, by
        change c.val < c.val + 1 + j.val
        omega⟩
      left_inv := fun i => by
        ext
        have h1 : c.val < i.1.val := i.2
        change c.val + 1 + (i.1.val - (c.val + 1)) = i.1.val
        omega
      right_inv := fun j => by
        ext
        change c.val + 1 + j.val - (c.val + 1) = j.val
        omega }
  rw [← Fintype.card_subtype, Fintype.card_congr h, Fintype.card_fin]

private lemma card_equiv_split {n : ℕ} (v : Fin n) (A B : Finset (Fin n))
    (hvA : v ∉ A) (hvB : v ∉ B) (hAB : Disjoint A B) :
    let U : Finset (Fin n) := insert v (A ∪ B)
    let k : ℕ := A.card + B.card + 1
    (Finset.univ.filter (fun ψ : {x : Fin n // x ∈ U} ≃ Fin k =>
      (∀ a : Fin n, (ha : a ∈ A) →
        ψ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
        ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) ∧
      (∀ b : Fin n, (hb : b ∈ B) →
        ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
        ψ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩))).card
    = Nat.factorial A.card * Nat.factorial B.card := by
  intro U k
  have hvU : v ∉ A ∪ B := by
    simp [hvA, hvB]
  have hUcard : U.card = k := by
    dsimp [U, k]
    rw [Finset.card_insert_of_notMem hvU, Finset.card_union_of_disjoint hAB]
  have hval : ∀ (ψ : {x : Fin n // x ∈ U} ≃ Fin k),
      (∀ a : Fin n, (ha : a ∈ A) →
        ψ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
        ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) →
      (∀ b : Fin n, (hb : b ∈ B) →
        ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
        ψ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩) →
      (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val = A.card := by
    intro ψ hA hB
    set c : Fin k := ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩
    have hA_le : A.card ≤ c.val := by
      have hsub : (A.attach.image (fun a =>
          ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩)) ⊆
          Finset.univ.filter (fun i : Fin k => i < c) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨a, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA a.1 a.2⟩
      have hinj : Set.InjOn (fun a : {x // x ∈ A} =>
          ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩)
          (A.attach : Set {x // x ∈ A}) := by
        intro a₁ _ a₂ _ heq
        have := ψ.injective heq
        exact Subtype.ext (Subtype.mk.inj this)
      calc A.card = A.attach.card := (Finset.card_attach).symm
        _ = (A.attach.image (fun a =>
              ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter (fun i : Fin k => i < c)).card := Finset.card_le_card hsub
        _ = c.val := card_fin_lt c
    have hB_le : B.card ≤ k - 1 - c.val := by
      have hsub : (B.attach.image (fun b =>
          ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩)) ⊆
          Finset.univ.filter (fun i : Fin k => c < i) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨b, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB b.1 b.2⟩
      have hinj : Set.InjOn (fun b : {x // x ∈ B} =>
          ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩)
          (B.attach : Set {x // x ∈ B}) := by
        intro b₁ _ b₂ _ heq
        have := ψ.injective heq
        exact Subtype.ext (Subtype.mk.inj this)
      calc B.card = B.attach.card := (Finset.card_attach).symm
        _ = (B.attach.image (fun b =>
              ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.univ.filter (fun i : Fin k => c < i)).card := Finset.card_le_card hsub
        _ = k - 1 - c.val := card_fin_gt c
    have hc_lt : c.val < k := c.isLt
    dsimp [k] at hB_le hc_lt
    omega
  let GoodSub := {ψ : {x : Fin n // x ∈ U} ≃ Fin k //
    (∀ a : Fin n, (ha : a ∈ A) →
      ψ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
      ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) ∧
    (∀ b : Fin n, (hb : b ∈ B) →
      ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
      ψ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩)}
  have hGoodEquiv : GoodSub ≃ ({x : Fin n // x ∈ A} ≃ Fin A.card) × ({x : Fin n // x ∈ B} ≃ Fin B.card) :=
    { toFun := fun ⟨ψ, hA, hB⟩ =>
        have hv_eq : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val = A.card := hval ψ hA hB
        let fA : {x : Fin n // x ∈ A} → Fin A.card := fun a =>
          ⟨(ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩).val, by
            have hlt : (ψ ⟨a.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a.2)⟩).val <
                (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val := hA a.1 a.2
            omega⟩
        have hfA_inj : Function.Injective fA := by
          intro a₁ a₂ heq
          have h1 : (ψ ⟨a₁.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a₁.2)⟩).val =
              (ψ ⟨a₂.1, Finset.mem_insert_of_mem (Finset.mem_union_left B a₂.2)⟩).val :=
            congrArg (fun x : Fin A.card => x.val) heq
          have h2 := ψ.injective (Fin.ext h1)
          exact Subtype.ext (Subtype.mk.inj h2)
        have hfA_bij : Function.Bijective fA :=
          (Fintype.bijective_iff_injective_and_card fA).2 ⟨hfA_inj, by simp⟩
        let fB : {x : Fin n // x ∈ B} → Fin B.card := fun b =>
          ⟨(ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩).val - (A.card + 1), by
            have hgt : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val <
                (ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩).val := hB b.1 b.2
            have hlt := (ψ ⟨b.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b.2)⟩).isLt
            dsimp [k] at hlt
            omega⟩
        have hfB_inj : Function.Injective fB := by
          intro b₁ b₂ heq
          have h1 : (ψ ⟨b₁.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₁.2)⟩).val - (A.card + 1) =
              (ψ ⟨b₂.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₂.2)⟩).val - (A.card + 1) :=
            congrArg Fin.val heq
          have hgt₁ : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val <
              (ψ ⟨b₁.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₁.2)⟩).val := hB b₁.1 b₁.2
          have hgt₂ : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val <
              (ψ ⟨b₂.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₂.2)⟩).val := hB b₂.1 b₂.2
          have hval_eq : (ψ ⟨b₁.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₁.2)⟩).val =
              (ψ ⟨b₂.1, Finset.mem_insert_of_mem (Finset.mem_union_right A b₂.2)⟩).val := by omega
          have h2 := ψ.injective (Fin.ext hval_eq)
          exact Subtype.ext (Subtype.mk.inj h2)
        have hfB_bij : Function.Bijective fB :=
          (Fintype.bijective_iff_injective_and_card fB).2 ⟨hfB_inj, by simp⟩
        (Equiv.ofBijective fA hfA_bij, Equiv.ofBijective fB hfB_bij)
      invFun := fun ⟨ψA, ψB⟩ =>
        let f : {x : Fin n // x ∈ U} → Fin k := fun u =>
          if ha : u.1 ∈ A then
            ⟨(ψA ⟨u.1, ha⟩).val, by
              have := (ψA ⟨u.1, ha⟩).isLt
              dsimp [k]; omega⟩
          else if hb : u.1 ∈ B then
            ⟨A.card + 1 + (ψB ⟨u.1, hb⟩).val, by
              have := (ψB ⟨u.1, hb⟩).isLt
              dsimp [k]; omega⟩
          else
            ⟨A.card, by dsimp [k]; omega⟩
        have hf_inj : Function.Injective f := by
          intro u₁ u₂ heq
          have hval_eq : (f u₁).val = (f u₂).val := congrArg Fin.val heq
          dsimp [f] at hval_eq
          by_cases ha₁ : u₁.1 ∈ A <;> by_cases ha₂ : u₂.1 ∈ A
          · simp only [ha₁, ha₂, ↓reduceDIte] at hval_eq
            have := ψA.injective (Fin.ext hval_eq)
            exact Subtype.ext (Subtype.mk.inj this)
          · simp only [ha₁, ha₂, ↓reduceDIte] at hval_eq
            by_cases hb₂ : u₂.1 ∈ B
            · simp only [hb₂, ↓reduceDIte] at hval_eq
              have := (ψA ⟨u₁.1, ha₁⟩).isLt
              omega
            · simp only [hb₂, ↓reduceDIte] at hval_eq
              have := (ψA ⟨u₁.1, ha₁⟩).isLt
              omega
          · simp only [ha₁, ha₂, ↓reduceDIte] at hval_eq
            by_cases hb₁ : u₁.1 ∈ B
            · simp only [hb₁, ↓reduceDIte] at hval_eq
              have := (ψA ⟨u₂.1, ha₂⟩).isLt
              omega
            · simp only [hb₁, ↓reduceDIte] at hval_eq
              have := (ψA ⟨u₂.1, ha₂⟩).isLt
              omega
          · simp only [ha₁, ha₂, ↓reduceDIte] at hval_eq
            by_cases hb₁ : u₁.1 ∈ B <;> by_cases hb₂ : u₂.1 ∈ B
            · simp only [hb₁, hb₂, ↓reduceDIte] at hval_eq
              have hB_eq : (ψB ⟨u₁.1, hb₁⟩).val = (ψB ⟨u₂.1, hb₂⟩).val := by omega
              have := ψB.injective (Fin.ext hB_eq)
              exact Subtype.ext (Subtype.mk.inj this)
            · simp only [hb₁, hb₂, ↓reduceDIte] at hval_eq
              omega
            · simp only [hb₁, hb₂, ↓reduceDIte] at hval_eq
              omega
            · have hu₁ : u₁.1 = v := by
                have hmem := Finset.mem_insert.mp u₁.2
                rcases hmem with h | hAB₁
                · exact h
                · rcases Finset.mem_union.mp hAB₁ with hA₁ | hB₁
                  · exact absurd hA₁ ha₁
                  · exact absurd hB₁ hb₁
              have hu₂ : u₂.1 = v := by
                have hmem := Finset.mem_insert.mp u₂.2
                rcases hmem with h | hAB₂
                · exact h
                · rcases Finset.mem_union.mp hAB₂ with hA₂ | hB₂
                  · exact absurd hA₂ ha₂
                  · exact absurd hB₂ hb₂
              exact Subtype.ext (hu₁.trans hu₂.symm)
        have hf_bij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).2 ⟨hf_inj, by
            rw [Fintype.card_coe, hUcard, Fintype.card_fin]⟩
        ⟨Equiv.ofBijective f hf_bij, by
          constructor
          · intro a ha
            change f ⟨a, _⟩ < f ⟨v, _⟩
            dsimp [f]
            simp only [ha, hvA, hvB, ↓reduceDIte]
            exact (ψA ⟨a, ha⟩).isLt
          · intro b hb
            have hbA : b ∉ A := Finset.disjoint_right.mp hAB hb
            change f ⟨v, _⟩ < f ⟨b, _⟩
            dsimp [f]
            simp only [hvA, hvB, hbA, hb, ↓reduceDIte]
            change A.card < A.card + 1 + (ψB ⟨b, hb⟩).val
            omega⟩
      left_inv := fun ⟨ψ, hA, hB⟩ => by
        apply Subtype.ext
        ext u
        have hv_eq : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val = A.card := hval ψ hA hB
        dsimp only
        rw [Equiv.ofBijective_apply]
        by_cases ha : u.1 ∈ A
        · simp only [ha, ↓reduceDIte, Equiv.ofBijective_apply]
        · by_cases hb : u.1 ∈ B
          · simp only [ha, hb, ↓reduceDIte, Equiv.ofBijective_apply]
            have hgt : (ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩).val <
                (ψ ⟨u.1, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩).val := hB u.1 hb
            have hu_eq : (⟨u.1, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩ :
                {x : Fin n // x ∈ U}) = u := Subtype.ext rfl
            rw [hu_eq] at hgt ⊢
            omega
          · simp only [ha, hb, ↓reduceDIte]
            have hu_v : u = ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ := by
              apply Subtype.ext
              rcases Finset.mem_insert.mp u.2 with h | hABu
              · exact h
              · rcases Finset.mem_union.mp hABu with hAu | hBu
                · exact absurd hAu ha
                · exact absurd hBu hb
            rw [hu_v, hv_eq]
      right_inv := fun ⟨ψA, ψB⟩ => by
        apply Prod.ext
        · ext a
          dsimp only
          simp only [Equiv.ofBijective_apply, a.2, ↓reduceDIte]
        · ext b
          have hbA : b.1 ∉ A := Finset.disjoint_right.mp hAB b.2
          dsimp only
          simp only [Equiv.ofBijective_apply, hbA, b.2, ↓reduceDIte, Subtype.eta]
          omega }
  rw [← Fintype.card_subtype]
  change Fintype.card GoodSub = Nat.factorial A.card * Nat.factorial B.card
  rw [Fintype.card_congr hGoodEquiv, Fintype.card_prod,
      card_equiv_fin (Fintype.card_coe A), card_equiv_fin (Fintype.card_coe B)]

theorem card_perm_lt_and_gt {n : ℕ} (v : Fin n) (A B : Finset (Fin n))
    (hvA : v ∉ A) (hvB : v ∉ B) (hAB : Disjoint A B) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun L => (∀ a ∈ A, L a < L v) ∧ (∀ b ∈ B, L v < L b))).card *
      Nat.factorial (A.card + B.card + 1)
    = Nat.factorial n * Nat.factorial A.card * Nat.factorial B.card := by
  let U : Finset (Fin n) := insert v (A ∪ B)
  let k : ℕ := A.card + B.card + 1
  let P : Equiv.Perm (Fin n) → Prop :=
    fun L => (∀ a ∈ A, L a < L v) ∧ (∀ b ∈ B, L v < L b)
  have hvU : v ∉ A ∪ B := by simp [hvA, hvB]
  have hUcard : U.card = k := by
    dsimp [U, k]
    rw [Finset.card_insert_of_notMem hvU, Finset.card_union_of_disjoint hAB]
  have hcard_perm_U : Fintype.card (Equiv.Perm {x : Fin n // x ∈ U}) = Nat.factorial k := by
    rw [Fintype.card_perm, Fintype.card_coe, hUcard]
  have hLHS :
      (∑ L : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm {x : Fin n // x ∈ U},
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
      (Finset.univ.filter P).card * Nat.factorial k := by
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm {x : Fin n // x ∈ U},
        (∑ L : Equiv.Perm (Fin n),
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
        (Finset.univ.filter P).card := by
      intro σ
      have heq : (∑ L : Equiv.Perm (Fin n),
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
          (∑ L : Equiv.Perm (Fin n), if P L then (1 : ℕ) else 0) :=
        Fintype.sum_equiv (Equiv.mulRight (Equiv.Perm.ofSubtype σ)) _ _ (fun _ => rfl)
      rw [heq, ← Finset.card_filter]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcard_perm_U, mul_comm]
  have hRHS :
      (∑ L : Equiv.Perm (Fin n),
        ∑ σ : Equiv.Perm {x : Fin n // x ∈ U},
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
      Nat.factorial n * (Nat.factorial A.card * Nat.factorial B.card) := by
    have hinner : ∀ L : Equiv.Perm (Fin n),
        (∑ σ : Equiv.Perm {x : Fin n // x ∈ U},
          if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
        Nat.factorial A.card * Nat.factorial B.card := by
      intro L
      let S : Finset (Fin n) := U.image L
      have hScard : S.card = k := by
        dsimp [S]
        rw [Finset.card_image_of_injective U L.injective, hUcard]
      let eS : Fin k ≃o {y : Fin n // y ∈ S} := S.orderIsoOfFin hScard
      let fL : {x : Fin n // x ∈ U} → {y : Fin n // y ∈ S} :=
        fun u => ⟨L u.1, Finset.mem_image_of_mem L u.2⟩
      have hfL_bij : Function.Bijective fL :=
        (Fintype.bijective_iff_injective_and_card fL).2
          ⟨fun u₁ u₂ h => Subtype.ext (L.injective (congrArg Subtype.val h)),
           by rw [Fintype.card_coe, Fintype.card_coe, hUcard, hScard]⟩
      let g : {x : Fin n // x ∈ U} ≃ Fin k :=
        (Equiv.ofBijective fL hfL_bij).trans eS.symm.toEquiv
      have hg_lt : ∀ u₁ u₂ : {x : Fin n // x ∈ U}, L u₁.1 < L u₂.1 ↔ g u₁ < g u₂ := by
        intro u₁ u₂
        have h1 : g u₁ < g u₂ ↔ eS (g u₁) < eS (g u₂) := eS.lt_iff_lt.symm
        rw [h1]
        have h2 : eS (g u₁) = fL u₁ := eS.apply_symm_apply _
        have h3 : eS (g u₂) = fL u₂ := eS.apply_symm_apply _
        rw [h2, h3]
        rfl
      let Φ : Equiv.Perm {x : Fin n // x ∈ U} ≃ ({x : Fin n // x ∈ U} ≃ Fin k) :=
        { toFun := fun σ => σ.trans g
          invFun := fun ψ => ψ.trans g.symm
          left_inv := fun σ => by ext u; simp
          right_inv := fun ψ => by ext u; simp }
      have hP_iff : ∀ σ : Equiv.Perm {x : Fin n // x ∈ U},
          P (L * Equiv.Perm.ofSubtype σ) ↔
          ((∀ a : Fin n, (ha : a ∈ A) →
            Φ σ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
            Φ σ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) ∧
          (∀ b : Fin n, (hb : b ∈ B) →
            Φ σ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
            Φ σ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩)) := by
        intro σ
        dsimp [P, Φ]
        constructor
        · rintro ⟨hA, hB⟩
          refine ⟨fun a ha => ?_, fun b hb => ?_⟩
          · have := hA a ha
            rw [Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_of_mem (Finset.mem_union_left B ha)),
                Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_self v (A ∪ B))] at this
            exact (hg_lt _ _).mp this
          · have := hB b hb
            rw [Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_self v (A ∪ B)),
                Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_of_mem (Finset.mem_union_right A hb))] at this
            exact (hg_lt _ _).mp this
        · rintro ⟨hA, hB⟩
          refine ⟨fun a ha => ?_, fun b hb => ?_⟩
          · rw [Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_of_mem (Finset.mem_union_left B ha)),
                Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_self v (A ∪ B))]
            exact (hg_lt _ _).mpr (hA a ha)
          · rw [Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_self v (A ∪ B)),
                Equiv.Perm.ofSubtype_apply_of_mem σ (Finset.mem_insert_of_mem (Finset.mem_union_right A hb))]
            exact (hg_lt _ _).mpr (hB b hb)
      have hsum :
          (∑ σ : Equiv.Perm {x : Fin n // x ∈ U},
            if P (L * Equiv.Perm.ofSubtype σ) then (1 : ℕ) else 0) =
          (∑ ψ : {x : Fin n // x ∈ U} ≃ Fin k,
            if ((∀ a : Fin n, (ha : a ∈ A) →
                  ψ ⟨a, Finset.mem_insert_of_mem (Finset.mem_union_left B ha)⟩ <
                  ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩) ∧
                (∀ b : Fin n, (hb : b ∈ B) →
                  ψ ⟨v, Finset.mem_insert_self v (A ∪ B)⟩ <
                  ψ ⟨b, Finset.mem_insert_of_mem (Finset.mem_union_right A hb)⟩))
            then (1 : ℕ) else 0) :=
        Fintype.sum_equiv Φ _ _ (fun σ => by simp [hP_iff σ])
      rw [hsum, ← Finset.card_filter]
      exact card_equiv_split v A B hvA hvB hAB
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_perm, Fintype.card_fin]
  have hEq := hLHS.symm.trans hRHS
  simpa [P, k, mul_assoc] using hEq

theorem prob_perm_lt_and_gt {n : ℕ} (v : Fin n) (A B : Finset (Fin n))
    (hvA : v ∉ A) (hvB : v ∉ B) (hAB : Disjoint A B) :
    (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun L => (∀ a ∈ A, L a < L v) ∧ (∀ b ∈ B, L v < L b))).card : ℚ) /
      (Nat.factorial n : ℚ)
    = ((Nat.factorial A.card : ℚ) * (Nat.factorial B.card : ℚ)) /
      (Nat.factorial (A.card + B.card + 1) : ℚ) := by
  have hn : (Nat.factorial n : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : (Nat.factorial (A.card + B.card + 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (A.card + B.card + 1))
  rw [div_eq_div_iff hn hk]
  have hnat := card_perm_lt_and_gt v A B hvA hvB hAB
  have hq : (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun L => (∀ a ∈ A, L a < L v) ∧ (∀ b ∈ B, L v < L b))).card : ℚ) *
      (Nat.factorial (A.card + B.card + 1) : ℚ) =
      (Nat.factorial n : ℚ) * (Nat.factorial A.card : ℚ) * (Nat.factorial B.card : ℚ) := by
    exact_mod_cast hnat
  rw [hq]
  ring

end Bonsai69
