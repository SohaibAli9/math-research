module

public import Kourovka2051.Heis

@[expose] public section

/-!
# Block sums, diagonal pencils, and the class number of `ZMod s ⋊ PG E`
-/

set_option linter.unusedSectionVars false

namespace Kourovka2051

open Matrix Finset

variable {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- `3` if `v = 0`, else `1`: the number of `β` with `v * β = 0`. -/
def zf (v : ZMod 3) : ℕ := if v = 0 then 3 else 1

lemma card_mul_eq_zero (v : ZMod 3) : Nat.card {β : ZMod 3 // v * β = 0} = zf v := by
  unfold zf
  split_ifs with h
  · subst h; simp
  · have e : {β : ZMod 3 // v * β = 0} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨0, by simp⟩
        left_inv := by
          rintro ⟨β, hβ⟩
          apply Subtype.ext
          simp only
          rcases mul_eq_zero.mp hβ with h' | h'
          · exact absurd h' h
          · exact h'.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_unique]

namespace Pencil

section Neg

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma eval_neg (E : Pencil ι κ Γ) (ξ : Γ → ZMod 3) : E.eval (-ξ) = -E.eval ξ := by
  ext i j; simp [eval]

lemma W_neg (E : Pencil ι κ Γ) (ξ : Γ → ZMod 3) : E.W (-ξ) = E.W ξ := by
  unfold W
  rw [eval_neg]
  simp [Matrix.neg_mulVec, Matrix.vecMul_neg]

lemma eval_zero (E : Pencil ι κ Γ) : E.eval 0 = 0 := by
  ext i j; simp [eval]

lemma W_zero (E : Pencil ι κ Γ) : E.W 0 = 3 ^ Fintype.card ι * 3 ^ Fintype.card κ := by
  unfold W
  rw [eval_zero]
  simp only [Matrix.vecMul_zero, Matrix.zero_mulVec, Nat.card_eq_fintype_card,
    Fintype.card_subtype_true, Fintype.card_fun, ZMod.card]

lemma W_le (E : Pencil ι κ Γ) (ξ : Γ → ZMod 3) :
    E.W ξ ≤ 3 ^ Fintype.card ι * 3 ^ Fintype.card κ := by
  unfold W
  have h1 := Finite.card_subtype_le (fun a : ι → ZMod 3 => a ᵥ* E.eval ξ = 0)
  have h2 := Finite.card_subtype_le (fun b : κ → ZMod 3 => E.eval ξ *ᵥ b = 0)
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := ι)] at h1
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := κ)] at h2
  exact Nat.mul_le_mul h1 h2

/-- Kernel sizes are odd. -/
lemma W_odd (E : Pencil ι κ Γ) (ξ : Γ → ZMod 3) : Odd (E.W ξ) := by
  unfold W
  have hL : Nat.card {a : ι → ZMod 3 // a ᵥ* E.eval ξ = 0} ∣ 3 ^ Fintype.card ι := by
    let S : AddSubgroup (ι → ZMod 3) :=
      { carrier := {a | a ᵥ* E.eval ξ = 0}
        add_mem' := fun ha hb => by simp_all [Matrix.add_vecMul]
        zero_mem' := by simp
        neg_mem' := fun ha => by simp_all [Matrix.neg_vecMul] }
    have := AddSubgroup.card_addSubgroup_dvd_card S
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := ι)] at this
    exact this
  have hR : Nat.card {b : κ → ZMod 3 // E.eval ξ *ᵥ b = 0} ∣ 3 ^ Fintype.card κ := by
    let S : AddSubgroup (κ → ZMod 3) :=
      { carrier := {b | E.eval ξ *ᵥ b = 0}
        add_mem' := fun ha hb => by simp_all [Matrix.mulVec_add]
        zero_mem' := by simp
        neg_mem' := fun ha => by simp_all [Matrix.mulVec_neg] }
    have := AddSubgroup.card_addSubgroup_dvd_card S
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := κ)] at this
    exact this
  have odd_of_dvd : ∀ {d n : ℕ}, d ∣ 3 ^ n → Odd d := by
    intro d n h
    rcases (Nat.dvd_prime_pow (by norm_num : Nat.Prime 3)).1 h with ⟨k, -, rfl⟩
    exact Odd.pow (by decide)
  exact (odd_of_dvd hL).mul (odd_of_dvd hR)

end Neg

section BlockSum

variable {ι₁ ι₂ κ₁ κ₂ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq κ₁] [DecidableEq κ₂]

/-- Block diagonal sum of two pencils. -/
def blockSum (E₁ : Pencil ι₁ κ₁ Γ) (E₂ : Pencil ι₂ κ₂ Γ) : Pencil (ι₁ ⊕ ι₂) (κ₁ ⊕ κ₂) Γ
  | Sum.inl i, Sum.inl j => E₁ i j
  | Sum.inr i, Sum.inr j => E₂ i j
  | _, _ => 0

variable (E₁ : Pencil ι₁ κ₁ Γ) (E₂ : Pencil ι₂ κ₂ Γ) (ξ : Γ → ZMod 3)

lemma mulVec_blockSum (b : κ₁ ⊕ κ₂ → ZMod 3) :
    (blockSum E₁ E₂).eval ξ *ᵥ b =
      Sum.elim (E₁.eval ξ *ᵥ (b ∘ Sum.inl)) (E₂.eval ξ *ᵥ (b ∘ Sum.inr)) := by
  funext i
  rcases i with i | i <;>
    simp [mulVec, dotProduct, eval, blockSum, Fintype.sum_sum_type]

lemma vecMul_blockSum (a : ι₁ ⊕ ι₂ → ZMod 3) :
    a ᵥ* (blockSum E₁ E₂).eval ξ =
      Sum.elim ((a ∘ Sum.inl) ᵥ* E₁.eval ξ) ((a ∘ Sum.inr) ᵥ* E₂.eval ξ) := by
  funext j
  rcases j with j | j <;>
    simp [vecMul, dotProduct, eval, blockSum, Fintype.sum_sum_type]

lemma sum_elim_eq_zero {α β : Type} (f : α → ZMod 3) (g : β → ZMod 3) :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h (Sum.inl i), funext fun i => congrFun h (Sum.inr i)⟩
  · rintro ⟨rfl, rfl⟩; funext i; rcases i <;> rfl

lemma W_blockSum : (blockSum E₁ E₂).W ξ = E₁.W ξ * E₂.W ξ := by
  unfold W
  have eR : {b : κ₁ ⊕ κ₂ → ZMod 3 // (blockSum E₁ E₂).eval ξ *ᵥ b = 0} ≃
      {b : κ₁ → ZMod 3 // E₁.eval ξ *ᵥ b = 0} × {b : κ₂ → ZMod 3 // E₂.eval ξ *ᵥ b = 0} :=
    { toFun := fun b => (⟨b.1 ∘ Sum.inl, ((sum_elim_eq_zero _ _).1
          ((mulVec_blockSum E₁ E₂ ξ b.1).symm.trans b.2)).1⟩,
        ⟨b.1 ∘ Sum.inr, ((sum_elim_eq_zero _ _).1
          ((mulVec_blockSum E₁ E₂ ξ b.1).symm.trans b.2)).2⟩)
      invFun := fun p => ⟨Sum.elim p.1.1 p.2.1, by
        rw [mulVec_blockSum]
        exact (sum_elim_eq_zero _ _).2 ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun b => by
        apply Subtype.ext; funext i; rcases i <;> rfl
      right_inv := fun p => rfl }
  have eL : {a : ι₁ ⊕ ι₂ → ZMod 3 // a ᵥ* (blockSum E₁ E₂).eval ξ = 0} ≃
      {a : ι₁ → ZMod 3 // a ᵥ* E₁.eval ξ = 0} × {a : ι₂ → ZMod 3 // a ᵥ* E₂.eval ξ = 0} :=
    { toFun := fun a => (⟨a.1 ∘ Sum.inl, ((sum_elim_eq_zero _ _).1
          ((vecMul_blockSum E₁ E₂ ξ a.1).symm.trans a.2)).1⟩,
        ⟨a.1 ∘ Sum.inr, ((sum_elim_eq_zero _ _).1
          ((vecMul_blockSum E₁ E₂ ξ a.1).symm.trans a.2)).2⟩)
      invFun := fun p => ⟨Sum.elim p.1.1 p.2.1, by
        rw [vecMul_blockSum]
        exact (sum_elim_eq_zero _ _).2 ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun a => by
        apply Subtype.ext; funext i; rcases i <;> rfl
      right_inv := fun p => rfl }
  rw [Nat.card_congr eR, Nat.card_congr eL, Nat.card_prod, Nat.card_prod]
  ring

/-- Restriction of a pencil to the rows `Sum.inl`. -/
def rowsInl (E : Pencil (ι₁ ⊕ ι₂) κ₁ Γ) : Pencil ι₁ κ₁ Γ := fun i j => E (Sum.inl i) j

lemma W_rowsInl_blockSum :
    (rowsInl (blockSum E₁ E₂)).W ξ = E₁.W ξ * 3 ^ Fintype.card κ₂ := by
  unfold W
  have hR : ∀ b : κ₁ ⊕ κ₂ → ZMod 3,
      (rowsInl (blockSum E₁ E₂)).eval ξ *ᵥ b = E₁.eval ξ *ᵥ (b ∘ Sum.inl) := by
    intro b; funext i
    simp [mulVec, dotProduct, eval, blockSum, rowsInl, Fintype.sum_sum_type]
  have hL : ∀ a : ι₁ → ZMod 3,
      a ᵥ* (rowsInl (blockSum E₁ E₂)).eval ξ = Sum.elim (a ᵥ* E₁.eval ξ) 0 := by
    intro a; funext j
    rcases j with j | j <;> simp [vecMul, dotProduct, eval, blockSum, rowsInl]
  have eR : {b : κ₁ ⊕ κ₂ → ZMod 3 // (rowsInl (blockSum E₁ E₂)).eval ξ *ᵥ b = 0} ≃
      {b : κ₁ → ZMod 3 // E₁.eval ξ *ᵥ b = 0} × (κ₂ → ZMod 3) :=
    { toFun := fun b => (⟨b.1 ∘ Sum.inl, (hR b.1).symm.trans b.2⟩, b.1 ∘ Sum.inr)
      invFun := fun p => ⟨Sum.elim p.1.1 p.2, by rw [hR]; exact p.1.2⟩
      left_inv := fun b => by
        apply Subtype.ext; funext i; rcases i <;> rfl
      right_inv := fun p => rfl }
  have eL : {a : ι₁ → ZMod 3 // a ᵥ* (rowsInl (blockSum E₁ E₂)).eval ξ = 0} ≃
      {a : ι₁ → ZMod 3 // a ᵥ* E₁.eval ξ = 0} :=
    Equiv.subtypeEquivRight (fun a => by
      rw [hL, sum_elim_eq_zero]; simp)
  rw [Nat.card_congr eR, Nat.card_congr eL, Nat.card_prod, Nat.card_fun, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := κ₂)]
  ring

end BlockSum

section Diag

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A diagonal pencil with the linear form `d i` in position `(i, i)`. -/
def diag (d : ι → Γ → ZMod 3) : Pencil ι ι Γ := fun i j => if i = j then d i else 0

lemma eval_diag (d : ι → Γ → ZMod 3) (ξ : Γ → ZMod 3) :
    (diag d).eval ξ = Matrix.diagonal (fun i => d i ⬝ᵥ ξ) := by
  ext i j
  by_cases h : i = j
  · subst h; simp [eval, diag]
  · simp [eval, diag, h]

lemma card_ker_diagonal (v : ι → ZMod 3) :
    Nat.card {b : ι → ZMod 3 // Matrix.diagonal v *ᵥ b = 0} = ∏ i, zf (v i) := by
  have e : {b : ι → ZMod 3 // Matrix.diagonal v *ᵥ b = 0} ≃
      ∀ i, {β : ZMod 3 // v i * β = 0} :=
    { toFun := fun b i => ⟨b.1 i, by
        have := congrFun b.2 i
        simpa [Matrix.mulVec_diagonal] using this⟩
      invFun := fun f => ⟨fun i => (f i).1, by
        funext i; simp [Matrix.mulVec_diagonal, (f i).2]⟩
      left_inv := fun b => rfl
      right_inv := fun f => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  exact Finset.prod_congr rfl (fun i _ => card_mul_eq_zero (v i))

lemma card_kerL_diagonal (v : ι → ZMod 3) :
    Nat.card {a : ι → ZMod 3 // a ᵥ* Matrix.diagonal v = 0} = ∏ i, zf (v i) := by
  have e : {a : ι → ZMod 3 // a ᵥ* Matrix.diagonal v = 0} ≃
      {b : ι → ZMod 3 // Matrix.diagonal v *ᵥ b = 0} :=
    Equiv.subtypeEquivRight (fun a => by
      constructor <;> intro h <;> funext i <;> have := congrFun h i <;>
        simp_all [Matrix.vecMul_diagonal, Matrix.mulVec_diagonal, mul_comm])
  rw [Nat.card_congr e, card_ker_diagonal]

lemma W_diag (d : ι → Γ → ZMod 3) (ξ : Γ → ZMod 3) :
    (diag d).W ξ = (∏ i, zf (d i ⬝ᵥ ξ)) ^ 2 := by
  unfold W
  rw [eval_diag, card_ker_diagonal, card_kerL_diagonal, sq]

end Diag

end Pencil

/-! ### The character on `PG E` and the class number -/

section ClassNum

variable {ι₀ κ : Type} [Fintype ι₀] [Fintype κ] [DecidableEq ι₀] [DecidableEq κ]

lemma zmod3_cases (v : ZMod 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  revert v; decide

/-- The cube-root character `ZMod 3 → (ZMod s)ˣ`, `x ↦ u ^ x.val`. -/
def cubeChar {s : ℕ} (u : (ZMod s)ˣ) (hu : u ^ 3 = 1) : Multiplicative (ZMod 3) →* (ZMod s)ˣ where
  toFun x := u ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul]
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hu).symm

/-- The homomorphism `PG E → ZMod 3` reading the coordinate `Sum.inr ()`. -/
def coordHom (E : Pencil (ι₀ ⊕ Unit) κ Γ) : PG E →* Multiplicative (ZMod 3) where
  toFun q := Multiplicative.ofAdd (q.a (Sum.inr ()))
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The character of `PG E` used for the semidirect product. -/
def chiE {s : ℕ} (E : Pencil (ι₀ ⊕ Unit) κ Γ) (u : (ZMod s)ˣ) (hu : u ^ 3 = 1) :
    PG E →* (ZMod s)ˣ :=
  (cubeChar u hu).comp (coordHom E)

lemma chiE_apply {s : ℕ} (E : Pencil (ι₀ ⊕ Unit) κ Γ) (u : (ZMod s)ˣ) (hu : u ^ 3 = 1)
    (q : PG E) : chiE E u hu q = u ^ (q.a (Sum.inr ())).val := rfl

lemma chiE_eq_one_iff {s : ℕ} (E : Pencil (ι₀ ⊕ Unit) κ Γ) (u : (ZMod s)ˣ) (hu : u ^ 3 = 1)
    (hu1 : u ≠ 1) (hu2 : u ^ 2 ≠ 1) (q : PG E) :
    chiE E u hu q = 1 ↔ q.a (Sum.inr ()) = 0 := by
  rw [chiE_apply]
  rcases zmod3_cases (q.a (Sum.inr ())) with h | h | h <;> rw [h]
  · simp
  · rw [show ZMod.val (1 : ZMod 3) = 1 from rfl, pow_one]
    simp only [hu1, false_iff]; decide
  · rw [show ZMod.val (2 : ZMod 3) = 2 from rfl]
    simp only [hu2, false_iff]; decide

/-- The full commuting count of `PG E`. -/
lemma card_commute_PG {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (E : Pencil ι κ Γ) :
    Nat.card {p : PG E × PG E // Commute p.1 p.2} =
      3 ^ Fintype.card Γ * 3 ^ Fintype.card Γ * Nat.card {q : (ι → ZMod 3) × (κ → ZMod 3) × (ι → ZMod 3) × (κ → ZMod 3) //
        E.bil q.1 q.2.2.2 = E.bil q.2.2.1 q.2.1} := by
  have e : {p : PG E × PG E // Commute p.1 p.2} ≃
      ((Γ → ZMod 3) × (Γ → ZMod 3)) ×
        {q : (ι → ZMod 3) × (κ → ZMod 3) × (ι → ZMod 3) × (κ → ZMod 3) //
          E.bil q.1 q.2.2.2 = E.bil q.2.2.1 q.2.1} :=
    { toFun := fun p => ((p.1.1.c, p.1.2.c),
        ⟨(p.1.1.a, p.1.1.b, p.1.2.a, p.1.2.b), (PG.commute_iff _ _).1 p.2⟩)
      invFun := fun r => ⟨(⟨r.2.1.1, r.2.1.2.1, r.1.1⟩, ⟨r.2.1.2.2.1, r.2.1.2.2.2, r.1.2⟩),
        (PG.commute_iff _ _).2 r.2.2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Γ)]

/-- The commuting count of `PG E` restricted to the kernel of the coordinate `Sum.inr ()`. -/
lemma card_commute_PG_ker (E : Pencil (ι₀ ⊕ Unit) κ Γ) :
    Nat.card {p : PG E × PG E // Commute p.1 p.2 ∧ p.1.a (Sum.inr ()) = 0 ∧
        p.2.a (Sum.inr ()) = 0} =
      3 ^ Fintype.card Γ * 3 ^ Fintype.card Γ * Nat.card {q : (ι₀ → ZMod 3) × (κ → ZMod 3) × (ι₀ → ZMod 3) × (κ → ZMod 3) //
        (Pencil.rowsInl E).bil q.1 q.2.2.2 = (Pencil.rowsInl E).bil q.2.2.1 q.2.1} := by
  have hb : ∀ (a : ι₀ ⊕ Unit → ZMod 3) (b : κ → ZMod 3), a (Sum.inr ()) = 0 →
      E.bil a b = (Pencil.rowsInl E).bil (a ∘ Sum.inl) b := by
    intro a b ha
    funext k
    simp [Pencil.bil, Pencil.rowsInl, Fintype.sum_sum_type, ha]
  have hext : ∀ a₀ : ι₀ → ZMod 3,
      E.bil (Sum.elim a₀ 0) = (Pencil.rowsInl E).bil a₀ := by
    intro a₀; funext b
    rw [hb _ _ rfl]; rfl
  have e : {p : PG E × PG E // Commute p.1 p.2 ∧ p.1.a (Sum.inr ()) = 0 ∧
        p.2.a (Sum.inr ()) = 0} ≃
      ((Γ → ZMod 3) × (Γ → ZMod 3)) ×
        {q : (ι₀ → ZMod 3) × (κ → ZMod 3) × (ι₀ → ZMod 3) × (κ → ZMod 3) //
          (Pencil.rowsInl E).bil q.1 q.2.2.2 = (Pencil.rowsInl E).bil q.2.2.1 q.2.1} :=
    { toFun := fun p => ((p.1.1.c, p.1.2.c),
        ⟨(p.1.1.a ∘ Sum.inl, p.1.1.b, p.1.2.a ∘ Sum.inl, p.1.2.b), by
          rw [← hb _ _ p.2.2.1, ← hb _ _ p.2.2.2]
          exact (PG.commute_iff _ _).1 p.2.1⟩)
      invFun := fun r => ⟨(⟨Sum.elim r.2.1.1 0, r.2.1.2.1, r.1.1⟩,
          ⟨Sum.elim r.2.1.2.2.1 0, r.2.1.2.2.2, r.1.2⟩),
        ⟨(PG.commute_iff _ _).2 (by simp only [hext]; exact r.2.2), by simp, by simp⟩⟩
      left_inv := fun p => by
        obtain ⟨⟨⟨a, b, c⟩, ⟨a', b', c'⟩⟩, h, ha, ha'⟩ := p
        simp only at ha ha'
        apply Subtype.ext
        refine Prod.ext (PG.ext ?_ rfl rfl) (PG.ext ?_ rfl rfl) <;> funext i <;>
          rcases i with i | ⟨⟩ <;> simp [ha, ha']
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Γ)]

/-- **Class number of `ZMod s ⋊ PG E`.** -/
theorem classNum_SD_PG {s : ℕ} [NeZero s] (hs1 : 1 < s) (E : Pencil (ι₀ ⊕ Unit) κ Γ)
    (u : (ZMod s)ˣ) (hu : u ^ 3 = 1) (hu1 : IsUnit ((u : ZMod s) - 1)) (hu2 : IsUnit ((u : ZMod s) ^ 2 - 1)) :
    3 * Nat.card (ConjClasses (SD s (chiE E u hu))) =
      3 * ∑ ξ : Γ → ZMod 3, E.W ξ + (s - 1) * ∑ ξ : Γ → ZMod 3, (Pencil.rowsInl E).W ξ := by
  classical
  have : Fact (1 < s) := ⟨hs1⟩
  have hu1' : u ≠ 1 := by
    rintro rfl; simp at hu1
  have hu2' : u ^ 2 ≠ 1 := by
    intro h; rw [← Units.val_pow_eq_pow_val, h] at hu2; simp at hu2
  have hχ : ∀ q, chiE E u hu q = 1 ∨ IsUnit ((chiE E u hu q : ZMod s) - 1) := by
    intro q
    rw [chiE_apply]
    rcases zmod3_cases (q.a (Sum.inr ())) with h | h | h <;> rw [h]
    · left; simp
    · right; rw [show ZMod.val (1 : ZMod 3) = 1 from rfl, pow_one]; exact hu1
    · right; rw [show ZMod.val (2 : ZMod 3) = 2 from rfl, Units.val_pow_eq_pow_val]; exact hu2
  have h := classNum_sd_mul (chiE E u hu) hχ
  have hker : Nat.card {p : PG E × PG E // Commute p.1 p.2 ∧ chiE E u hu p.1 = 1 ∧
      chiE E u hu p.2 = 1} = Nat.card {p : PG E × PG E // Commute p.1 p.2 ∧
        p.1.a (Sum.inr ()) = 0 ∧ p.2.a (Sum.inr ()) = 0} := by
    simp only [chiE_eq_one_iff E u hu hu1' hu2']
  rw [hker, card_commute_PG_ker, card_commute_PG, PG.card_eq] at h
  have c1 := Pencil.pencil_count E
  have c2 := Pencil.pencil_count (Pencil.rowsInl E)
  simp only [Fintype.card_sum, Fintype.card_unit] at c1 h
  set k := Nat.card (ConjClasses (SD s (chiE E u hu)))
  set n1 := Nat.card {q : ((ι₀ ⊕ Unit) → ZMod 3) × (κ → ZMod 3) × ((ι₀ ⊕ Unit) → ZMod 3) ×
    (κ → ZMod 3) // E.bil q.1 q.2.2.2 = E.bil q.2.2.1 q.2.1}
  set n2 := Nat.card {q : (ι₀ → ZMod 3) × (κ → ZMod 3) × (ι₀ → ZMod 3) × (κ → ZMod 3) //
        (Pencil.rowsInl E).bil q.1 q.2.2.2 = (Pencil.rowsInl E).bil q.2.2.1 q.2.1}
  set S1 := ∑ ξ : Γ → ZMod 3, E.W ξ
  set S2 := ∑ ξ : Γ → ZMod 3, (Pencil.rowsInl E).W ξ
  set a := 3 ^ Fintype.card ι₀
  set b := 3 ^ Fintype.card κ
  set z := 3 ^ Fintype.card Γ
  have hs0 : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hpos : 0 < s * z * z * a * b := by positivity
  have hss : s ^ 2 - s = s * (s - 1) := by
    rw [sq, Nat.mul_sub_one]
  rw [hss] at h
  apply Nat.eq_of_mul_eq_mul_left hpos
  have e1 : k * (s * (3 ^ (Fintype.card ι₀ + 1) * b * z)) * z =
      (s * (z * z * n1) + s * (s - 1) * (z * z * n2)) * z := by rw [h]
  have hc1 : n1 * z = 3 * a * b * S1 := by
    rw [c1, pow_succ]; ring
  have hc2 : n2 * z = a * b * S2 := c2
  calc s * z * z * a * b * (3 * k)
      = k * (s * (3 ^ (Fintype.card ι₀ + 1) * b * z)) * z := by rw [pow_succ]; ring
    _ = (s * (z * z * n1) + s * (s - 1) * (z * z * n2)) * z := e1
    _ = s * z * z * (n1 * z) + s * (s - 1) * z * z * (n2 * z) := by ring
    _ = s * z * z * (3 * a * b * S1) + s * (s - 1) * z * z * (a * b * S2) := by rw [hc1, hc2]
    _ = s * z * z * a * b * (3 * S1 + (s - 1) * S2) := by ring

end ClassNum

end Kourovka2051
