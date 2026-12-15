module

public import Kourovka2051.Chain

@[expose] public section

/-!
# The programmable pencil

Coordinates are `Crd n₁ n₂ = Option (C₁ ⊕ C₂)` with `none` the homogenising coordinate `y`,
left inputs `C₁ = Fin 4 ⊕ Fin n₁` (the sector bit `u`, three label bits and `n₁` level bits) and
right inputs `C₂ = Fin n₂` (level bits). A grid point is a pair of bit vectors.

* `indF` lists the `2 |C|` linear factors whose product is the indicator of one grid point.
* `RP c` is the chain pencil whose cross weights are `c a b • y`.
* `JP P` is a diagonal pencil: the level bits with binary weights, then `P` copies of `y`.
* `MP P c = JP P ⊕ RP c`.

The main result `W_MP_zero` says that `MP P 0` exceeds `MP P c` exactly on the points `±(1, a, b)`
with `c a b ≠ 0`, by `8 * 9 ^ lev a b`.
-/

set_option linter.unusedSectionVars false

attribute [-instance] FinEnum.decEq

namespace Kourovka2051

open Finset Matrix

/-! ### Products of indicator factors -/

lemma prod_range_two_mul {M : Type} [CommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∏ i ∈ range (2 * n), g i = ∏ k ∈ range n, (g (2 * k) * g (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, mul_assoc]

lemma zmod3_ind (x a : ZMod 3) : (1 + a - x) * (1 - a + x) = if x = a then 1 else 0 := by
  revert x a; decide

section Ind

variable {C Γ : Type} [Fintype C] [DecidableEq C] [Fintype Γ] [DecidableEq Γ]

/-- The value of a bit as an element of `ZMod 3`. -/
def bv (u : Fin 2) : ZMod 3 := ((u : ℕ) : ZMod 3)

lemma bv_injective : Function.Injective bv := by
  intro u v h; revert u v; decide

/-- The factors of the indicator of the grid point `a`: the `i`-th factor belongs to the
coordinate number `i / 2`. -/
noncomputable def indF (x : C → Γ → ZMod 3) (ey : Γ → ZMod 3) (a : C → Fin 2) (i : ℕ) : Γ → ZMod 3 :=
  if h : i / 2 < Fintype.card C then
    if i % 2 = 0 then (1 + bv (a ((Fintype.equivFin C).symm ⟨i / 2, h⟩))) • ey -
        x ((Fintype.equivFin C).symm ⟨i / 2, h⟩)
      else (1 - bv (a ((Fintype.equivFin C).symm ⟨i / 2, h⟩))) • ey +
        x ((Fintype.equivFin C).symm ⟨i / 2, h⟩)
  else ey

lemma prod_indF (x : C → Γ → ZMod 3) (ey : Γ → ZMod 3) (a : C → Fin 2) (ξ : Γ → ZMod 3)
    (hy : ey ⬝ᵥ ξ = 1) :
    ∏ i ∈ range (2 * Fintype.card C), indF x ey a i ⬝ᵥ ξ =
      if (fun c => x c ⬝ᵥ ξ) = (fun c => bv (a c)) then 1 else 0 := by
  rw [prod_range_two_mul, ← Fin.prod_univ_eq_prod_range
    (fun k => indF x ey a (2 * k) ⬝ᵥ ξ * indF x ey a (2 * k + 1) ⬝ᵥ ξ)]
  have hk : ∀ k : Fin (Fintype.card C),
      indF x ey a (2 * k) ⬝ᵥ ξ * indF x ey a (2 * k + 1) ⬝ᵥ ξ =
        if x ((Fintype.equivFin C).symm k) ⬝ᵥ ξ = bv (a ((Fintype.equivFin C).symm k))
          then 1 else 0 := by
    intro k
    have h1 : 2 * k.val / 2 = k.val := by omega
    have h2 : (2 * k.val + 1) / 2 = k.val := by omega
    have e1 : indF x ey a (2 * k) = (1 + bv (a ((Fintype.equivFin C).symm k))) • ey -
        x ((Fintype.equivFin C).symm k) := by
      unfold indF
      rw [dif_pos (by omega)]
      simp only [h1, show 2 * k.val % 2 = 0 by omega, if_true, Fin.eta]
    have e2 : indF x ey a (2 * k + 1) = (1 - bv (a ((Fintype.equivFin C).symm k))) • ey +
        x ((Fintype.equivFin C).symm k) := by
      unfold indF
      rw [dif_pos (by omega)]
      simp only [h2, show (2 * k.val + 1) % 2 = 1 by omega, one_ne_zero, if_false, Fin.eta]
    rw [e1, e2, sub_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hy,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← zmod3_ind]
  rw [Finset.prod_congr rfl (fun k _ => hk k), Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro h
    funext c
    have := h ((Fintype.equivFin C) c) (Finset.mem_univ _)
    simpa using this
  · intro h k _
    exact congrFun h _

end Ind

/-! ### Coordinates -/

/-- Left inputs: `inl 0` is the sector bit, `inl 1, inl 2, inl 3` are labels, `inr i` are
level bits. -/
abbrev C₁ (n₁ : ℕ) := Fin 4 ⊕ Fin n₁

/-- Right inputs: level bits. -/
abbrev C₂ (n₂ : ℕ) := Fin n₂

/-- All coordinates; `none` is `y`. -/
abbrev Crd (n₁ n₂ : ℕ) := Option (C₁ n₁ ⊕ C₂ n₂)

variable {n₁ n₂ : ℕ}

/-- The form `y`. -/
def ey : Crd n₁ n₂ → ZMod 3 := Pi.single none 1

/-- The coordinate form of an input. -/
def xf (c : C₁ n₁ ⊕ C₂ n₂) : Crd n₁ n₂ → ZMod 3 := Pi.single (some c) 1

@[simp] lemma ey_dot (ξ : Crd n₁ n₂ → ZMod 3) : ey ⬝ᵥ ξ = ξ none := by
  simp [ey, single_dotProduct]

@[simp] lemma xf_dot (c : C₁ n₁ ⊕ C₂ n₂) (ξ : Crd n₁ n₂ → ZMod 3) : xf c ⬝ᵥ ξ = ξ (some c) := by
  simp [xf, single_dotProduct]

/-- Grid points: a bit vector on each side. -/
abbrev Gp (n₁ n₂ : ℕ) := (C₁ n₁ → Fin 2) × (C₂ n₂ → Fin 2)

/-- The point with `y = 1` and inputs `X₁`, `X₂`. -/
def mk (y : ZMod 3) (X₁ : C₁ n₁ → ZMod 3) (X₂ : C₂ n₂ → ZMod 3) : Crd n₁ n₂ → ZMod 3
  | none => y
  | some (Sum.inl c) => X₁ c
  | some (Sum.inr c) => X₂ c

/-- The decomposition of a point into `y` and the two input vectors. -/
def crdEquiv : (ZMod 3 × (C₁ n₁ → ZMod 3) × (C₂ n₂ → ZMod 3)) ≃ (Crd n₁ n₂ → ZMod 3) where
  toFun p := mk p.1 p.2.1 p.2.2
  invFun ξ := (ξ none, fun c => ξ (some (Sum.inl c)), fun c => ξ (some (Sum.inr c)))
  left_inv _ := rfl
  right_inv ξ := by
    funext o
    rcases o with _ | c | c <;> rfl

lemma sum_crd {M : Type} [AddCommMonoid M] (f : (Crd n₁ n₂ → ZMod 3) → M) :
    ∑ ξ, f ξ = ∑ y, ∑ X₁, ∑ X₂, f (mk y X₁ X₂) := by
  rw [← Equiv.sum_comp crdEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Fintype.sum_prod_type]
  rfl

lemma neg_mk (y : ZMod 3) (X₁ : C₁ n₁ → ZMod 3) (X₂ : C₂ n₂ → ZMod 3) :
    -mk y X₁ X₂ = mk (-y) (-X₁) (-X₂) := by
  funext o
  rcases o with _ | c | c <;> rfl

/-- Bit vectors have decidable equality (named, to keep instance paths uniform). -/
instance (priority := high) instDecidableEqBits {C : Type} [Fintype C] [DecidableEq C] :
    DecidableEq (C → Fin 2) := Fintype.decidablePiFintype

/-! ### The chain pencil on the grid -/

/-- Chain length on the left. -/
abbrev Ln₁ (n₁ : ℕ) := 2 * Fintype.card (C₁ n₁)

/-- Chain length on the right. -/
abbrev Ln₂ (n₂ : ℕ) := 2 * Fintype.card (C₂ n₂)

/-- The programmable block with cross weights `c a b • y`. -/
noncomputable def RP (n₁ n₂ : ℕ) (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) :=
  chainPencil (Ln₁ n₁) (Ln₂ n₂) (ey (n₁ := n₁) (n₂ := n₂))
    (fun a i => indF (fun c => xf (Sum.inl c)) ey a i)
    (fun b i => indF (fun c => xf (Sum.inr c)) ey b i) (fun a b => c a b • ey)

/-- The path sum of `RP c` on the slice `y = 1`. -/
def Fv (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) (X₁ : C₁ n₁ → ZMod 3)
    (X₂ : C₂ n₂ → ZMod 3) : ZMod 3 :=
  ∑ a, (if X₁ = (fun i => bv (a i)) then 1 else 0) *
    ∑ b, c a b * (if X₂ = (fun j => bv (b j)) then 1 else 0)

lemma W_RP_one (hn₂ : 0 < n₂) (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3)
    (X₁ : C₁ n₁ → ZMod 3) (X₂ : C₂ n₂ → ZMod 3) :
    (RP n₁ n₂ c).W (mk 1 X₁ X₂) = zf (Fv c X₁ X₂) ^ 2 := by
  have hy : (ey (n₁ := n₁) (n₂ := n₂)) ⬝ᵥ mk 1 X₁ X₂ = 1 := by simp [mk]
  have h := W_chainPencil (A₁ := C₁ n₁ → Fin 2) (A₂ := C₂ n₂ → Fin 2) (L₁ := Ln₁ n₁)
    (L₂ := Ln₂ n₂) (by simp) (by simp; omega) ey
    (fun a i => indF (fun c => xf (Sum.inl c)) ey a i)
    (fun b i => indF (fun c => xf (Sum.inr c)) ey b i) (fun a b => c a b • ey) _ hy
  have hX₁ : (fun c => xf (n₁ := n₁) (n₂ := n₂) (Sum.inl c) ⬝ᵥ mk 1 X₁ X₂) = X₁ := by
    funext c; simp [mk]
  have hX₂ : (fun c => xf (n₁ := n₁) (n₂ := n₂) (Sum.inr c) ⬝ᵥ mk 1 X₁ X₂) = X₂ := by
    funext c; simp [mk]
  have hin : ∀ a b, (c a b • ey) ⬝ᵥ mk 1 X₁ X₂ * ∏ i ∈ range (Ln₂ n₂),
      indF (fun c => xf (Sum.inr c)) ey b i ⬝ᵥ mk 1 X₁ X₂ =
        c a b * (if X₂ = fun j => bv (b j) then 1 else 0) := by
    intro a b
    rw [prod_indF _ _ _ _ hy, hX₂, smul_dotProduct, hy, smul_eq_mul, mul_one]
  have hout : ∀ a, ∏ i ∈ range (Ln₁ n₁), indF (fun c => xf (Sum.inl c)) ey a i ⬝ᵥ mk 1 X₁ X₂ =
      if X₁ = fun i => bv (a i) then 1 else 0 := by
    intro a
    rw [prod_indF _ _ _ _ hy, hX₁]
  refine h.trans ?_
  simp only [hin, hout]
  rfl

lemma RP_eval_zero (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3)
    (X₁ : C₁ n₁ → ZMod 3) (X₂ : C₂ n₂ → ZMod 3) :
    (RP n₁ n₂ c).eval (mk 0 X₁ X₂) = (RP n₁ n₂ (fun _ _ => 0)).eval (mk 0 X₁ X₂) := by
  have hy : (ey (n₁ := n₁) (n₂ := n₂)) ⬝ᵥ mk 0 X₁ X₂ = 0 := by simp [mk]
  unfold RP
  rw [chainPencil_eval_y0 _ _ _ _ _ hy, chainPencil_eval_y0 _ _ _ (fun _ _ => 0) _ hy]

lemma Fv_zero (X₁ : C₁ n₁ → ZMod 3) (X₂ : C₂ n₂ → ZMod 3) :
    Fv (fun _ _ => 0) X₁ X₂ = 0 := by
  simp [Fv]

lemma zf_sq_add (F : ZMod 3) : 9 = zf F ^ 2 + 8 * (if F = 0 then 0 else 1) := by
  revert F; decide

/-- The programmed points: `±(1, a, b)` with `c a b ≠ 0`. -/
def prog (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) (y : ZMod 3) (X₁ : C₁ n₁ → ZMod 3)
    (X₂ : C₂ n₂ → ZMod 3) : ℕ :=
  if y = 1 then (if Fv c X₁ X₂ = 0 then 0 else 1)
  else if y = 2 then (if Fv c (-X₁) (-X₂) = 0 then 0 else 1) else 0

lemma W_RP_prog (hn₂ : 0 < n₂) (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) (y : ZMod 3)
    (X₁ : C₁ n₁ → ZMod 3) (X₂ : C₂ n₂ → ZMod 3) :
    (RP n₁ n₂ (fun _ _ => 0)).W (mk y X₁ X₂) =
      (RP n₁ n₂ c).W (mk y X₁ X₂) + 8 * prog c y X₁ X₂ := by
  rcases zmod3_cases y with rfl | rfl | rfl
  · simp only [prog, zero_ne_one, if_false, show (0 : ZMod 3) ≠ 2 by decide, mul_zero, add_zero]
    unfold Pencil.W
    rw [RP_eval_zero c]
  · simp only [prog, if_true]
    rw [W_RP_one hn₂, W_RP_one hn₂, Fv_zero, ← zf_sq_add]
    decide
  · simp only [prog, show (2 : ZMod 3) ≠ 1 by decide, if_false, if_true]
    rw [← Pencil.W_neg (RP n₁ n₂ c), ← Pencil.W_neg (RP n₁ n₂ _), neg_mk,
      show -(2 : ZMod 3) = 1 by decide, W_RP_one hn₂, W_RP_one hn₂, Fv_zero, ← zf_sq_add]
    decide

/-! ### The diagonal block -/

/-- Weights of the inputs in the diagonal block: zero for the special inputs, binary for the
level bits. -/
def wt : C₁ n₁ ⊕ C₂ n₂ → ℕ
  | Sum.inl (Sum.inl _) => 0
  | Sum.inl (Sum.inr i) => 2 ^ (i : ℕ)
  | Sum.inr j => 2 ^ (n₁ + (j : ℕ))

/-- Index set of the diagonal block. -/
abbrev ιJ (n₁ n₂ P : ℕ) := (Σ c : C₁ n₁ ⊕ C₂ n₂, Fin (wt c)) ⊕ Fin P

/-- Diagonal entries: `x_c - y` with multiplicity `wt c`, then `P` copies of `y`. -/
def dJ (P : ℕ) : ιJ n₁ n₂ P → Crd n₁ n₂ → ZMod 3
  | Sum.inl ⟨c, _⟩ => xf c - ey
  | Sum.inr _ => ey

/-- The diagonal block. -/
def JP (n₁ n₂ P : ℕ) : Pencil (ιJ n₁ n₂ P) (ιJ n₁ n₂ P) (Crd n₁ n₂) := Pencil.diag (dJ P)

/-- The bit of a grid point at an input. -/
def gbit (a : C₁ n₁ → Fin 2) (b : C₂ n₂ → Fin 2) : C₁ n₁ ⊕ C₂ n₂ → Fin 2
  | Sum.inl c => a c
  | Sum.inr c => b c

/-- The level of a grid point. -/
def lev (a : C₁ n₁ → Fin 2) (b : C₂ n₂ → Fin 2) : ℕ := ∑ c, wt c * (gbit a b c : ℕ)

lemma zf_bv_sub_one (u : Fin 2) : zf (bv u - 1) = 3 ^ (u : ℕ) := by
  revert u; decide

lemma W_JP_grid (P : ℕ) (a : C₁ n₁ → Fin 2) (b : C₂ n₂ → Fin 2) :
    (JP n₁ n₂ P).W (mk 1 (fun i => bv (a i)) (fun j => bv (b j))) = 9 ^ lev a b := by
  unfold JP
  rw [Pencil.W_diag, Fintype.prod_sum_type, Fintype.prod_sigma]
  have h1 : ∀ c : C₁ n₁ ⊕ C₂ n₂, ∏ k : Fin (wt c),
      zf (dJ P (Sum.inl ⟨c, k⟩) ⬝ᵥ mk 1 (fun i => bv (a i)) (fun j => bv (b j))) =
        3 ^ (wt c * (gbit a b c : ℕ)) := by
    intro c
    have : ∀ k : Fin (wt c),
        zf (dJ P (Sum.inl ⟨c, k⟩) ⬝ᵥ mk 1 (fun i => bv (a i)) (fun j => bv (b j))) =
          3 ^ (gbit a b c : ℕ) := by
      intro k
      rcases c with c | c <;>
        simp only [dJ, sub_dotProduct, xf_dot, ey_dot, mk, gbit, zf_bv_sub_one]
    rw [Finset.prod_congr rfl (fun k _ => this k), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, ← pow_mul, mul_comm]
  have h2 : ∏ k : Fin P, zf (dJ (n₁ := n₁) (n₂ := n₂) P (Sum.inr k) ⬝ᵥ
      mk 1 (fun i => bv (a i)) (fun j => bv (b j))) = 1 := by
    refine Finset.prod_eq_one (fun k _ => ?_)
    simp [dJ, mk, zf]
  rw [Finset.prod_congr rfl (fun c _ => h1 c), h2, mul_one, Finset.prod_pow_eq_pow_sum, lev,
    ← pow_mul, show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, mul_comm]

/-! ### The whole pencil -/

/-- `MP P c = JP P ⊕ RP c`. -/
noncomputable def MP (n₁ n₂ P : ℕ) (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) :=
  Pencil.blockSum (JP n₁ n₂ P) (RP n₁ n₂ c)

lemma W_MP_prog (hn₂ : 0 < n₂) (P : ℕ) (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3)
    (y : ZMod 3) (X₁ : C₁ n₁ → ZMod 3) (X₂ : C₂ n₂ → ZMod 3) :
    (MP n₁ n₂ P (fun _ _ => 0)).W (mk y X₁ X₂) =
      (MP n₁ n₂ P c).W (mk y X₁ X₂) + 8 * ((JP n₁ n₂ P).W (mk y X₁ X₂) * prog c y X₁ X₂) := by
  unfold MP
  rw [Pencil.W_blockSum, Pencil.W_blockSum, W_RP_prog hn₂ c]
  ring

/-! ### The indicator of the programmed points -/

lemma bits_injective {C : Type} [Fintype C] [DecidableEq C] :
    Function.Injective (fun (a : C → Fin 2) => fun i => bv (a i)) := by
  intro a a' h
  funext i
  exact bv_injective (congrFun h i)

lemma bits_eq_iff {C : Type} [Fintype C] [DecidableEq C] (a a' : C → Fin 2) :
    ((fun i => bv (a i)) = fun i => bv (a' i)) ↔ a = a' :=
  ⟨fun h => bits_injective h, fun h => h ▸ rfl⟩

lemma Fv_grid (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) (a : C₁ n₁ → Fin 2)
    (b : C₂ n₂ → Fin 2) : Fv c (fun i => bv (a i)) (fun j => bv (b j)) = c a b := by
  simp [Fv, bits_eq_iff]

lemma Fv_off₁ (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) (X₁ : C₁ n₁ → ZMod 3)
    (X₂ : C₂ n₂ → ZMod 3) (h : ∀ a : C₁ n₁ → Fin 2, X₁ ≠ fun i => bv (a i)) : Fv c X₁ X₂ = 0 := by
  simp [Fv, h]

lemma Fv_off₂ (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) (X₁ : C₁ n₁ → ZMod 3)
    (X₂ : C₂ n₂ → ZMod 3) (h : ∀ b : C₂ n₂ → Fin 2, X₂ ≠ fun j => bv (b j)) : Fv c X₁ X₂ = 0 := by
  simp [Fv, h]

/-- A sum supported on the image of an injective map. -/
lemma sum_eq_sum_inj {α γ : Type} [Fintype α] [Fintype γ] [DecidableEq α] (A : γ → α)
    (hA : Function.Injective A) (f : α → ℕ) (h0 : ∀ x, (∀ a, x ≠ A a) → f x = 0) :
    ∑ x, f x = ∑ a, f (A a) := by
  rw [← Finset.sum_image (f := f) (fun a _ b _ h => hA h)]
  refine (Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => h0 x ?_)).symm
  intro a ha
  exact hx (ha ▸ Finset.mem_image_of_mem A (Finset.mem_univ a))

lemma sum_zmod3 {M : Type} [AddCommMonoid M] (f : ZMod 3 → M) : ∑ y, f y = f 0 + f 1 + f 2 :=
  Fin.sum_univ_three f

/-- **Summing the programmed points.** For a weight `g` that is even under negation,
the excess of `MP P 0` over `MP P c` is `16 ∑_{c a b ≠ 0} 9 ^ lev a b * g (1, a, b)`. -/
theorem sum_MP_prog (hn₂ : 0 < n₂) (P : ℕ) (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3)
    (g : (Crd n₁ n₂ → ZMod 3) → ℕ) (hg : ∀ ξ, g (-ξ) = g ξ) :
    ∑ ξ, (MP n₁ n₂ P (fun _ _ => 0)).W ξ * g ξ =
      ∑ ξ, (MP n₁ n₂ P c).W ξ * g ξ +
        16 * ∑ a, ∑ b, (if c a b = 0 then 0 else 1) * (9 ^ lev a b *
          g (mk 1 (fun i => bv (a i)) (fun j => bv (b j)))) := by
  rw [sum_crd, sum_crd]
  simp only [W_MP_prog hn₂ P c, add_mul, Finset.sum_add_distrib]
  congr 1
  set Φ : (Crd n₁ n₂ → ZMod 3) → ℕ := fun ξ => (JP n₁ n₂ P).W ξ * g ξ with hΦ
  have hΦneg : ∀ ξ, Φ (-ξ) = Φ ξ := fun ξ => by
    simp only [hΦ, Pencil.W_neg, hg]
  have key : ∀ y X₁ X₂, 8 * ((JP n₁ n₂ P).W (mk y X₁ X₂) * prog c y X₁ X₂) * g (mk y X₁ X₂) =
      8 * (Φ (mk y X₁ X₂) * prog c y X₁ X₂) := by
    intro y X₁ X₂; simp only [hΦ]; ring
  simp only [key, ← Finset.mul_sum]
  rw [sum_zmod3]
  simp only [prog, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
    show (2 : ZMod 3) ≠ 1 by decide, if_false, if_true, mul_zero, Finset.sum_const_zero, zero_add]
  -- the slice `y = 2` is the negative of the slice `y = 1`
  have h2 : ∑ X₁ : C₁ n₁ → ZMod 3, ∑ X₂ : C₂ n₂ → ZMod 3,
      Φ (mk 2 X₁ X₂) * (if Fv c (-X₁) (-X₂) = 0 then 0 else 1) =
      ∑ X₁ : C₁ n₁ → ZMod 3, ∑ X₂ : C₂ n₂ → ZMod 3,
        Φ (mk 1 X₁ X₂) * (if Fv c X₁ X₂ = 0 then 0 else 1) := by
    rw [← Equiv.sum_comp (Equiv.neg _)]
    refine Finset.sum_congr rfl (fun X₁ _ => ?_)
    rw [← Equiv.sum_comp (Equiv.neg _)]
    refine Finset.sum_congr rfl (fun X₂ _ => ?_)
    simp only [Equiv.neg_apply, neg_neg]
    rw [show mk 2 (-X₁) (-X₂) = -mk 1 X₁ X₂ by rw [neg_mk]; rfl, hΦneg]
  rw [h2]
  -- reduce to grid points
  have hgrid : ∑ X₁ : C₁ n₁ → ZMod 3, ∑ X₂ : C₂ n₂ → ZMod 3,
      Φ (mk 1 X₁ X₂) * (if Fv c X₁ X₂ = 0 then 0 else 1) =
      ∑ a, ∑ b, (if c a b = 0 then 0 else 1) * (9 ^ lev a b *
          g (mk 1 (fun i => bv (a i)) (fun j => bv (b j)))) := by
    rw [sum_eq_sum_inj _ bits_injective]
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [sum_eq_sum_inj _ bits_injective]
      · refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Fv_grid, hΦ]
        simp only
        rw [W_JP_grid]
        ring
      · intro X₂ hX₂
        rw [Fv_off₂ c _ X₂ hX₂, if_pos rfl, mul_zero]
    · intro X₁ hX₁
      refine Finset.sum_eq_zero (fun X₂ _ => ?_)
      rw [Fv_off₁ c X₁ X₂ hX₁, if_pos rfl, mul_zero]
  rw [hgrid]
  ring

end Kourovka2051
