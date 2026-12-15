module

public import Kourovka2051.Grid

@[expose] public section

/-!
# Counting the programmed points

For `i j < 9 ^ 2 ^ (n₁ + n₂)` the cross weights `progC i j` program, at each level `L`, as many
points of sector `0` as the base-9 digit `L` of `i`, and as many points of sector `1` as the
digit `L` of `j`. The three label bits give room for up to `8` points per sector and level.
The main result is `sum_progC`.
-/

set_option linter.unusedSectionVars false

attribute [-instance] FinEnum.decEq

namespace Kourovka2051

open Finset

/-! ### Elementary sums -/

lemma sum_range_two_mul {M : Type} [AddCommMonoid M] (g : ℕ → M) (n : ℕ) :
    ∑ p ∈ range (2 * n), g p = ∑ l ∈ range n, (g (2 * l) + g (2 * l + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, add_assoc]

lemma sum_lt_eight (D : ℕ) (hD : D ≤ 8) (f : ℕ) :
    ∑ l ∈ range 8, (if l < D then f else 0) = D * f := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  congr 1
  have : (range 8).filter (fun l => l < D) = range D := by
    ext l; simp only [mem_filter, mem_range]; omega
  rw [this, card_range]

/-- Sixteen sector/label codes: `p % 2` is the sector and `p / 2` the label. -/
lemma sum_sixteen (D : ℕ → ℕ) (hD0 : D 0 ≤ 8) (hD1 : D 1 ≤ 8) (f : ℕ → ℕ) :
    ∑ p ∈ range 16, (if p / 2 < D (p % 2) then f (p % 2) else 0) = D 0 * f 0 + D 1 * f 1 := by
  rw [show (16 : ℕ) = 2 * 8 by norm_num, sum_range_two_mul, sum_add_distrib]
  have h1 : ∀ l, 2 * l / 2 = l := fun l => by omega
  have h2 : ∀ l, 2 * l % 2 = 0 := fun l => by omega
  have h3 : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h4 : ∀ l, (2 * l + 1) % 2 = 1 := fun l => by omega
  simp only [h1, h2, h3, h4]
  rw [sum_lt_eight _ hD0, sum_lt_eight _ hD1]

/-- Base-`9` digits. -/
lemma sum_digits (x K : ℕ) : ∑ L ∈ range K, 9 ^ L * (x / 9 ^ L % 9) = x % 9 ^ K := by
  induction K with
  | zero => simp [Nat.mod_one]
  | succ K ih => rw [sum_range_succ, ih, Nat.mod_pow_succ]

lemma sum_range_mul {M : Type} [AddCommMonoid M] (A B : ℕ) (f : ℕ → M) :
    ∑ x ∈ range A, ∑ y ∈ range B, f (x + A * y) = ∑ L ∈ range (A * B), f L := by
  rw [Finset.sum_comm]
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ, ih, Nat.mul_succ, Finset.sum_range_add]
    congr 1
    exact sum_congr rfl (fun x _ => by rw [add_comm])

lemma sum_bits {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ a : Fin n → Fin 2, f (finFunctionFinEquiv a) = ∑ x ∈ range (2 ^ n), f x :=
  (finFunctionFinEquiv.sum_comp (fun x : Fin (2 ^ n) => f x)).trans (Fin.sum_univ_eq_sum_range f _)

/-! ### The programmed set -/

variable {n₁ n₂ : ℕ}

/-- The sector/label code of a left grid vector: its first four bits in binary. -/
def code (a : C₁ n₁ → Fin 2) : ℕ := (finFunctionFinEquiv (fun k : Fin 4 => a (Sum.inl k)) : ℕ)

lemma code_mod_two (a : C₁ n₁ → Fin 2) : code a % 2 = (a (Sum.inl 0) : ℕ) := by
  have h0 := (a (Sum.inl 0)).isLt
  simp only [code, finFunctionFinEquiv_apply, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  have : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [this]
  omega

lemma sum_left {M : Type} [AddCommMonoid M] (F : (C₁ n₁ → Fin 2) → M) :
    ∑ a, F a = ∑ a₀ : Fin 4 → Fin 2, ∑ a₁ : Fin n₁ → Fin 2, F (Sum.elim a₀ a₁) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin 4) (Fin n₁) (Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

lemma lev_elim (a₀ : Fin 4 → Fin 2) (a₁ : Fin n₁ → Fin 2) (b : C₂ n₂ → Fin 2) :
    lev (Sum.elim a₀ a₁) b =
      (finFunctionFinEquiv a₁ : ℕ) + 2 ^ n₁ * (finFunctionFinEquiv b : ℕ) := by
  simp only [lev, Fintype.sum_sum_type, wt, gbit, Sum.elim_inl, Sum.elim_inr, zero_mul,
    sum_const_zero, zero_add, finFunctionFinEquiv_apply, mul_sum, pow_add]
  congr 1
  · exact sum_congr rfl (fun i _ => mul_comm _ _)
  · exact sum_congr rfl (fun j _ => by ring)

/-- Base-`9` digit `L` of `i` (sector `0`) or of `j` (sector `1`). -/
def dig (i j σ L : ℕ) : ℕ := (if σ = 0 then i else j) / 9 ^ L % 9

/-- The cross weights: a point is programmed when its label is below the digit of its sector
at its level. -/
def progC (i j : ℕ) (a : C₁ n₁ → Fin 2) (b : C₂ n₂ → Fin 2) : ZMod 3 :=
  if code a / 2 < dig i j (code a % 2) (lev a b) then 1 else 0

/-- **Counting the programmed points.** -/
theorem sum_progC (i j : ℕ) (hi : i < 9 ^ 2 ^ (n₁ + n₂)) (hj : j < 9 ^ 2 ^ (n₁ + n₂))
    (w : ℕ → ℕ) :
    ∑ a, ∑ b, (if progC (n₁ := n₁) (n₂ := n₂) i j a b = 0 then 0 else 1) *
        (9 ^ lev a b * w (code a % 2)) = w 0 * i + w 1 * j := by
  set H : ℕ → ℕ → ℕ := fun p L => if p / 2 < dig i j (p % 2) L then 9 ^ L * w (p % 2) else 0
    with hH
  have hind : ∀ a b, (if progC (n₁ := n₁) (n₂ := n₂) i j a b = 0 then 0 else 1) *
      (9 ^ lev a b * w (code a % 2)) = H (code a) (lev a b) := by
    intro a b
    by_cases h : code a / 2 < dig i j (code a % 2) (lev a b)
    · simp only [progC, h, if_true, hH, show (1 : ZMod 3) ≠ 0 by decide, if_false, one_mul]
    · simp [progC, h, hH]
  simp only [hind]
  rw [sum_left]
  have step1 : ∀ a₀ : Fin 4 → Fin 2, ∑ a₁ : Fin n₁ → Fin 2, ∑ b : C₂ n₂ → Fin 2,
      H (code (Sum.elim a₀ a₁)) (lev (Sum.elim a₀ a₁) b) =
        ∑ L ∈ range (2 ^ (n₁ + n₂)), H (finFunctionFinEquiv a₀) L := by
    intro a₀
    simp only [lev_elim]
    have hc : ∀ a₁ : Fin n₁ → Fin 2, code (Sum.elim a₀ a₁) = (finFunctionFinEquiv a₀ : ℕ) :=
      fun _ => rfl
    simp only [hc]
    rw [sum_bits n₁ (fun x => ∑ b : C₂ n₂ → Fin 2,
      H (finFunctionFinEquiv a₀) (x + 2 ^ n₁ * (finFunctionFinEquiv b : ℕ)))]
    rw [sum_congr rfl (fun x _ => sum_bits n₂ (fun y => H (finFunctionFinEquiv a₀) (x + 2 ^ n₁ * y))),
      sum_range_mul, pow_add]
  rw [sum_congr rfl (fun a₀ _ => step1 a₀), sum_bits 4 (fun p => ∑ L ∈ range _, H p L),
    Finset.sum_comm]
  have step2 : ∀ L, ∑ p ∈ range (2 ^ 4), H p L =
      9 ^ L * (dig i j 0 L * w 0 + dig i j 1 L * w 1) := by
    intro L
    have h := sum_sixteen (fun σ => dig i j σ L) (by simp only [dig]; omega)
      (by simp only [dig]; omega) (fun σ => 9 ^ L * w σ)
    rw [show (2 : ℕ) ^ 4 = 16 by norm_num]
    refine h.trans ?_
    ring
  rw [sum_congr rfl (fun L _ => step2 L)]
  simp only [dig, ↓reduceIte, Nat.one_ne_zero, mul_add, sum_add_distrib]
  have e1 : ∑ L ∈ range (2 ^ (n₁ + n₂)), 9 ^ L * (i / 9 ^ L % 9 * w 0) =
      w 0 * ∑ L ∈ range (2 ^ (n₁ + n₂)), 9 ^ L * (i / 9 ^ L % 9) := by
    rw [mul_sum]; exact sum_congr rfl (fun L _ => by ring)
  have e2 : ∑ L ∈ range (2 ^ (n₁ + n₂)), 9 ^ L * (j / 9 ^ L % 9 * w 1) =
      w 1 * ∑ L ∈ range (2 ^ (n₁ + n₂)), 9 ^ L * (j / 9 ^ L % 9) := by
    rw [mul_sum]; exact sum_congr rfl (fun L _ => by ring)
  rw [e1, e2, sum_digits, sum_digits, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

end Kourovka2051
