module

public import Kourovka2051.Count
public import Kourovka2051.Arith

@[expose] public section

/-!
# Assembly: every large odd number is a class number

For sizes `n₁, n₂, P` and cross weights `c` let `Etot P c = MP P c ⊕ U`, where `U` is the
`1 × 1` pencil reading the sector coordinate, and let `G = ZMod s ⋊ PG (Etot P c)` for
`s = v ^ 2 + v + 1` with `3 ∣ v`, acting through the cube root of unity `v` mod `s`.

* `classNum_Etot`: `k(G) = ∑ ξ, W ξ * (zf (ξ u) ^ 2 + s - 1)`.
* `classNum_prog`: `k(G) + 16 ((s + 8) i + s j) = s A + 8 B` for `c = progC i j`, where
  `A` and `B` do not depend on `s`, `i`, `j`.
* `kourovka_20_51_large`: every odd `t ≥ 30 * 9 ^ 10 ^ 10` is the class number of a finite
  nonabelian group of odd order.
-/

set_option linter.unusedSectionVars false

/- The `DecidableEq` instances of the row and column types of `MP` are large terms. -/
set_option synthInstance.maxSize 1024

attribute [-instance] FinEnum.decEq

namespace Kourovka2051

open Finset Matrix

variable {n₁ n₂ : ℕ}

/-! ### Sizes -/

lemma geom2 (n : ℕ) : ∑ i : Fin n, 2 ^ (i : ℕ) + 1 = 2 ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n]
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

lemma card_sigJ [Fintype (Σ c : C₁ n₁ ⊕ C₂ n₂, Fin (wt c))] :
    Fintype.card (Σ c : C₁ n₁ ⊕ C₂ n₂, Fin (wt c)) = 2 ^ (n₁ + n₂) - 1 := by
  rw [Fintype.card_eq_nat_card, Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.sum_sum_type, wt,
    sum_const_zero, zero_add]
  have h1 := geom2 n₁
  have h2 := geom2 n₂
  have e : ∑ j : Fin n₂, 2 ^ (n₁ + (j : ℕ)) = 2 ^ n₁ * ∑ j : Fin n₂, 2 ^ (j : ℕ) := by
    rw [mul_sum]; exact sum_congr rfl (fun j _ => pow_add _ _ _)
  rw [e, pow_add]
  generalize ∑ j : Fin n₂, 2 ^ (j : ℕ) = S₂ at h2 ⊢
  generalize ∑ i : Fin n₁, 2 ^ (i : ℕ) = S₁ at h1 ⊢
  rw [← h1, ← h2]
  have : (S₁ + 1) * (S₂ + 1) = S₁ + (S₁ + 1) * S₂ + 1 := by ring
  omega

lemma card_rowR
    [Fintype {v : CV (C₁ n₁ → Fin 2) (C₂ n₂ → Fin 2) (Ln₁ n₁) (Ln₂ n₂) // v ≠ Sum.inr none}] :
    Fintype.card {v : CV (C₁ n₁ → Fin 2) (C₂ n₂ → Fin 2) (Ln₁ n₁) (Ln₂ n₂) // v ≠ Sum.inr none} =
      Rsz n₁ n₂ + 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp only [CV, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Rsz, Ln₁, Ln₂]
  omega

lemma card_colR
    [Fintype {v : CV (C₁ n₁ → Fin 2) (C₂ n₂ → Fin 2) (Ln₁ n₁) (Ln₂ n₂) // v ≠ Sum.inl none}] :
    Fintype.card {v : CV (C₁ n₁ → Fin 2) (C₂ n₂ → Fin 2) (Ln₁ n₁) (Ln₂ n₂) // v ≠ Sum.inl none} =
      Rsz n₁ n₂ + 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp only [CV, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Rsz, Ln₁, Ln₂]
  omega

lemma W_MP_zero (P : ℕ) (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) :
    (MP n₁ n₂ P c).W 0 = 3 ^ (2 * (2 ^ (n₁ + n₂) + P + Rsz n₁ n₂)) := by
  rw [Pencil.W_zero, ← pow_add]
  simp only [Fintype.card_sum, Fintype.card_fin, card_rowR, card_colR, card_sigJ]
  have := Nat.one_le_two_pow (n := n₁ + n₂)
  congr 1
  omega

lemma W_MP_le (P : ℕ) (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3)
    (ξ : Crd n₁ n₂ → ZMod 3) :
    (MP n₁ n₂ P c).W ξ ≤ 3 ^ (2 * (2 ^ (n₁ + n₂) + P + Rsz n₁ n₂)) := by
  have h := Pencil.W_le (MP n₁ n₂ P c) ξ
  rw [← pow_add] at h
  simp only [Fintype.card_sum, Fintype.card_fin, card_rowR, card_colR, card_sigJ] at h
  have := Nat.one_le_two_pow (n := n₁ + n₂)
  refine h.trans_eq ?_
  congr 1
  omega

lemma card_Crd : Fintype.card (Crd n₁ n₂ → ZMod 3) = 3 ^ (n₁ + n₂ + 5) := by
  simp only [Fintype.card_fun, ZMod.card, Crd, Fintype.card_option, Fintype.card_sum,
    Fintype.card_fin]
  congr 1
  omega

/-! ### The quantities `A` and `B` -/

/-- `A`: the total weight of the unprogrammed pencil. -/
noncomputable def Aof (n₁ n₂ P : ℕ) : ℕ := ∑ ξ, (MP n₁ n₂ P (fun _ _ => 0)).W ξ

/-- `B`: the weight of the unprogrammed pencil on the sector `ξ u = 0`. -/
noncomputable def Bof (n₁ n₂ P : ℕ) : ℕ :=
  ∑ ξ : Crd n₁ n₂ → ZMod 3,
    if ξ (some (Sum.inl (Sum.inl 0))) = 0 then (MP n₁ n₂ P (fun _ _ => 0)).W ξ else 0

lemma Aof_lower (P : ℕ) : 3 ^ (2 * (2 ^ (n₁ + n₂) + P + Rsz n₁ n₂)) ≤ Aof n₁ n₂ P := by
  rw [← W_MP_zero P (fun _ _ => 0)]
  exact Finset.single_le_sum (f := fun ξ => (MP n₁ n₂ P (fun _ _ => 0)).W ξ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)

lemma Aof_upper (P : ℕ) :
    Aof n₁ n₂ P ≤ 3 ^ (n₁ + n₂ + 5 + 2 * (2 ^ (n₁ + n₂) + P + Rsz n₁ n₂)) := by
  unfold Aof
  calc ∑ ξ, (MP n₁ n₂ P (fun _ _ => 0)).W ξ
      ≤ ∑ _ξ : Crd n₁ n₂ → ZMod 3, 3 ^ (2 * (2 ^ (n₁ + n₂) + P + Rsz n₁ n₂)) :=
        sum_le_sum (fun ξ _ => W_MP_le P _ ξ)
    _ = 3 ^ (n₁ + n₂ + 5) * 3 ^ (2 * (2 ^ (n₁ + n₂) + P + Rsz n₁ n₂)) := by
        rw [sum_const, card_univ, card_Crd, smul_eq_mul]
    _ = _ := by rw [← pow_add]

lemma Aof_odd (P : ℕ) : Odd (Aof n₁ n₂ P) := by
  unfold Aof
  rw [Nat.odd_iff, Finset.sum_nat_mod]
  have h : ∀ ξ, (MP n₁ n₂ P (fun _ _ => 0)).W ξ % 2 = 1 :=
    fun ξ => Nat.odd_iff.mp (Pencil.W_odd _ ξ)
  simp only [h, sum_const, card_univ, card_Crd, smul_eq_mul, mul_one]
  exact Nat.odd_iff.mp (Odd.pow (by decide))

lemma Bof_le (P : ℕ) : Bof n₁ n₂ P ≤ Aof n₁ n₂ P :=
  sum_le_sum (fun ξ _ => by split_ifs <;> omega)

/-! ### The class number -/

/-- The `1 × 1` pencil reading the sector coordinate. -/
def Upen (n₁ n₂ : ℕ) : Pencil Unit Unit (Crd n₁ n₂) :=
  Pencil.diag (fun _ => xf (Sum.inl (Sum.inl 0)))

/-- The full pencil. -/
noncomputable def Etot (n₁ n₂ P : ℕ) (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) :=
  Pencil.blockSum (MP n₁ n₂ P c) (Upen n₁ n₂)

/-- The weight of a point in the class number. -/
def gw (s : ℕ) (ξ : Crd n₁ n₂ → ZMod 3) : ℕ := zf (ξ (some (Sum.inl (Sum.inl 0)))) ^ 2 + (s - 1)

lemma zf_neg (x : ZMod 3) : zf (-x) = zf x := by
  revert x; decide

lemma gw_neg (s : ℕ) (ξ : Crd n₁ n₂ → ZMod 3) : gw s (-ξ) = gw s ξ := by
  simp only [gw, Pi.neg_apply, zf_neg]

lemma zf_bv (x : Fin 2) : zf (bv x) = if (x : ℕ) = 0 then 3 else 1 := by
  revert x; decide

lemma zf_sq (x : ZMod 3) : zf x ^ 2 = if x = 0 then 9 else 1 := by
  revert x; decide

/-- The two sector weights. -/
def wv (s σ : ℕ) : ℕ := if σ = 0 then s + 8 else s

lemma gw_grid (s : ℕ) (hs : 1 ≤ s) (a : C₁ n₁ → Fin 2) (b : C₂ n₂ → Fin 2) :
    gw s (mk 1 (fun i => bv (a i)) (fun j => bv (b j))) = wv s (code a % 2) := by
  rw [code_mod_two]
  show zf (bv (a (Sum.inl 0))) ^ 2 + (s - 1) = _
  rw [zf_bv]
  unfold wv
  split_ifs <;> omega

theorem classNum_Etot {s : ℕ} [NeZero s] (hs1 : 1 < s) (P : ℕ)
    (c : (C₁ n₁ → Fin 2) → (C₂ n₂ → Fin 2) → ZMod 3) (u : (ZMod s)ˣ) (hu : u ^ 3 = 1)
    (hu1 : IsUnit ((u : ZMod s) - 1)) (hu2 : IsUnit ((u : ZMod s) ^ 2 - 1)) :
    Nat.card (ConjClasses (SD s (chiE (Etot n₁ n₂ P c) u hu))) =
      ∑ ξ, (MP n₁ n₂ P c).W ξ * gw s ξ := by
  have h := classNum_SD_PG hs1 (Etot n₁ n₂ P c) u hu hu1 hu2
  have hU : ∀ ξ, (Upen n₁ n₂).W ξ = zf (ξ (some (Sum.inl (Sum.inl 0)))) ^ 2 := by
    intro ξ
    rw [Upen, Pencil.W_diag]
    simp [xf_dot]
  have h1 : ∑ ξ, (Etot n₁ n₂ P c).W ξ =
      ∑ ξ, (MP n₁ n₂ P c).W ξ * zf (ξ (some (Sum.inl (Sum.inl 0)))) ^ 2 :=
    sum_congr rfl (fun ξ _ => by rw [Etot, Pencil.W_blockSum, hU])
  have h2 : ∑ ξ, (Pencil.rowsInl (Etot n₁ n₂ P c)).W ξ = ∑ ξ, (MP n₁ n₂ P c).W ξ * 3 :=
    sum_congr rfl (fun ξ _ => by
      rw [Etot, Pencil.W_rowsInl_blockSum, Fintype.card_unit, pow_one])
  rw [h1, h2] at h
  have e : 3 * ∑ ξ, (MP n₁ n₂ P c).W ξ * gw s ξ =
      3 * ∑ ξ, (MP n₁ n₂ P c).W ξ * zf (ξ (some (Sum.inl (Sum.inl 0)))) ^ 2 +
        (s - 1) * ∑ ξ, (MP n₁ n₂ P c).W ξ * 3 := by
    simp only [gw, mul_add, sum_add_distrib, mul_sum]
    congr 1
    exact sum_congr rfl (fun _ _ => by ring)
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) (h.trans e.symm)

lemma sum_W0_gw (s : ℕ) (hs : 1 ≤ s) (P : ℕ) :
    ∑ ξ, (MP n₁ n₂ P (fun _ _ => 0)).W ξ * gw s ξ = s * Aof n₁ n₂ P + 8 * Bof n₁ n₂ P := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  rw [Aof, Bof, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl (fun ξ _ => ?_)
  rw [gw, zf_sq, Nat.add_sub_cancel]
  split_ifs <;> ring

/-- **The class number of the programmed group.** -/
theorem classNum_prog {s : ℕ} [NeZero s] (hs1 : 1 < s) (P : ℕ) (hn₂ : 0 < n₂) (i j : ℕ)
    (hi : i < 9 ^ 2 ^ (n₁ + n₂)) (hj : j < 9 ^ 2 ^ (n₁ + n₂)) (u : (ZMod s)ˣ) (hu : u ^ 3 = 1)
    (hu1 : IsUnit ((u : ZMod s) - 1)) (hu2 : IsUnit ((u : ZMod s) ^ 2 - 1)) :
    Nat.card (ConjClasses (SD s (chiE (Etot n₁ n₂ P (progC i j)) u hu))) +
        16 * ((s + 8) * i + s * j) = s * Aof n₁ n₂ P + 8 * Bof n₁ n₂ P := by
  rw [classNum_Etot hs1 P (progC i j) u hu hu1 hu2, ← sum_W0_gw s (by omega) P,
    sum_MP_prog hn₂ P (progC i j) (gw s) (gw_neg s)]
  congr 2
  simp only [gw_grid s (by omega)]
  rw [sum_progC i j hi hj (wv s)]
  simp [wv]

/-! ### The cube root of unity -/

/-- For `s = (3 w) ^ 2 + 3 w + 1`, `3 w` is a cube root of unity mod `s` with `u - 1` and
`u ^ 2 - 1` units. -/
lemma exists_cube_root (s w : ℕ) (hs : s = (3 * w) ^ 2 + 3 * w + 1) :
    ∃ u : (ZMod s)ˣ, ∃ hu : u ^ 3 = 1,
      IsUnit ((u : ZMod s) - 1) ∧ IsUnit ((u : ZMod s) ^ 2 - 1) := by
  have hS : (3 * (w : ZMod s)) ^ 2 + 3 * (w : ZMod s) + 1 = 0 := by
    have h : (((3 * w) ^ 2 + 3 * w + 1 : ℕ) : ZMod s) = 0 := by
      rw [← hs]; exact ZMod.natCast_self s
    push_cast at h
    exact h
  set u₀ : ZMod s := 3 * (w : ZMod s) with hu₀
  let u : (ZMod s)ˣ := ⟨u₀, u₀ ^ 2, by linear_combination (u₀ - 1) * hS,
    by linear_combination (u₀ - 1) * hS⟩
  have hu : u ^ 3 = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one]
    show u₀ ^ 3 = 1
    linear_combination (u₀ - 1) * hS
  have hu1 : IsUnit (u₀ - 1) := by
    refine IsUnit.of_mul_eq_one ((u₀ + 2) * (3 * (w : ZMod s) ^ 2 + w)) ?_
    rw [hu₀]
    linear_combination (3 * (w : ZMod s) ^ 2 + w - 1) * hS
  have hu3 : IsUnit (u₀ + 1) :=
    IsUnit.of_mul_eq_one (-u₀) (by linear_combination (-1 : ZMod s) * hS)
  refine ⟨u, hu, hu1, ?_⟩
  show IsUnit (u₀ ^ 2 - 1)
  rw [show u₀ ^ 2 - 1 = (u₀ - 1) * (u₀ + 1) by ring]
  exact hu1.mul hu3

/-! ### The theorem -/

/-- **Kourovka Notebook Problem 20.51, asymptotic form.** Every odd `t ≥ 30 * 9 ^ 10 ^ 10` is
the number of conjugacy classes of a finite nonabelian group of odd order. -/
theorem kourovka_20_51_large : ∀ t ≥ 30 * 9 ^ 10 ^ 10, Odd t →
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t := by
  intro t ht hodd
  generalize hT : 10 ^ 10 = T at ht
  have ht' : 9 ^ T ≤ t := le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) ht
  obtain ⟨n₁, n₂, P, hn₂, hsol⟩ := exists_solution T t (le_of_eq hT) ht' hodd
  obtain ⟨v, ⟨w, rfl⟩, hv48, i, j, hi, hj, heq⟩ :=
    hsol (Aof n₁ n₂ P) (Bof n₁ n₂ P) (Aof_odd P) (Bof_le P) (Aof_lower P) (Aof_upper P)
  obtain ⟨s, hs⟩ : ∃ s, s = (3 * w) ^ 2 + 3 * w + 1 := ⟨_, rfl⟩
  rw [← hs] at heq
  have hs1 : 1 < s := by
    have : 1 ≤ (3 * w) ^ 2 + 3 * w := by
      have : 1 ≤ 3 * w := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    omega
  have : NeZero s := ⟨by omega⟩
  have hs_odd : Odd s := by
    have h := (Nat.even_mul_succ_self (3 * w)).add_one
    rw [show 3 * w * (3 * w + 1) + 1 = s by rw [hs]; ring] at h
    exact h
  obtain ⟨u, hu, hu1, hu2⟩ := exists_cube_root s w hs
  have hk := classNum_prog hs1 P (by omega) i j hi hj u hu hu1 hu2
  set E := Etot n₁ n₂ P (progC i j)
  refine ⟨SD s (chiE E u hu), inferInstance,
    Finite.of_equiv _ SemidirectProduct.equivProd.symm, ?_, ?_, ?_⟩
  · refine sd_nonabelian hs1 (chiE E u hu) ⟨Pi.single (Sum.inr ()) 1, 0, 0⟩ ?_
    rw [chiE_apply]
    simp only [Pi.single_eq_same]
    rw [show ZMod.val (1 : ZMod 3) = 1 from rfl, pow_one]
    exact hu1
  · refine sd_odd_card (chiE E u hu) hs_odd ?_
    rw [PG.card_eq]
    exact ((Odd.pow (by decide)).mul (Odd.pow (by decide))).mul (Odd.pow (by decide))
  · generalize Nat.card (ConjClasses (SD s (chiE E u hu))) = k at hk ⊢
    generalize s * Aof n₁ n₂ P = X at hk heq
    generalize (s + 8) * i = Y at hk heq
    generalize s * j = Z at hk heq
    omega

end Kourovka2051
