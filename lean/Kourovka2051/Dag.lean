module

public import Kourovka2051.Pencils

@[expose] public section

/-!
# Kernels of path matrices of acyclic graphs

For a weighted acyclic graph on `V` with source `s` and sink `t`, let `I - T` be its path matrix
and delete the row of `t` and the column of `s`. The kernel of the resulting square matrix is
`{β | P * β = 0}`, where `P` is the sum over paths from `s` to `t` of the products of weights.
We also show that left and right kernels of a square matrix over `ZMod 3` have the same size.
-/

set_option linter.unusedSectionVars false

namespace Kourovka2051

open Matrix Finset

/-! ### Left and right kernels -/

lemma card_ker_mulVec {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ (ZMod 3)) :
    Nat.card {b : κ → ZMod 3 // M *ᵥ b = 0} = 3 ^ (Fintype.card κ - M.rank) := by
  have e : {b : κ → ZMod 3 // M *ᵥ b = 0} ≃ LinearMap.ker M.mulVecLin :=
    Equiv.subtypeEquivRight (fun b => by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply])
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod 3), Nat.card_zmod]
  have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h
  congr 1
  rw [Matrix.rank]
  omega

lemma card_kerL_eq_kerR {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ (ZMod 3)) (hc : Fintype.card ι = Fintype.card κ) :
    Nat.card {a : ι → ZMod 3 // a ᵥ* M = 0} = Nat.card {b : κ → ZMod 3 // M *ᵥ b = 0} := by
  have e : {a : ι → ZMod 3 // a ᵥ* M = 0} ≃ {a : ι → ZMod 3 // Mᵀ *ᵥ a = 0} :=
    Equiv.subtypeEquivRight (fun a => by rw [Matrix.mulVec_transpose])
  rw [Nat.card_congr e, card_ker_mulVec, card_ker_mulVec, Matrix.rank_transpose, hc]

/-! ### Path matrices -/

section Dag

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `I - T` with the row of `t` and the column of `s` deleted. -/
def dagMat (T : V → V → ZMod 3) (s t : V) : Matrix {v // v ≠ t} {v // v ≠ s} (ZMod 3) :=
  fun v w => (if (v : V) = w then 1 else 0) - T v w

variable (T : V → V → ZMod 3) (s t : V) (hst : s ≠ t) (h : V → ℕ)
  (hT : ∀ v w, T v w ≠ 0 → h v < h w) (hTs : ∀ v, T v s = 0)

include hT hTs in
/-- Uniqueness of solutions of the path recursion vanishing at the sink. -/
lemma dag_uniq (q : V → ZMod 3) (hqt : q t = 0)
    (hq : ∀ v, v ≠ t → v ≠ s → q v = ∑ w, T v w * q w) : ∀ v, v ≠ s → q v = 0 := by
  classical
  let H := Finset.univ.sup h
  have hH : ∀ v, h v ≤ H := fun v => Finset.le_sup (Finset.mem_univ v)
  suffices key : ∀ n, ∀ v, H - h v = n → v ≠ s → q v = 0 by
    intro v hv; exact key _ v rfl hv
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hn hvs
    by_cases hvt : v = t
    · rw [hvt]; exact hqt
    rw [hq v hvt hvs]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    by_cases hw : T v w = 0
    · rw [hw, zero_mul]
    · have hlt := hT v w hw
      have hws : w ≠ s := by
        rintro rfl; exact hw (hTs v)
      rw [ih (H - h w) (by have := hH w; omega) w rfl hws, mul_zero]

/-- The extension of `b` by zero at `s`. -/
def extS (b : {v // v ≠ s} → ZMod 3) : V → ZMod 3 := fun v => if hv : v = s then 0 else b ⟨v, hv⟩

lemma dagMat_mulVec (b : {v // v ≠ s} → ZMod 3) (v : {v // v ≠ t}) :
    (dagMat T s t *ᵥ b) v = extS s b v - ∑ w, T v w * extS s b w := by
  have h2 : (∑ w, T v w * extS s b w) = ∑ w : {w // w ≠ s}, T v w * b w := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ s]
    simp only [extS, dif_pos, mul_zero, zero_add]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [dif_neg w.2]
  have h3 : (∑ w : {w // w ≠ s}, (if (v : V) = w then (1 : ZMod 3) else 0) * b w) =
      extS s b v := by
    by_cases hv : (v : V) = s
    · rw [Finset.sum_eq_zero]
      · simp [extS, hv]
      · intro w _
        have hne : (v : V) ≠ w := fun h' => w.2 (h'.symm.trans hv)
        simp [hne]
    · rw [Finset.sum_eq_single ⟨v, hv⟩]
      · simp [extS, hv]
      · intro w _ hw
        have hne : (v : V) ≠ w := fun h' => hw (Subtype.ext h'.symm)
        simp [hne]
      · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [h2, ← h3]
  simp only [mulVec, dotProduct, dagMat, sub_mul, Finset.sum_sub_distrib]

include hst hT hTs in
/-- **Kernel of a path matrix.** -/
theorem card_ker_dagMat (p : V → ZMod 3) (hpt : p t = 1)
    (hp : ∀ v, v ≠ t → p v = ∑ w, T v w * p w) :
    Nat.card {b : {v // v ≠ s} → ZMod 3 // dagMat T s t *ᵥ b = 0} = zf (p s) := by
  classical
  have hts : t ≠ s := fun h' => hst h'.symm
  -- equations satisfied by kernel vectors
  have keq : ∀ b : {v // v ≠ s} → ZMod 3, dagMat T s t *ᵥ b = 0 →
      ∀ v, v ≠ t → extS s b v = ∑ w, T v w * extS s b w := by
    intro b hb v hvt
    have := congrFun hb ⟨v, hvt⟩
    rw [dagMat_mulVec] at this
    exact sub_eq_zero.mp this
  -- kernel vectors are multiples of `p`
  have kform : ∀ b : {v // v ≠ s} → ZMod 3, dagMat T s t *ᵥ b = 0 →
      ∀ v, v ≠ s → extS s b v = extS s b t * p v := by
    intro b hb
    have := dag_uniq T s t h hT hTs (fun v => extS s b v - extS s b t * p v)
      (by simp [hpt]) (by
        intro v hvt hvs
        rw [keq b hb v hvt, hp v hvt, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun w _ => by ring))
    intro v hv
    exact sub_eq_zero.mp (this v hv)
  have kmul : ∀ b : {v // v ≠ s} → ZMod 3, dagMat T s t *ᵥ b = 0 →
      p s * extS s b t = 0 := by
    intro b hb
    have h0 := keq b hb s hst
    have hs0 : extS s b s = 0 := by simp [extS]
    have hsum : (∑ w, T s w * extS s b w) = extS s b t * p s := by
      rw [hp s hst, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hw : w = s
      · rw [hw, hTs s]; ring
      · rw [kform b hb w hw]; ring
    rw [hs0, hsum] at h0
    rw [mul_comm]; exact h0.symm
  have hinv : ∀ β : ZMod 3, p s * β = 0 → dagMat T s t *ᵥ (fun w => β * p w) = 0 := by
    intro β hβ
    funext v
    rw [dagMat_mulVec]
    have hext : ∀ w, extS s (fun w : {w // w ≠ s} => β * p w) w =
        if w = s then 0 else β * p w := by
      intro w; by_cases hw : w = s <;> simp [extS, hw]
    simp only [hext, Pi.zero_apply]
    have hsum : (∑ w, T v w * (if w = s then 0 else β * p w)) = β * ∑ w, T v w * p w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      by_cases hw : w = s
      · rw [if_pos hw, hw, hTs]; ring
      · rw [if_neg hw]; ring
    rw [hsum, ← hp v v.2]
    by_cases hv : (v : V) = s
    · rw [if_pos hv, hv]; rw [mul_comm] at hβ; rw [hβ]; ring
    · rw [if_neg hv]; ring
  have e : {b : {v // v ≠ s} → ZMod 3 // dagMat T s t *ᵥ b = 0} ≃
      {β : ZMod 3 // p s * β = 0} :=
    { toFun := fun b => ⟨extS s b.1 t, kmul b.1 b.2⟩
      invFun := fun β => ⟨fun w => β.1 * p w, hinv β.1 β.2⟩
      left_inv := fun b => by
        apply Subtype.ext
        funext w
        have := kform b.1 b.2 w w.2
        have hw : extS s b.1 w = b.1 w := by simp [extS, w.2]
        rw [hw] at this
        exact this.symm
      right_inv := fun β => by
        apply Subtype.ext
        simp [extS, hts, hpt] }
  rw [Nat.card_congr e, card_mul_eq_zero]

end Dag

end Kourovka2051
