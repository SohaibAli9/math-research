module

public import Kourovka2051.Dag

@[expose] public section

/-!
# A two-sided chain graph

The vertices are a source `inl none`, left chains `inl (some (a, j))` for `a : A₁` and
`j : Fin L₁`, right chains `inr (some (b, j))` for `b : A₂` and `j : Fin L₂`, and a sink
`inr none`. Along the left chain of `a` the weights are `f₁ a 0, ..., f₁ a (L₁ - 1)`, along the
right chain of `b` they are `f₂ b 0, ..., f₂ b (L₂ - 1)`, and the end of the left chain of `a`
is joined to the start of the right chain of `b` with weight `cr a b`. The sum over paths from
the source to the sink is `∑ a b, (∏ f₁ a) * cr a b * (∏ f₂ b)`.

`chainPencil` is the corresponding pencil `y I - T` with the sink row and the source column
deleted, and `W_chainPencil` computes its kernel weight on the slice `y = 1`.
-/

set_option linter.unusedSectionVars false

namespace Kourovka2051

open Finset Matrix

/-- Vertices of the two-sided chain graph. -/
abbrev CV (A₁ A₂ : Type) (L₁ L₂ : ℕ) := Option (A₁ × Fin L₁) ⊕ Option (A₂ × Fin L₂)

instance (priority := high) instDecidableEqCV {A₁ A₂ : Type} [DecidableEq A₁] [DecidableEq A₂]
    {L₁ L₂ : ℕ} : DecidableEq (CV A₁ A₂ L₁ L₂) := instDecidableEqSum

section Generic

variable {A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq A₁] [DecidableEq A₂]
  {L₁ L₂ : ℕ}

/-- Weighted adjacency of the two-sided chain graph, with weights in any type with zero. -/
def chainT {M : Type} [Zero M] (f₁ : A₁ → ℕ → M) (f₂ : A₂ → ℕ → M) (cr : A₁ → A₂ → M) :
    CV A₁ A₂ L₁ L₂ → CV A₁ A₂ L₁ L₂ → M
  | Sum.inl none, Sum.inl (some (a, j)) => if j.val = 0 then f₁ a 0 else 0
  | Sum.inl (some (a, j)), Sum.inl (some (a', j')) =>
      if a = a' ∧ j'.val = j.val + 1 then f₁ a j'.val else 0
  | Sum.inl (some (a, j)), Sum.inr (some (b, j')) =>
      if j.val + 1 = L₁ ∧ j'.val = 0 then cr a b else 0
  | Sum.inr (some (b, j)), Sum.inr (some (b', j')) =>
      if b = b' ∧ j'.val = j.val + 1 then f₂ b j.val else 0
  | Sum.inr (some (b, j)), Sum.inr none => if j.val + 1 = L₂ then f₂ b j.val else 0
  | _, _ => 0

/-- A height function for the chain graph. -/
def chainH : CV A₁ A₂ L₁ L₂ → ℕ
  | Sum.inl none => 0
  | Sum.inl (some (_, j)) => j.val + 1
  | Sum.inr (some (_, j)) => L₁ + 2 + j.val
  | Sum.inr none => L₁ + L₂ + 3

lemma chainT_dot {Γ : Type} [Fintype Γ] (f₁ : A₁ → ℕ → Γ → ZMod 3) (f₂ : A₂ → ℕ → Γ → ZMod 3)
    (cr : A₁ → A₂ → Γ → ZMod 3) (ξ : Γ → ZMod 3) (v w : CV A₁ A₂ L₁ L₂) :
    chainT f₁ f₂ cr v w ⬝ᵥ ξ =
      chainT (fun a i => f₁ a i ⬝ᵥ ξ) (fun b i => f₂ b i ⬝ᵥ ξ) (fun a b => cr a b ⬝ᵥ ξ) v w := by
  rcases v with (_ | ⟨a, j⟩) | (_ | ⟨b, j⟩) <;> rcases w with (_ | ⟨a', j'⟩) | (_ | ⟨b', j'⟩) <;>
    simp only [chainT] <;> (try split_ifs) <;> simp

lemma chainT_lt {M : Type} [Zero M] (f₁ : A₁ → ℕ → M) (f₂ : A₂ → ℕ → M) (cr : A₁ → A₂ → M)
    (v w : CV A₁ A₂ L₁ L₂) (hvw : chainT f₁ f₂ cr v w ≠ 0) :
    chainH v < chainH w := by
  by_contra hlt
  apply hvw
  rcases v with (_ | ⟨a, j⟩) | (_ | ⟨b, j⟩) <;> rcases w with (_ | ⟨a', j'⟩) | (_ | ⟨b', j'⟩) <;>
    simp only [chainH] at hlt <;> simp only [chainT] <;>
    first
    | rfl
    | (rw [if_neg]; intro hc; first | omega | exact absurd hc.2 (by omega))

lemma chainT_src {M : Type} [Zero M] (f₁ : A₁ → ℕ → M) (f₂ : A₂ → ℕ → M) (cr : A₁ → A₂ → M)
    (v : CV A₁ A₂ L₁ L₂) : chainT f₁ f₂ cr v (Sum.inl none) = 0 := by
  rcases v with (_ | ⟨a, j⟩) | (_ | ⟨b, j⟩) <;> rfl

/-- The product of the right weights from position `j` to the end. -/
def rightProd (f₂ : A₂ → ℕ → ZMod 3) (b : A₂) (j : ℕ) : ZMod 3 := ∏ i ∈ Ico j L₂, f₂ b i

/-- The value collected at the end of the left chain of `a`. -/
def leftVal (L₂ : ℕ) (f₂ : A₂ → ℕ → ZMod 3) (cr : A₁ → A₂ → ZMod 3) (a : A₁) : ZMod 3 :=
  ∑ b, cr a b * ∏ i ∈ range L₂, f₂ b i

/-- Path sums from each vertex to the sink. -/
def chainP (f₁ : A₁ → ℕ → ZMod 3) (f₂ : A₂ → ℕ → ZMod 3) (cr : A₁ → A₂ → ZMod 3) :
    CV A₁ A₂ L₁ L₂ → ZMod 3
  | Sum.inr none => 1
  | Sum.inr (some (b, j)) => ∏ i ∈ Ico j.val L₂, f₂ b i
  | Sum.inl (some (a, j)) => (∏ i ∈ Ico (j.val + 1) L₁, f₁ a i) * leftVal L₂ f₂ cr a
  | Sum.inl none => ∑ a, (∏ i ∈ range L₁, f₁ a i) * leftVal L₂ f₂ cr a

lemma sum_fin_val_eq {L : ℕ} (n : ℕ) (x : Fin L → ZMod 3) :
    ∑ j : Fin L, (if j.val = n then x j else 0) = if h : n < L then x ⟨n, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro j _ hj
      rw [if_neg]
      intro hj'
      exact hj (Fin.ext hj')
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg]
    intro hj
    exact h (hj ▸ j.2)

lemma chainP_rec (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (f₁ : A₁ → ℕ → ZMod 3)
    (f₂ : A₂ → ℕ → ZMod 3) (cr : A₁ → A₂ → ZMod 3) (v : CV A₁ A₂ L₁ L₂)
    (hv : v ≠ Sum.inr none) :
    chainP f₁ f₂ cr v = ∑ w, chainT f₁ f₂ cr v w * chainP f₁ f₂ cr w := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  rcases v with (_ | ⟨a, j⟩) | (_ | ⟨b, j⟩)
  · -- the source
    simp only [chainT, chainP, zero_mul, zero_add, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single ⟨0, hL₁⟩]
    · simp only [if_pos, Fin.val_zero]
      rw [Finset.range_eq_Ico, Finset.prod_eq_prod_Ico_succ_bot hL₁, mul_assoc]
    · intro j _ hj
      rw [if_neg (fun h => hj (Fin.ext h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- a vertex of a left chain
    simp only [chainT, chainP, zero_mul, zero_add, add_zero]
    have h1 : ∀ a' : A₁, ∑ j' : Fin L₁, (if a = a' ∧ j'.val = j.val + 1 then f₁ a j'.val else 0) *
        ((∏ i ∈ Ico (j'.val + 1) L₁, f₁ a' i) * leftVal L₂ f₂ cr a') =
        if a = a' then (if h : j.val + 1 < L₁ then f₁ a (j.val + 1) *
          ((∏ i ∈ Ico (j.val + 2) L₁, f₁ a i) * leftVal L₂ f₂ cr a) else 0) else 0 := by
      intro a'
      by_cases ha : a = a'
      · subst ha
        simp only [true_and, if_true, ite_mul, zero_mul]
        rw [sum_fin_val_eq (j.val + 1)
          (fun j' => f₁ a j'.val * ((∏ i ∈ Ico (j'.val + 1) L₁, f₁ a i) * leftVal L₂ f₂ cr a))]
      · simp [ha]
    have h2 : ∀ b : A₂, ∑ j' : Fin L₂, (if j.val + 1 = L₁ ∧ j'.val = 0 then cr a b else 0) *
        ∏ i ∈ Ico j'.val L₂, f₂ b i =
        if j.val + 1 = L₁ then cr a b * ∏ i ∈ range L₂, f₂ b i else 0 := by
      intro b
      by_cases hj : j.val + 1 = L₁
      · rw [if_pos hj]
        simp only [hj, true_and, ite_mul, zero_mul]
        rw [sum_fin_val_eq 0 (fun j' => cr a b * ∏ i ∈ Ico j'.val L₂, f₂ b i), dif_pos hL₂,
          Finset.range_eq_Ico]
      · simp [hj]
    rw [Finset.sum_congr rfl (fun a' _ => h1 a'), Finset.sum_congr rfl (fun b _ => h2 b),
      Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    have hj := j.2
    by_cases hj1 : j.val + 1 < L₁
    · rw [dif_pos hj1, Finset.prod_eq_prod_Ico_succ_bot hj1]
      have hne : j.val + 1 ≠ L₁ := by omega
      simp only [hne, if_false, Finset.sum_const_zero, add_zero]
      ring
    · have heq : j.val + 1 = L₁ := by omega
      rw [dif_neg hj1]
      simp only [heq, if_true, zero_add, Finset.Ico_self, Finset.prod_empty, one_mul]
      rfl
  · -- the sink is excluded
    exact absurd rfl hv
  · -- a vertex of a right chain
    simp only [chainT, chainP, zero_mul, Finset.sum_const_zero, zero_add, mul_one]
    have h1 : ∀ b' : A₂, ∑ j' : Fin L₂, (if b = b' ∧ j'.val = j.val + 1 then f₂ b j.val else 0) *
        ∏ i ∈ Ico j'.val L₂, f₂ b' i =
        if b = b' then (if h : j.val + 1 < L₂ then f₂ b j.val *
          ∏ i ∈ Ico (j.val + 1) L₂, f₂ b i else 0) else 0 := by
      intro b'
      by_cases hb : b = b'
      · subst hb
        simp only [true_and, if_true, ite_mul, zero_mul]
        rw [sum_fin_val_eq (j.val + 1) (fun j' => f₂ b j.val * ∏ i ∈ Ico j'.val L₂, f₂ b i)]
      · simp [hb]
    rw [Finset.sum_congr rfl (fun b' _ => h1 b'), Finset.sum_ite_eq, if_pos (Finset.mem_univ _),
      Finset.prod_eq_prod_Ico_succ_bot j.2]
    by_cases hj1 : j.val + 1 < L₂
    · have hne : j.val + 1 ≠ L₂ := by omega
      rw [dif_pos hj1]
      simp [hne]
    · have heq : j.val + 1 = L₂ := by omega
      rw [dif_neg hj1]
      simp [heq]

lemma card_ne_eq {V : Type} [Fintype V] [DecidableEq V] (x : V) :
    Fintype.card {v // v ≠ x} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]

end Generic

/-! ### The chain pencil -/

section Pencil

variable {A₁ A₂ : Type} [Fintype A₁] [Fintype A₂] [DecidableEq A₁] [DecidableEq A₂]
  {L₁ L₂ : ℕ} {Γ : Type} [Fintype Γ] [DecidableEq Γ]

/-- The pencil `y I - T` of the chain graph, without the sink row and the source column. -/
def chainPencil (L₁ L₂ : ℕ) (ey : Γ → ZMod 3) (f₁ : A₁ → ℕ → Γ → ZMod 3)
    (f₂ : A₂ → ℕ → Γ → ZMod 3) (cr : A₁ → A₂ → Γ → ZMod 3) :
    Pencil {v : CV A₁ A₂ L₁ L₂ // v ≠ Sum.inr none} {v : CV A₁ A₂ L₁ L₂ // v ≠ Sum.inl none} Γ :=
  fun v w => (if (v : CV A₁ A₂ L₁ L₂) = w then ey else 0) -
    chainT f₁ f₂ cr (v : CV A₁ A₂ L₁ L₂) (w : CV A₁ A₂ L₁ L₂)

lemma chainPencil_eval (ey : Γ → ZMod 3) (f₁ : A₁ → ℕ → Γ → ZMod 3)
    (f₂ : A₂ → ℕ → Γ → ZMod 3) (cr : A₁ → A₂ → Γ → ZMod 3) (ξ : Γ → ZMod 3) :
    (chainPencil L₁ L₂ ey f₁ f₂ cr).eval ξ =
      fun (v : {v : CV A₁ A₂ L₁ L₂ // v ≠ Sum.inr none})
        (w : {v : CV A₁ A₂ L₁ L₂ // v ≠ Sum.inl none}) =>
      (if (v : CV A₁ A₂ L₁ L₂) = w then ey ⬝ᵥ ξ else 0) -
        chainT (fun a i => f₁ a i ⬝ᵥ ξ) (fun b i => f₂ b i ⬝ᵥ ξ) (fun a b => cr a b ⬝ᵥ ξ)
          (v : CV A₁ A₂ L₁ L₂) (w : CV A₁ A₂ L₁ L₂) := by
  funext v w
  simp only [Pencil.eval, chainPencil, sub_dotProduct, chainT_dot]
  split_ifs <;> simp

/-- **The kernel weight of the chain pencil on the slice `y = 1`.** -/
theorem W_chainPencil (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (ey : Γ → ZMod 3)
    (f₁ : A₁ → ℕ → Γ → ZMod 3) (f₂ : A₂ → ℕ → Γ → ZMod 3) (cr : A₁ → A₂ → Γ → ZMod 3)
    (ξ : Γ → ZMod 3) (hy : ey ⬝ᵥ ξ = 1) :
    (chainPencil L₁ L₂ ey f₁ f₂ cr).W ξ =
      zf (∑ a, (∏ i ∈ range L₁, f₁ a i ⬝ᵥ ξ) *
        ∑ b, (cr a b ⬝ᵥ ξ) * ∏ i ∈ range L₂, f₂ b i ⬝ᵥ ξ) ^ 2 := by
  classical
  set T := chainT (L₁ := L₁) (L₂ := L₂) (fun a i => f₁ a i ⬝ᵥ ξ) (fun b i => f₂ b i ⬝ᵥ ξ)
    (fun a b => cr a b ⬝ᵥ ξ) with hTdef
  have hev : (chainPencil L₁ L₂ ey f₁ f₂ cr).eval ξ = dagMat T (Sum.inl none) (Sum.inr none) := by
    rw [chainPencil_eval, hy]
    rfl
  have hst : (Sum.inl none : CV A₁ A₂ L₁ L₂) ≠ Sum.inr none := Sum.inl_ne_inr
  have hker := card_ker_dagMat T (Sum.inl none) (Sum.inr none) hst chainH
    (fun v w h => chainT_lt _ _ _ v w h) (fun v => chainT_src _ _ _ v)
    (chainP (fun a i => f₁ a i ⬝ᵥ ξ) (fun b i => f₂ b i ⬝ᵥ ξ) (fun a b => cr a b ⬝ᵥ ξ)) rfl
    (fun v hv => chainP_rec hL₁ hL₂ _ _ _ v hv)
  have hc : Fintype.card {v : CV A₁ A₂ L₁ L₂ // v ≠ Sum.inr none} =
      Fintype.card {v : CV A₁ A₂ L₁ L₂ // v ≠ Sum.inl none} := by
    rw [card_ne_eq, card_ne_eq]
  unfold Pencil.W
  rw [hev, card_kerL_eq_kerR _ hc, hker, sq]
  rfl

/-- On the slice `y = 0` the pencil does not see cross weights that are multiples of `ey`. -/
lemma chainPencil_eval_y0 (ey : Γ → ZMod 3) (f₁ : A₁ → ℕ → Γ → ZMod 3)
    (f₂ : A₂ → ℕ → Γ → ZMod 3) (c : A₁ → A₂ → ZMod 3) (ξ : Γ → ZMod 3) (hy : ey ⬝ᵥ ξ = 0) :
    (chainPencil L₁ L₂ ey f₁ f₂ (fun a b => c a b • ey)).eval ξ =
      (chainPencil L₁ L₂ ey f₁ f₂ (fun _ _ => 0)).eval ξ := by
  rw [chainPencil_eval, chainPencil_eval]
  simp only [smul_dotProduct, hy, smul_eq_mul, mul_zero, zero_dotProduct]
  rfl

end Pencil

end Kourovka2051
