module

public import Bonsai69.Spec
public import Bonsai69.Poly
public import Bonsai69.TreeDef

@[expose] public section

/-!
# Combinatorial bridge for Conjecture 6.9

Proves the three main combinatorial theorems connecting `RootedTree n`, anchored subtrees,
bonsai components under bijective labelings, and the polynomial `P_node`:
1. `anchoredSubtree_disjoint`: disjointness and cardinality of
   `strictAncestors T v ∪ S.erase v` and `boundary T S`.
2. `bonsaiComponent_iff_anchored`: exact characterization of `(IsRecord T L v ∧ bonsaiComponent T L v = S)`
   in terms of anchored subtrees and label inequalities.
3. `P_node_eq_sum_anchored`: expansion of `zVar * ∏ c ∈ children T v, P_node T c` as a sum over
   `anchoredSubtrees T v`.
-/

namespace Bonsai69

open scoped BigOperators

section AncestorHelpers

variable {n : ℕ} (T : RootedTree n)

private lemma isStrictAncestor_irrefl (v : Fin n) : ¬ IsStrictAncestor T v v :=
  fun h => h.1 rfl

private lemma isStrictAncestor_asymm {u v : Fin n}
    (h1 : IsStrictAncestor T u v) (h2 : IsStrictAncestor T v u) : False :=
  isStrictAncestor_irrefl T u (h1.trans T h2)

private lemma isStrictAncestor_parent {w : Fin n} (hw : w ≠ T.root) :
    IsStrictAncestor T (T.parent w) w := by
  rw [isStrictAncestor_iff_exists]
  refine ⟨?_, 1, by simp⟩
  intro h
  exact hw (eq_root_of_parent_eq_self T h)

private lemma mem_children_parent {w : Fin n} (hw : w ≠ T.root) :
    w ∈ children T (T.parent w) := by
  simp [children, hw]

private lemma depth_parent_lt {w : Fin n} (hw : w ≠ T.root) :
    depth T (T.parent w) < depth T w := by
  have h := depth_child T (mem_children_parent T hw)
  omega

private lemma ne_root_of_isStrictAncestor {u w : Fin n} (h : IsStrictAncestor T u w) :
    w ≠ T.root := by
  intro hr
  subst hr
  have hmem : u ∈ strictAncestors T T.root := by
    simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and]
    exact h
  rw [strictAncestors_root] at hmem
  exact Finset.notMem_empty u hmem

private lemma strictAncestors_ssubset_of_isStrictAncestor {u v : Fin n}
    (h : IsStrictAncestor T u v) :
    strictAncestors T u ⊂ strictAncestors T v := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.trans T h
  · intro heq
    have hmem : u ∈ strictAncestors T v := by
      simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h
    rw [← heq] at hmem
    exact not_mem_strictAncestors_self T u hmem

private lemma depth_lt_of_isStrictAncestor {u v : Fin n}
    (h : IsStrictAncestor T u v) :
    depth T u < depth T v :=
  Finset.card_lt_card (strictAncestors_ssubset_of_isStrictAncestor T h)

private lemma isStrictAncestor_of_mem_anchoredSubtree {v : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) :
    ∀ w ∈ S, w = v ∨ IsStrictAncestor T v w := by
  intro w
  induction hd : depth T w using Nat.strong_induction_on generalizing w with
  | _ d ih =>
    intro hw
    rcases hS.2 w hw with rfl | ⟨hw_root, hw_par⟩
    · exact Or.inl rfl
    · right
      have hlt : depth T (T.parent w) < d := by
        rw [← hd]
        exact depth_parent_lt T hw_root
      have hpar := ih (depth T (T.parent w)) hlt (T.parent w) rfl hw_par
      have hstep := isStrictAncestor_parent T hw_root
      rcases hpar with heq | hanc
      · rwa [← heq]
      · exact hanc.trans T hstep

private lemma isStrictAncestor_of_mem_boundary {v : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) {b : Fin n} (hb : b ∈ boundary T S) :
    IsStrictAncestor T v b := by
  simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rcases hb with ⟨_, hb_root, hb_par⟩
  have hstep := isStrictAncestor_parent T hb_root
  rcases isStrictAncestor_of_mem_anchoredSubtree T hS (T.parent b) hb_par with heq | hanc
  · rwa [← heq]
  · exact hanc.trans T hstep

private lemma strictAncestors_subset_of_mem_anchoredSubtree {v : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) :
    ∀ x ∈ S, strictAncestors T x ⊆ strictAncestors T v ∪ S := by
  intro x
  induction hd : depth T x using Nat.strong_induction_on generalizing x with
  | _ d ih =>
    intro hx
    rcases hS.2 x hx with rfl | ⟨hx_root, hx_par⟩
    · exact Finset.subset_union_left
    · have hch := mem_children_parent T hx_root
      rw [strictAncestors_child T hch]
      intro u hu
      rw [Finset.mem_insert] at hu
      rcases hu with rfl | hu'
      · exact Finset.mem_union_right _ hx_par
      · have hlt : depth T (T.parent x) < d := by
          rw [← hd]
          exact depth_parent_lt T hx_root
        exact ih (depth T (T.parent x)) hlt (T.parent x) rfl hx_par hu'

end AncestorHelpers

/-! ### Theorem 1: Disjointness and cardinality for anchored subtrees -/

theorem anchoredSubtree_disjoint {n : ℕ} (T : RootedTree n) (v : Fin n) (S : Finset (Fin n))
    (hS : IsAnchoredSubtree T v S) :
    v ∉ strictAncestors T v ∪ S.erase v ∧
    v ∉ boundary T S ∧
    Disjoint (strictAncestors T v ∪ S.erase v) (boundary T S) ∧
    (strictAncestors T v ∪ S.erase v).card = depth T v + (S.card - 1) := by
  have hv_not_left : v ∉ strictAncestors T v ∪ S.erase v := by
    rw [Finset.mem_union]
    rintro (h | h)
    · exact not_mem_strictAncestors_self T v h
    · exact Finset.notMem_erase v S h
  have hv_not_bd : v ∉ boundary T S := by
    simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    exact h.1 hS.1
  have hdisj_bd : Disjoint (strictAncestors T v ∪ S.erase v) (boundary T S) := by
    rw [Finset.disjoint_left]
    intro x hx hxb
    rw [Finset.mem_union] at hx
    rcases hx with hx_anc | hx_er
    · have hxv : IsStrictAncestor T x v := by
        simpa [strictAncestors] using hx_anc
      have hvx : IsStrictAncestor T v x := isStrictAncestor_of_mem_boundary T hS hxb
      exact isStrictAncestor_asymm T hxv hvx
    · simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hxb
      exact hxb.1 (Finset.mem_of_mem_erase hx_er)
  have hdisj_anc : Disjoint (strictAncestors T v) (S.erase v) := by
    rw [Finset.disjoint_left]
    intro x hx_anc hx_er
    have hxv : IsStrictAncestor T x v := by
      simpa [strictAncestors] using hx_anc
    have hne : x ≠ v := Finset.ne_of_mem_erase hx_er
    have hxS : x ∈ S := Finset.mem_of_mem_erase hx_er
    rcases isStrictAncestor_of_mem_anchoredSubtree T hS x hxS with rfl | hvx
    · exact hne rfl
    · exact isStrictAncestor_asymm T hxv hvx
  have hcard : (strictAncestors T v ∪ S.erase v).card = depth T v + (S.card - 1) := by
    rw [Finset.card_union_of_disjoint hdisj_anc, Finset.card_erase_of_mem hS.1]
    rfl
  exact ⟨hv_not_left, hv_not_bd, hdisj_bd, hcard⟩

/-! ### Theorem 2: Exact characterization of bonsai components -/

section BonsaiHelpers

variable {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n))

private lemma isRecord_iff_forall_mem (v : Fin n) :
    IsRecord T L v ↔ ∀ u ∈ strictAncestors T v, L u < L v := by
  simp only [IsRecord, strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma isRecord_root : IsRecord T L T.root := by
  rw [isRecord_iff_forall_mem, strictAncestors_root]
  intro u hu
  exact absurd hu (Finset.notMem_empty u)

private lemma cutParent_of_isRecord {v : Fin n} (hv : IsRecord T L v) :
    cutParent T L v = v := by
  simp [cutParent, hv]

private lemma cutParent_of_not_isRecord {v : Fin n} (hv : ¬ IsRecord T L v) :
    cutParent T L v = T.parent v := by
  simp [cutParent, hv]

private lemma cutParent_iterate_of_isRecord {v : Fin n} (hv : IsRecord T L v) (k : ℕ) :
    (cutParent T L)^[k] v = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, cutParent_of_isRecord T L hv]

private lemma isRecord_cutParent_iterate_of_depth_le :
    ∀ (d : ℕ) (w : Fin n), depth T w ≤ d → IsRecord T L ((cutParent T L)^[d] w) := by
  intro d
  induction d with
  | zero =>
    intro w hw
    have hempty : strictAncestors T w = ∅ := by
      rw [← Finset.card_eq_zero]
      exact Nat.eq_zero_of_le_zero hw
    rw [Function.iterate_zero_apply, isRecord_iff_forall_mem, hempty]
    intro u hu
    exact absurd hu (Finset.notMem_empty u)
  | succ d ih =>
    intro w hw
    by_cases hrec : IsRecord T L w
    · rw [cutParent_iterate_of_isRecord T L hrec]
      exact hrec
    · have hw_root : w ≠ T.root := fun hr => hrec (hr ▸ isRecord_root T L)
      have hpar_d : depth T (T.parent w) ≤ d := by
        have hlt := depth_parent_lt T hw_root
        omega
      rw [Function.iterate_succ_apply, cutParent_of_not_isRecord T L hrec]
      exact ih (T.parent w) hpar_d

private lemma isRecord_bonsaiRoot (w : Fin n) : IsRecord T L (bonsaiRoot T L w) := by
  unfold bonsaiRoot
  exact isRecord_cutParent_iterate_of_depth_le T L n w (Nat.le_of_lt (depth_lt_n T w))

private lemma bonsaiRoot_of_isRecord {v : Fin n} (hv : IsRecord T L v) :
    bonsaiRoot T L v = v :=
  cutParent_iterate_of_isRecord T L hv n

private lemma bonsaiRoot_of_not_isRecord {w : Fin n} (hw : ¬ IsRecord T L w) :
    bonsaiRoot T L w = bonsaiRoot T L (T.parent w) := by
  have hrec := isRecord_bonsaiRoot T L w
  have h1 : (cutParent T L)^[n + 1] w = bonsaiRoot T L w := by
    rw [Function.iterate_succ_apply']
    exact cutParent_of_isRecord T L hrec
  have h2 : (cutParent T L)^[n + 1] w = bonsaiRoot T L (T.parent w) := by
    rw [Function.iterate_succ_apply, cutParent_of_not_isRecord T L hw]
    rfl
  exact h1.symm.trans h2

end BonsaiHelpers

theorem bonsaiComponent_iff_anchored {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n))
    (v : Fin n) (S : Finset (Fin n)) :
    (IsRecord T L v ∧ bonsaiComponent T L v = S) ↔
      IsAnchoredSubtree T v S ∧
      (∀ a ∈ strictAncestors T v ∪ S.erase v, L a < L v) ∧
      (∀ b ∈ boundary T S, L v < L b) := by
  constructor
  · rintro ⟨hv, rfl⟩
    have hS : IsAnchoredSubtree T v (bonsaiComponent T L v) := by
      refine ⟨?_, ?_⟩
      · simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and]
        exact bonsaiRoot_of_isRecord T L hv
      · intro w hw
        simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        by_cases hwv : w = v
        · exact Or.inl hwv
        · right
          have hnotrec : ¬ IsRecord T L w := by
            intro hrec
            rw [bonsaiRoot_of_isRecord T L hrec] at hw
            exact hwv hw
          refine ⟨fun hr => hnotrec (hr ▸ isRecord_root T L), ?_⟩
          rw [← bonsaiRoot_of_not_isRecord T L hnotrec]
          exact hw
    have hless_er : ∀ w ∈ (bonsaiComponent T L v).erase v, L w < L v := by
      intro w
      induction hd : depth T w using Nat.strong_induction_on generalizing w with
      | _ d ih =>
        intro hw_er
        have hw_ne : w ≠ v := Finset.ne_of_mem_erase hw_er
        have hw_mem : w ∈ bonsaiComponent T L v := Finset.mem_of_mem_erase hw_er
        by_contra hnotlt
        have hgt : L v < L w := by
          have hle : L v ≤ L w := le_of_not_gt hnotlt
          exact lt_of_le_of_ne hle (fun heq => hw_ne (L.injective heq.symm))
        have hrec_w : IsRecord T L w := by
          rw [isRecord_iff_forall_mem]
          intro u hu
          have hu_sub := strictAncestors_subset_of_mem_anchoredSubtree T hS w hw_mem hu
          rw [Finset.mem_union] at hu_sub
          rcases hu_sub with hu_anc | hu_comp
          · have hlt_v : L u < L v := by
              rw [isRecord_iff_forall_mem] at hv
              exact hv u hu_anc
            exact lt_trans hlt_v hgt
          · by_cases huv : u = v
            · rwa [huv]
            · have hu_er : u ∈ (bonsaiComponent T L v).erase v := Finset.mem_erase.mpr ⟨huv, hu_comp⟩
              have hu_anc_w : IsStrictAncestor T u w := by
                simpa [strictAncestors] using hu
              have hlt_d : depth T u < d := by
                rw [← hd]
                exact depth_lt_of_isStrictAncestor T hu_anc_w
              exact lt_trans (ih (depth T u) hlt_d u rfl hu_er) hgt
        simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
        rw [bonsaiRoot_of_isRecord T L hrec_w] at hw_mem
        exact hw_ne hw_mem
    have hless : ∀ a ∈ strictAncestors T v ∪ (bonsaiComponent T L v).erase v, L a < L v := by
      intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha_anc | ha_er
      · rw [isRecord_iff_forall_mem] at hv
        exact hv a ha_anc
      · exact hless_er a ha_er
    have hgt_bd : ∀ b ∈ boundary T (bonsaiComponent T L v), L v < L b := by
      intro b hb
      have hv_anc_b : IsStrictAncestor T v b := isStrictAncestor_of_mem_boundary T hS hb
      simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      rcases hb with ⟨hb_not, _, hb_par⟩
      have hrec_b : IsRecord T L b := by
        by_contra hnotrec
        apply hb_not
        simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and] at hb_par ⊢
        rw [bonsaiRoot_of_not_isRecord T L hnotrec]
        exact hb_par
      exact hrec_b v hv_anc_b
    exact ⟨hS, hless, hgt_bd⟩
  · rintro ⟨hS, hless, hgt_bd⟩
    have hv : IsRecord T L v := by
      rw [isRecord_iff_forall_mem]
      intro u hu
      exact hless u (Finset.mem_union_left _ hu)
    refine ⟨hv, ?_⟩
    ext w
    simp only [bonsaiComponent, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · -- bonsaiRoot T L w = v → w ∈ S
      intro hw_root_eq
      by_contra hw_not
      revert hw_root_eq hw_not
      induction hd : depth T w using Nat.strong_induction_on generalizing w with
      | _ d ih =>
        intro hw_root_eq hw_not
        by_cases hrec : IsRecord T L w
        · rw [bonsaiRoot_of_isRecord T L hrec] at hw_root_eq
          subst hw_root_eq
          exact hw_not hS.1
        · have hw_ne_root : w ≠ T.root := fun hr => hrec (hr ▸ isRecord_root T L)
          rw [bonsaiRoot_of_not_isRecord T L hrec] at hw_root_eq
          by_cases hpar_mem : T.parent w ∈ S
          · have hbd : w ∈ boundary T S := by
              simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hw_not, hw_ne_root, hpar_mem⟩
            have hlt_w : L v < L w := hgt_bd w hbd
            apply hrec
            rw [isRecord_iff_forall_mem]
            intro u hu
            have hch := mem_children_parent T hw_ne_root
            rw [strictAncestors_child T hch, Finset.mem_insert] at hu
            have hu_in : u ∈ strictAncestors T v ∪ S := by
              rcases hu with rfl | hu'
              · exact Finset.mem_union_right _ hpar_mem
              · exact strictAncestors_subset_of_mem_anchoredSubtree T hS (T.parent w) hpar_mem hu'
            by_cases huv : u = v
            · rwa [huv]
            · have hu_in' : u ∈ strictAncestors T v ∪ S.erase v := by
                rw [Finset.mem_union] at hu_in ⊢
                rcases hu_in with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (Finset.mem_erase.mpr ⟨huv, h2⟩)
              exact lt_trans (hless u hu_in') hlt_w
          · have hlt_d : depth T (T.parent w) < d := by
              rw [← hd]
              exact depth_parent_lt T hw_ne_root
            exact ih (depth T (T.parent w)) hlt_d (T.parent w) rfl hw_root_eq hpar_mem
    · -- w ∈ S → bonsaiRoot T L w = v
      intro hw_mem
      revert hw_mem
      induction hd : depth T w using Nat.strong_induction_on generalizing w with
      | _ d ih =>
        intro hw_mem
        by_cases hwv : w = v
        · subst hwv
          exact bonsaiRoot_of_isRecord T L hv
        · have hanc : IsStrictAncestor T v w := by
            rcases isStrictAncestor_of_mem_anchoredSubtree T hS w hw_mem with rfl | h
            · exact absurd rfl hwv
            · exact h
          have hlt_v : L w < L v :=
            hless w (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwv, hw_mem⟩))
          have hnotrec : ¬ IsRecord T L w := by
            intro hrec
            exact lt_asymm hlt_v (hrec v hanc)
          rw [bonsaiRoot_of_not_isRecord T L hnotrec]
          rcases hS.2 w hw_mem with rfl | ⟨hw_root, hpar_mem⟩
          · exact absurd rfl hwv
          · have hlt_d : depth T (T.parent w) < d := by
              rw [← hd]
              exact depth_parent_lt T hw_root
            exact ih (depth T (T.parent w)) hlt_d (T.parent w) rfl hpar_mem

/-! ### Theorem 3: Product expansion of `P_node` as a sum over anchored subtrees -/

section SubtreeExpansion

variable {n : ℕ} (T : RootedTree n)

/-- The full subtree of `T` rooted at `u`: `u` together with all strict descendants of `u`. -/
private def subtree (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w = u ∨ IsStrictAncestor T u w)

private lemma mem_subtree {u w : Fin n} :
    w ∈ subtree T u ↔ w = u ∨ IsStrictAncestor T u w := by
  simp [subtree]

private lemma self_mem_subtree (u : Fin n) : u ∈ subtree T u :=
  mem_subtree T |>.mpr (Or.inl rfl)

private lemma anchoredSubtree_subset_subtree {u : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T u S) :
    S ⊆ subtree T u := by
  intro w hw
  rw [mem_subtree]
  exact isStrictAncestor_of_mem_anchoredSubtree T hS w hw

private lemma boundary_subset_subtree {u : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T u S) :
    boundary T S ⊆ subtree T u := by
  intro b hb
  rw [mem_subtree]
  exact Or.inr (isStrictAncestor_of_mem_boundary T hS hb)

private lemma not_mem_subtree_of_child {v c : Fin n} (hc : c ∈ children T v) :
    v ∉ subtree T c := by
  rw [mem_subtree]
  have hd := depth_child T hc
  rintro (rfl | hanc)
  · omega
  · have hlt := depth_lt_of_isStrictAncestor T hanc
    omega

private lemma parent_mem_subtree_of_mem_subtree_ne {u w : Fin n}
    (hw : w ∈ subtree T u) (hne : w ≠ u) :
    w ≠ T.root ∧ T.parent w ∈ subtree T u := by
  rw [mem_subtree] at hw ⊢
  rcases hw with rfl | hanc
  · exact absurd rfl hne
  · have hw_root := ne_root_of_isStrictAncestor T hanc
    refine ⟨hw_root, ?_⟩
    have hu_mem : u ∈ strictAncestors T w := by
      simpa [strictAncestors] using hanc
    rw [strictAncestors_child T (mem_children_parent T hw_root), Finset.mem_insert] at hu_mem
    rcases hu_mem with rfl | hu'
    · exact Or.inl rfl
    · exact Or.inr (by simpa [strictAncestors] using hu')

private lemma mem_subtree_of_parent_mem_subtree {u w : Fin n}
    (hw_root : w ≠ T.root) (hpar : T.parent w ∈ subtree T u) :
    w ∈ subtree T u := by
  rw [mem_subtree] at hpar ⊢
  right
  have hstep := isStrictAncestor_parent T hw_root
  rcases hpar with heq | hanc
  · rwa [← heq]
  · exact hanc.trans T hstep

private lemma mem_subtree_child_unique {v c₁ c₂ w : Fin n}
    (hc₁ : c₁ ∈ children T v) (hc₂ : c₂ ∈ children T v)
    (hw₁ : w ∈ subtree T c₁) (hw₂ : w ∈ subtree T c₂) :
    c₁ = c₂ := by
  have haux : ∀ (d : ℕ) (w : Fin n), depth T w = d →
      w ∈ subtree T c₁ → w ∈ subtree T c₂ → c₁ = c₂ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w hd hw₁ hw₂
      have hd₁ := depth_child T hc₁
      have hd₂ := depth_child T hc₂
      by_cases h1 : w = c₁
      · subst h1
        rw [mem_subtree] at hw₂
        rcases hw₂ with rfl | hanc
        · rfl
        · have := depth_lt_of_isStrictAncestor T hanc
          omega
      · by_cases h2 : w = c₂
        · subst h2
          rw [mem_subtree] at hw₁
          rcases hw₁ with rfl | hanc
          · rfl
          · have := depth_lt_of_isStrictAncestor T hanc
            omega
        · obtain ⟨hw_root, hpar₁⟩ := parent_mem_subtree_of_mem_subtree_ne T hw₁ h1
          obtain ⟨_, hpar₂⟩ := parent_mem_subtree_of_mem_subtree_ne T hw₂ h2
          have hlt : depth T (T.parent w) < d := by
            rw [← hd]
            exact depth_parent_lt T hw_root
          exact ih (depth T (T.parent w)) hlt (T.parent w) rfl hpar₁ hpar₂
  exact haux (depth T w) w rfl hw₁ hw₂

private lemma disjoint_subtree_of_children {v c₁ c₂ : Fin n}
    (hc₁ : c₁ ∈ children T v) (hc₂ : c₂ ∈ children T v) (hne : c₁ ≠ c₂) :
    Disjoint (subtree T c₁) (subtree T c₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  exact hne (mem_subtree_child_unique T hc₁ hc₂ hw₁ hw₂)

private lemma exists_child_of_isStrictAncestor {v w : Fin n}
    (h : IsStrictAncestor T v w) :
    ∃ c ∈ children T v, w ∈ subtree T c := by
  have haux : ∀ (d : ℕ) (w : Fin n), depth T w = d → IsStrictAncestor T v w →
      ∃ c ∈ children T v, w ∈ subtree T c := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w hd h
      have hw_root := ne_root_of_isStrictAncestor T h
      have hv_mem : v ∈ strictAncestors T w := by
        simpa [strictAncestors] using h
      rw [strictAncestors_child T (mem_children_parent T hw_root), Finset.mem_insert] at hv_mem
      rcases hv_mem with hv_eq | hv'
      · refine ⟨w, ?_, self_mem_subtree T w⟩
        simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hw_root, hv_eq.symm⟩
      · have hv_anc : IsStrictAncestor T v (T.parent w) := by
          simpa [strictAncestors] using hv'
        have hlt : depth T (T.parent w) < d := by
          rw [← hd]
          exact depth_parent_lt T hw_root
        obtain ⟨c, hc, hpar_mem⟩ := ih (depth T (T.parent w)) hlt (T.parent w) rfl hv_anc
        exact ⟨c, hc, mem_subtree_of_parent_mem_subtree T hw_root hpar_mem⟩
  exact haux (depth T w) w rfl h

private lemma disjoint_of_not_mem_anchored {v c : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) (hc : c ∈ children T v) (hc_not : c ∉ S) :
    Disjoint S (subtree T c) := by
  rw [Finset.disjoint_left]
  have haux : ∀ (d : ℕ) (w : Fin n), depth T w = d → w ∈ S → w ∉ subtree T c := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w hd hw hw_sub
      have hw_ne_c : w ≠ c := fun h => hc_not (h ▸ hw)
      have hw_ne_v : w ≠ v := fun h => not_mem_subtree_of_child T hc (h ▸ hw_sub)
      obtain ⟨hw_root, hpar_sub⟩ := parent_mem_subtree_of_mem_subtree_ne T hw_sub hw_ne_c
      rcases hS.2 w hw with rfl | ⟨_, hpar_S⟩
      · exact hw_ne_v rfl
      · have hlt : depth T (T.parent w) < d := by
          rw [← hd]
          exact depth_parent_lt T hw_root
        exact ih (depth T (T.parent w)) hlt (T.parent w) rfl hpar_S hpar_sub
  intro w hw
  exact haux (depth T w) w rfl hw

/-- Union of subtrees rooted at a subset `C` of children of `v`. -/
private def subtreesOf (C : Finset (Fin n)) : Finset (Fin n) :=
  C.biUnion (subtree T)

/-- `v`-anchored subtrees whose vertices outside `{v}` all lie in `subtreesOf T C`. -/
private def anchoredIn (v : Fin n) (C : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (anchoredSubtrees T v).filter (fun S => S ⊆ insert v (subtreesOf T C))

/-- Boundary vertices of `S` lying inside `subtreesOf T C`. -/
private def boundaryIn (C : Finset (Fin n)) (S : Finset (Fin n)) : Finset (Fin n) :=
  (boundary T S).filter (fun b => b ∈ subtreesOf T C)

private lemma disjoint_insert_subtreesOf_subtree {v c : Fin n} {C : Finset (Fin n)}
    (hc : c ∈ children T v) (hC : C ⊆ children T v) (hc_not : c ∉ C) :
    Disjoint (insert v (subtreesOf T C)) (subtree T c) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  rw [Finset.mem_insert] at hw₁
  rcases hw₁ with rfl | hw_bi
  · exact not_mem_subtree_of_child T hc hw₂
  · rw [subtreesOf, Finset.mem_biUnion] at hw_bi
    rcases hw_bi with ⟨d, hdC, hwd⟩
    have hne : d ≠ c := fun h => hc_not (h ▸ hdC)
    exact Finset.disjoint_left.mp (disjoint_subtree_of_children T (hC hdC) hc hne) hwd hw₂

private lemma anchoredIn_empty (v : Fin n) : anchoredIn T v ∅ = {{v}} := by
  ext S
  simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  simp only [subtreesOf, Finset.biUnion_empty]
  constructor
  · rintro ⟨hS, hsub⟩
    ext w
    simp only [Finset.mem_singleton]
    constructor
    · intro hw
      simpa using hsub hw
    · rintro rfl
      exact hS.1
  · rintro rfl
    refine ⟨⟨Finset.mem_singleton_self v, ?_⟩, Finset.Subset.refl _⟩
    intro w hw
    exact Or.inl (Finset.mem_singleton.mp hw)

private lemma boundaryIn_empty (S : Finset (Fin n)) : boundaryIn T ∅ S = ∅ := by
  simp [boundaryIn, subtreesOf]

private lemma anchoredIn_children (v : Fin n) :
    anchoredIn T v (children T v) = anchoredSubtrees T v := by
  ext S
  simp only [anchoredIn, Finset.mem_filter, and_iff_left_iff_imp]
  intro hS w hw
  simp only [anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  rw [Finset.mem_insert]
  rcases isStrictAncestor_of_mem_anchoredSubtree T hS w hw with rfl | hanc
  · exact Or.inl rfl
  · right
    rw [subtreesOf, Finset.mem_biUnion]
    exact exists_child_of_isStrictAncestor T hanc

private lemma boundaryIn_children {v : Fin n} {S : Finset (Fin n)}
    (hS : IsAnchoredSubtree T v S) :
    boundaryIn T (children T v) S = boundary T S := by
  ext b
  simp only [boundaryIn, Finset.mem_filter, and_iff_left_iff_imp]
  intro hb
  rw [subtreesOf, Finset.mem_biUnion]
  exact exists_child_of_isStrictAncestor T (isStrictAncestor_of_mem_boundary T hS hb)

private lemma anchoredIn_insert_filter_not_mem {v c : Fin n} {C : Finset (Fin n)}
    (hc : c ∈ children T v) (hC : C ⊆ children T v) (hc_not : c ∉ C) :
    (anchoredIn T v (insert c C)).filter (fun S => c ∉ S) = anchoredIn T v C := by
  have hdisj := disjoint_insert_subtreesOf_subtree T hc hC hc_not
  ext S
  simp only [anchoredIn, Finset.mem_filter]
  constructor
  · rintro ⟨⟨hS, hsub⟩, hc_not_S⟩
    refine ⟨hS, ?_⟩
    simp only [anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    have hdisj_S := disjoint_of_not_mem_anchored T hS hc hc_not_S
    intro w hw
    have hw' := hsub hw
    simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_insert, Finset.mem_union] at hw' ⊢
    rcases hw' with rfl | hwc | hwC
    · exact Or.inl rfl
    · exact absurd hwc (Finset.disjoint_left.mp hdisj_S hw)
    · exact Or.inr hwC
  · rintro ⟨hS, hsub⟩
    refine ⟨⟨hS, ?_⟩, ?_⟩
    · intro w hw
      have hw' := hsub hw
      simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_insert, Finset.mem_union] at hw' ⊢
      rcases hw' with rfl | hwC
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hwC)
    · intro hcS
      exact Finset.disjoint_left.mp hdisj (hsub hcS) (self_mem_subtree T c)

private lemma boundaryIn_insert_of_mem_anchoredIn {v c : Fin n} {C : Finset (Fin n)}
    {S₁ : Finset (Fin n)} (hc : c ∈ children T v) (hC : C ⊆ children T v) (hc_not : c ∉ C)
    (hS₁ : S₁ ∈ anchoredIn T v C) :
    boundaryIn T (insert c C) S₁ = insert c (boundaryIn T C S₁) ∧ c ∉ boundaryIn T C S₁ := by
  have hdisj := disjoint_insert_subtreesOf_subtree T hc hC hc_not
  simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁
  rcases hS₁ with ⟨hS₁_anc, hS₁_sub⟩
  have hc_not_S₁ : c ∉ S₁ := fun h =>
    Finset.disjoint_left.mp hdisj (hS₁_sub h) (self_mem_subtree T c)
  have hc_not_bd : c ∉ boundaryIn T C S₁ := by
    simp only [boundaryIn, Finset.mem_filter]
    intro h
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem h.2) (self_mem_subtree T c)
  refine ⟨?_, hc_not_bd⟩
  ext b
  simp only [Finset.mem_insert, boundaryIn, Finset.mem_filter]
  simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_union]
  constructor
  · rintro ⟨hb_bd, hbc | hbC⟩
    · by_cases heq : b = c
      · exact Or.inl heq
      · exfalso
        obtain ⟨_, hpar_sub⟩ := parent_mem_subtree_of_mem_subtree_ne T hbc heq
        simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and] at hb_bd
        exact Finset.disjoint_left.mp hdisj (hS₁_sub hb_bd.2.2) hpar_sub
    · exact Or.inr ⟨hb_bd, hbC⟩
  · rintro (hb_eq | ⟨hb_bd, hbC⟩)
    · rw [hb_eq]
      refine ⟨?_, Or.inl (self_mem_subtree T c)⟩
      simp only [boundary, Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      exact ⟨hc_not_S₁, hc.1, hc.2.symm ▸ hS₁_anc.1⟩
    · exact ⟨hb_bd, Or.inr hbC⟩

private lemma boundaryIn_insert_union {v c : Fin n} {C : Finset (Fin n)}
    {S₁ S_c : Finset (Fin n)} (hc : c ∈ children T v) (hC : C ⊆ children T v) (hc_not : c ∉ C)
    (hS₁ : S₁ ∈ anchoredIn T v C) (hSc : S_c ∈ anchoredSubtrees T c) :
    boundaryIn T (insert c C) (S₁ ∪ S_c) = boundaryIn T C S₁ ∪ boundary T S_c ∧
    Disjoint (boundaryIn T C S₁) (boundary T S_c) := by
  have hdisj := disjoint_insert_subtreesOf_subtree T hc hC hc_not
  simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hSc
  rcases hS₁ with ⟨hS₁_anc, hS₁_sub⟩
  have hSc_sub : S_c ⊆ subtree T c := anchoredSubtree_subset_subtree T hSc
  have hbd_c_sub : boundary T S_c ⊆ subtree T c := boundary_subset_subtree T hSc
  have hdisj_bd : Disjoint (boundaryIn T C S₁) (boundary T S_c) := by
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    simp only [boundaryIn, Finset.mem_filter] at hb₁
    exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hb₁.2) (hbd_c_sub hb₂)
  refine ⟨?_, hdisj_bd⟩
  ext b
  simp only [Finset.mem_union, boundaryIn, boundary, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_union, not_or]
  constructor
  · rintro ⟨⟨⟨hb₁, hb₂⟩, hb_root, hpar₁ | hpar₂⟩, hbc | hbC⟩
    · -- b ∈ subtree T c and T.parent b ∈ S₁: impossible since b ≠ c
      have hb_ne_c : b ≠ c := fun h => hb₂ (h ▸ hSc.1)
      obtain ⟨_, hpar_sub⟩ := parent_mem_subtree_of_mem_subtree_ne T hbc hb_ne_c
      exact absurd hpar_sub (Finset.disjoint_left.mp hdisj (hS₁_sub hpar₁))
    · exact Or.inl ⟨⟨hb₁, hb_root, hpar₁⟩, hbC⟩
    · exact Or.inr ⟨hb₂, hb_root, hpar₂⟩
    · -- b ∈ subtreesOf T C and T.parent b ∈ S_c: impossible since then b ∈ subtree T c
      have hb_in_c : b ∈ subtree T c :=
        mem_subtree_of_parent_mem_subtree T hb_root (hSc_sub hpar₂)
      exact absurd hb_in_c (Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hbC))
  · rintro (⟨⟨hb₁, hb_root, hpar₁⟩, hbC⟩ | ⟨hb₂, hb_root, hpar₂⟩)
    · have hb₂ : b ∉ S_c := fun h =>
        Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hbC) (hSc_sub h)
      exact ⟨⟨⟨hb₁, hb₂⟩, hb_root, Or.inl hpar₁⟩, Or.inr hbC⟩
    · have hb_in_c : b ∈ subtree T c :=
        mem_subtree_of_parent_mem_subtree T hb_root (hSc_sub hpar₂)
      have hb₁ : b ∉ S₁ := fun h =>
        Finset.disjoint_left.mp hdisj (hS₁_sub h) hb_in_c
      exact ⟨⟨⟨hb₁, hb₂⟩, hb_root, Or.inr hpar₂⟩, Or.inl hb_in_c⟩

private lemma P_node_prod_children_subset {v : Fin n}
    (hchild : ∀ c ∈ children T v,
      zVar * ∏ d ∈ children T c, P_node T d =
        ∑ S ∈ anchoredSubtrees T c,
          zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundary T S).card) :
    ∀ C : Finset (Fin n), C ⊆ children T v →
      zVar * ∏ c ∈ C, P_node T c =
        ∑ S ∈ anchoredIn T v C,
          zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundaryIn T C S).card := by
  intro C
  induction C using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.prod_empty, mul_one, anchoredIn_empty, Finset.sum_singleton, boundaryIn_empty]
    simp
  | @insert c C hc_not ih =>
    intro hsub
    have hc : c ∈ children T v := hsub (Finset.mem_insert_self c C)
    have hC : C ⊆ children T v := fun d hd => hsub (Finset.mem_insert_of_mem hd)
    have hdisj := disjoint_insert_subtreesOf_subtree T hc hC hc_not
    have hPc : P_node T c =
        (1 - pVar) +
          ∑ S_c ∈ anchoredSubtrees T c,
            zVar ^ S_c.card * pVar ^ S_c.card * (1 - pVar) ^ (boundary T S_c).card := by
      rw [P_node_eq T c]
      have hx : xVar * ∏ d ∈ children T c, P_node T d =
          pVar * (zVar * ∏ d ∈ children T c, P_node T d) := by
        simp only [xVar]
        ring
      have hy : yVar = 1 - pVar := rfl
      rw [hy, hx, hchild c hc, Finset.mul_sum]
      refine congrArg ((1 - pVar) + ·) ?_
      refine Finset.sum_congr rfl fun S_c hSc => ?_
      simp only [anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hSc
      have hpos : 1 ≤ S_c.card := Finset.one_le_card.mpr ⟨c, hSc.1⟩
      have hpow : pVar * pVar ^ (S_c.card - 1) = pVar ^ S_c.card := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      calc
        pVar * (zVar ^ S_c.card * pVar ^ (S_c.card - 1) * (1 - pVar) ^ (boundary T S_c).card)
            = zVar ^ S_c.card * (pVar * pVar ^ (S_c.card - 1)) *
                (1 - pVar) ^ (boundary T S_c).card := by ring
        _ = zVar ^ S_c.card * pVar ^ S_c.card * (1 - pVar) ^ (boundary T S_c).card := by
            rw [hpow]
    have hLHS :
        zVar * ∏ d ∈ insert c C, P_node T d =
          (∑ S₁ ∈ anchoredIn T v C,
            zVar ^ S₁.card * pVar ^ (S₁.card - 1) * (1 - pVar) ^ (boundaryIn T C S₁).card) *
          P_node T c := by
      calc
        zVar * ∏ d ∈ insert c C, P_node T d
            = zVar * (P_node T c * ∏ d ∈ C, P_node T d) := by rw [Finset.prod_insert hc_not]
        _ = (zVar * ∏ d ∈ C, P_node T d) * P_node T c := by ring
        _ = (∑ S₁ ∈ anchoredIn T v C,
              zVar ^ S₁.card * pVar ^ (S₁.card - 1) * (1 - pVar) ^ (boundaryIn T C S₁).card) *
            P_node T c := by rw [ih hC]
    rw [hLHS, hPc, mul_add]
    -- Split RHS by whether c ∈ S
    have hsplit :
        ∑ S ∈ anchoredIn T v (insert c C),
          zVar ^ S.card * pVar ^ (S.card - 1) *
            (1 - pVar) ^ (boundaryIn T (insert c C) S).card =
        (∑ S ∈ (anchoredIn T v (insert c C)).filter (fun S => c ∉ S),
          zVar ^ S.card * pVar ^ (S.card - 1) *
            (1 - pVar) ^ (boundaryIn T (insert c C) S).card) +
        (∑ S ∈ (anchoredIn T v (insert c C)).filter (fun S => c ∈ S),
          zVar ^ S.card * pVar ^ (S.card - 1) *
            (1 - pVar) ^ (boundaryIn T (insert c C) S).card) := by
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not (anchoredIn T v (insert c C))
        (fun S => c ∈ S)
        (fun S => zVar ^ S.card * pVar ^ (S.card - 1) *
          (1 - pVar) ^ (boundaryIn T (insert c C) S).card)).symm
    rw [hsplit]
    refine congrArg₂ (· + ·) ?_ ?_
    · -- Part A: c ∉ S
      rw [Finset.sum_mul, anchoredIn_insert_filter_not_mem T hc hC hc_not]
      refine Finset.sum_congr rfl fun S₁ hS₁ => ?_
      obtain ⟨hbd_eq, hc_not_bd⟩ := boundaryIn_insert_of_mem_anchoredIn T hc hC hc_not hS₁
      rw [hbd_eq, Finset.card_insert_of_notMem hc_not_bd, pow_succ]
      ring
    · -- Part B: c ∈ S
      rw [Finset.sum_mul]
      have hprod :
          (∑ S₁ ∈ anchoredIn T v C,
            (zVar ^ S₁.card * pVar ^ (S₁.card - 1) * (1 - pVar) ^ (boundaryIn T C S₁).card) *
              ∑ S_c ∈ anchoredSubtrees T c,
                zVar ^ S_c.card * pVar ^ S_c.card * (1 - pVar) ^ (boundary T S_c).card) =
          ∑ p ∈ anchoredIn T v C ×ˢ anchoredSubtrees T c,
            (zVar ^ p.1.card * pVar ^ (p.1.card - 1) * (1 - pVar) ^ (boundaryIn T C p.1).card) *
              (zVar ^ p.2.card * pVar ^ p.2.card * (1 - pVar) ^ (boundary T p.2).card) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun S₁ _ => ?_
        rw [Finset.mul_sum]
      rw [hprod]
      refine Finset.sum_nbij' (fun p => p.1 ∪ p.2)
        (fun S => (S \ subtree T c, S ∩ subtree T c)) ?_ ?_ ?_ ?_ ?_
      · -- Maps domain into codomain
        rintro ⟨S₁, S_c⟩ hp
        rw [Finset.mem_product] at hp
        rcases hp with ⟨hS₁, hSc⟩
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hSc ⊢
        rcases hS₁ with ⟨hS₁_anc, hS₁_sub⟩
        have hSc_sub := anchoredSubtree_subset_subtree T hSc
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.mem_union_right _ hSc.1⟩
        · exact Finset.mem_union_left _ hS₁_anc.1
        · intro w hw
          rw [Finset.mem_union] at hw
          rcases hw with hw₁ | hw₂
          · rcases hS₁_anc.2 w hw₁ with rfl | ⟨hw_root, hpar⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hw_root, Finset.mem_union_left _ hpar⟩
          · rcases hSc.2 w hw₂ with rfl | ⟨hw_root, hpar⟩
            · right
              simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
              exact ⟨hc.1, hc.2.symm ▸ Finset.mem_union_left _ hS₁_anc.1⟩
            · exact Or.inr ⟨hw_root, Finset.mem_union_right _ hpar⟩
        · intro w hw
          rw [Finset.mem_union] at hw
          simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_insert, Finset.mem_union]
          rcases hw with hw₁ | hw₂
          · have hw₁' := hS₁_sub hw₁
            rw [Finset.mem_insert] at hw₁'
            rcases hw₁' with rfl | hwC
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hwC)
          · exact Or.inr (Or.inl (hSc_sub hw₂))
      · -- Maps codomain into domain
        intro S hS
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        rcases hS with ⟨⟨hS_anc, hS_sub⟩, hcS⟩
        rw [Finset.mem_product]
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩
        · exact Finset.mem_sdiff.mpr ⟨hS_anc.1, not_mem_subtree_of_child T hc⟩
        · intro w hw
          rw [Finset.mem_sdiff] at hw
          rcases hS_anc.2 w hw.1 with rfl | ⟨hw_root, hpar⟩
          · exact Or.inl rfl
          · right
            refine ⟨hw_root, Finset.mem_sdiff.mpr ⟨hpar, ?_⟩⟩
            intro hpar_sub
            exact hw.2 (mem_subtree_of_parent_mem_subtree T hw_root hpar_sub)
        · intro w hw
          rw [Finset.mem_sdiff] at hw
          have hw' := hS_sub hw.1
          simp only [subtreesOf, Finset.biUnion_insert, Finset.mem_insert, Finset.mem_union] at hw' ⊢
          rcases hw' with rfl | hwc | hwC
          · exact Or.inl rfl
          · exact absurd hwc hw.2
          · exact Or.inr hwC
        · exact Finset.mem_inter.mpr ⟨hcS, self_mem_subtree T c⟩
        · intro w hw
          rw [Finset.mem_inter] at hw
          by_cases hwc : w = c
          · exact Or.inl hwc
          · right
            obtain ⟨hw_root, hpar_sub⟩ := parent_mem_subtree_of_mem_subtree_ne T hw.2 hwc
            have hw_ne_v : w ≠ v := fun h => not_mem_subtree_of_child T hc (h ▸ hw.2)
            rcases hS_anc.2 w hw.1 with rfl | ⟨_, hpar_S⟩
            · exact absurd rfl hw_ne_v
            · exact ⟨hw_root, Finset.mem_inter.mpr ⟨hpar_S, hpar_sub⟩⟩
      · -- left_inv
        rintro ⟨S₁, S_c⟩ hp
        rw [Finset.mem_product] at hp
        rcases hp with ⟨hS₁, hSc⟩
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hSc
        have hSc_sub := anchoredSubtree_subset_subtree T hSc
        have hdisj₁ : Disjoint S₁ (subtree T c) :=
          Finset.disjoint_of_subset_left hS₁.2 hdisj
        ext w <;> simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union]
        · constructor
          · rintro ⟨h1 | h2, hnot⟩
            · exact h1
            · exact absurd (hSc_sub h2) hnot
          · intro h1
            exact ⟨Or.inl h1, Finset.disjoint_left.mp hdisj₁ h1⟩
        · constructor
          · rintro ⟨h1 | h2, hsub_c⟩
            · exact absurd hsub_c (Finset.disjoint_left.mp hdisj₁ h1)
            · exact h2
          · intro h2
            exact ⟨Or.inr h2, hSc_sub h2⟩
      · -- right_inv
        intro S _
        exact Finset.sdiff_union_inter S (subtree T c)
      · -- Term equality
        rintro ⟨S₁, S_c⟩ hp
        rw [Finset.mem_product] at hp
        rcases hp with ⟨hS₁, hSc⟩
        obtain ⟨hbd_eq, hbd_disj⟩ := boundaryIn_insert_union T hc hC hc_not hS₁ hSc
        simp only [anchoredIn, anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hSc
        have hSc_sub := anchoredSubtree_subset_subtree T hSc
        have hS_disj : Disjoint S₁ S_c :=
          hdisj.mono hS₁.2 hSc_sub
        have hcard_union : (S₁ ∪ S_c).card = S₁.card + S_c.card :=
          Finset.card_union_of_disjoint hS_disj
        have hpos₁ : 1 ≤ S₁.card := Finset.one_le_card.mpr ⟨v, hS₁.1.1⟩
        have hcard_sub : S₁.card + S_c.card - 1 = (S₁.card - 1) + S_c.card := by omega
        rw [hbd_eq, Finset.card_union_of_disjoint hbd_disj, hcard_union, hcard_sub,
          pow_add, pow_add, pow_add]
        ring

private lemma P_node_eq_sum_anchored_aux {n : ℕ} (T : RootedTree n) :
    ∀ (k : ℕ) (v : Fin n), n - depth T v ≤ k →
      zVar * ∏ c ∈ children T v, P_node T c =
        ∑ S ∈ anchoredSubtrees T v,
          zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundary T S).card := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have := depth_lt_n T v
    omega
  | succ k ih =>
    intro v hv
    have hchild : ∀ c ∈ children T v,
        zVar * ∏ d ∈ children T c, P_node T d =
          ∑ S ∈ anchoredSubtrees T c,
            zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundary T S).card := by
      intro c hc
      have hlt := depth_sub_child_lt T hc
      exact ih c (by omega)
    have hmain := P_node_prod_children_subset T hchild (children T v) (Finset.Subset.refl _)
    rw [hmain, anchoredIn_children T v]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [anchoredSubtrees, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    rw [boundaryIn_children T hS]

end SubtreeExpansion

theorem P_node_eq_sum_anchored {n : ℕ} (T : RootedTree n) (v : Fin n) :
    zVar * ∏ c ∈ children T v, P_node T c =
      ∑ S ∈ anchoredSubtrees T v,
        zVar ^ S.card * pVar ^ (S.card - 1) * (1 - pVar) ^ (boundary T S).card :=
  P_node_eq_sum_anchored_aux T n v (Nat.sub_le _ _)

end Bonsai69
