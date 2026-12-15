module

public import Bonsai69.Spec
public import Bonsai69.Poly

@[expose] public section

/-!
# Node-level polynomials and ancestor structure on `RootedTree n`

Defines `strictAncestors`, `depth`, `children`, `P_node`, `D'_node`, `IsAnchoredSubtree`,
and `boundary` directly on `RootedTree n`, and proves invariance of `P_node` under `RootedIso`.
-/

namespace Bonsai69

open scoped BigOperators

section BasicTree

variable {n : ℕ} (T : RootedTree n)

/-- Iterating `T.parent` past `n` stays at `T.root`. -/
lemma parent_iterate_root (k : ℕ) : T.parent^[k] T.root = T.root := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, T.parent_root]

/-- Once `T.parent^[k] v = T.root`, all larger iterates equal `T.root`. -/
lemma parent_iterate_eq_root_of_le {v : Fin n} {k m : ℕ} (hkm : k ≤ m)
    (hk : T.parent^[k] v = T.root) : T.parent^[m] v = T.root := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [add_comm, Function.iterate_add_apply, hk, parent_iterate_root]

/-- No non-root vertex can lie in a cycle under `T.parent`. -/
lemma parent_iterate_ne_self {v : Fin n} (hv : v ≠ T.root) {k : ℕ} (hk : 0 < k) :
    T.parent^[k] v ≠ v := by
  intro hfix
  have hmul : ∀ m : ℕ, T.parent^[m * k] v = v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih, hfix]
  have hge : n ≤ n * k := Nat.le_mul_of_pos_right n hk
  have h1 := parent_iterate_eq_root_of_le T hge (T.reaches_root v)
  rw [hmul n] at h1
  exact hv h1

/-- If `T.parent v = v`, then `v = T.root`. -/
lemma eq_root_of_parent_eq_self {v : Fin n} (h : T.parent v = v) : v = T.root := by
  by_contra hv
  exact parent_iterate_ne_self T hv Nat.one_pos (by simpa using h)

/-- Any iterate `T.parent^[k] v` equals `T.parent^[min k n] v`. -/
lemma parent_iterate_min (v : Fin n) (k : ℕ) :
    T.parent^[k] v = T.parent^[min k n] v := by
  by_cases h : k ≤ n
  · simp [Nat.min_eq_left h]
  · have hle : n ≤ k := Nat.le_of_not_ge h
    rw [Nat.min_eq_right hle, parent_iterate_eq_root_of_le T hle (T.reaches_root v),
      T.reaches_root v]

/-- Equivalent characterization of `IsStrictAncestor` without the `k ≤ n` cap. -/
lemma isStrictAncestor_iff_exists {u v : Fin n} :
    IsStrictAncestor T u v ↔ u ≠ v ∧ ∃ k : ℕ, T.parent^[k] v = u := by
  constructor
  · rintro ⟨hne, k, -, hk⟩
    exact ⟨hne, k, hk⟩
  · rintro ⟨hne, k, hk⟩
    refine ⟨hne, min k n, Nat.min_le_right k n, ?_⟩
    rw [← parent_iterate_min T v k, hk]

/-- Transitivity of `IsStrictAncestor`. -/
lemma IsStrictAncestor.trans {u v w : Fin n}
    (h1 : IsStrictAncestor T u v) (h2 : IsStrictAncestor T v w) :
    IsStrictAncestor T u w := by
  rw [isStrictAncestor_iff_exists] at h1 h2 ⊢
  rcases h1 with ⟨hne1, k1, hk1⟩
  rcases h2 with ⟨hne2, k2, hk2⟩
  have hk1_pos : 0 < k1 := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; exact hne1 hk1.symm
  have hk2_pos : 0 < k2 := by
    by_contra h0; simp only [Nat.not_lt, Nat.le_zero] at h0; subst h0; exact hne2 hk2.symm
  have hw_ne_root : w ≠ T.root := by
    intro hr; subst hr; rw [parent_iterate_root] at hk2; exact hne2 hk2.symm
  refine ⟨?_, k1 + k2, ?_⟩
  · intro heq; subst heq
    have hcyc : T.parent^[k1 + k2] u = u := by
      rw [Function.iterate_add_apply, hk2, hk1]
    exact parent_iterate_ne_self T hw_ne_root (by omega) hcyc
  · rw [Function.iterate_add_apply, hk2, hk1]

/-- Finite set of strict ancestors of `v`. -/
def strictAncestors (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun u => IsStrictAncestor T u v)

/-- Depth of `v` (number of strict ancestors; 0 at the root). -/
def depth (v : Fin n) : ℕ := (strictAncestors T v).card

/-- Children of `v` in `T`. -/
def children (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun c => c ≠ T.root ∧ T.parent c = v)

lemma not_mem_strictAncestors_self (v : Fin n) : v ∉ strictAncestors T v := by
  intro h
  rw [strictAncestors, Finset.mem_filter] at h
  exact h.2.1 rfl

lemma depth_lt_n (v : Fin n) : depth T v < n := by
  have hsub : strictAncestors T v ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, ?_⟩
    intro heq
    have : v ∈ strictAncestors T v := by rw [heq]; exact Finset.mem_univ v
    exact not_mem_strictAncestors_self T v this
  simpa [depth] using Finset.card_lt_card hsub

lemma strictAncestors_root : strictAncestors T T.root = ∅ := by
  ext u
  simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  rw [isStrictAncestor_iff_exists]
  rintro ⟨hne, k, hk⟩
  rw [parent_iterate_root] at hk
  exact hne hk.symm

lemma strictAncestors_child {v c : Fin n} (hc : c ∈ children T v) :
    strictAncestors T c = insert v (strictAncestors T v) := by
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases hc with ⟨hc_root, hc_par⟩
  have hvc : v ≠ c := by
    intro h; subst h; exact hc_root (eq_root_of_parent_eq_self T hc_par)
  ext u
  simp only [strictAncestors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  rw [isStrictAncestor_iff_exists, isStrictAncestor_iff_exists]
  constructor
  · rintro ⟨huc, k, hk⟩
    cases k with
    | zero => exact absurd hk.symm huc
    | succ k =>
      rw [Function.iterate_succ_apply, hc_par] at hk
      by_cases huv : u = v
      · exact Or.inl huv
      · exact Or.inr ⟨huv, k, hk⟩
  · rintro (rfl | ⟨huv, k, hk⟩)
    · exact ⟨hvc, 1, by simpa using hc_par⟩
    · refine ⟨?_, k + 1, ?_⟩
      · intro huc; subst huc
        have hcyc : T.parent^[k + 1] u = u := by
          rw [Function.iterate_succ_apply, hc_par, hk]
        exact parent_iterate_ne_self T hc_root (Nat.succ_pos k) hcyc
      · rw [Function.iterate_succ_apply, hc_par, hk]

lemma depth_child {v c : Fin n} (hc : c ∈ children T v) :
    depth T c = depth T v + 1 := by
  unfold depth
  rw [strictAncestors_child T hc, Finset.card_insert_of_notMem (not_mem_strictAncestors_self T v)]

lemma depth_sub_child_lt {v c : Fin n} (hc : c ∈ children T v) :
    n - depth T c < n - depth T v := by
  have h1 := depth_child T hc
  have h2 := depth_lt_n T c
  omega

/-- Root-percolation polynomial `P_node T v` at any node `v` of `T : RootedTree n`. -/
noncomputable def P_node (v : Fin n) : PZPoly :=
  yVar + xVar * ∏ c ∈ (children T v).attach, P_node c.1
termination_by n - depth T v
decreasing_by
  exact depth_sub_child_lt T c.2

lemma P_node_eq (v : Fin n) :
    P_node T v = yVar + xVar * ∏ c ∈ children T v, P_node T c := by
  rw [P_node]
  simp [Finset.prod_attach]

/-- Scaled record polynomial `D'_node T` directly on `RootedTree n`. -/
noncomputable def D'_node : PZPoly :=
  ∑ v : Fin n, pVar ^ depth T v * zVar * ∏ c ∈ children T v, P_node T c

/-- A subset `S` of vertices is a `v`-anchored subtree if `v ∈ S` and every other vertex in `S`
has its parent in `S` (and is not the root of `T`). -/
def IsAnchoredSubtree (v : Fin n) (S : Finset (Fin n)) : Prop :=
  v ∈ S ∧ ∀ w ∈ S, w = v ∨ (w ≠ T.root ∧ T.parent w ∈ S)

instance instDecidableIsAnchoredSubtree (v : Fin n) (S : Finset (Fin n)) :
    Decidable (IsAnchoredSubtree T v S) := by
  unfold IsAnchoredSubtree
  infer_instance

/-- The Finset of all `v`-anchored subtrees of `T`. -/
def anchoredSubtrees (v : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => IsAnchoredSubtree T v S)

/-- The boundary children of `S`: non-root vertices outside `S` whose parent is in `S`. -/
def boundary (S : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ∉ S ∧ w ≠ T.root ∧ T.parent w ∈ S)

end BasicTree

/-! ### Invariance of `P_node` under `RootedIso` -/

lemma P_node_iso_vertex {n : ℕ} {T₁ T₂ : RootedTree n} (φ : Equiv.Perm (Fin n))
    (hroot : φ T₁.root = T₂.root) (hpar : ∀ v, φ (T₁.parent v) = T₂.parent (φ v)) :
    ∀ k (v : Fin n), n - depth T₁ v ≤ k → P_node T₁ v = P_node T₂ (φ v) := by
  intro k
  induction k with
  | zero =>
    intro v hv
    have := depth_lt_n T₁ v
    omega
  | succ k ih =>
    intro v hv
    rw [P_node_eq, P_node_eq]
    congr 2
    have hch : children T₂ (φ v) = (children T₁ v).map φ.toEmbedding := by
      ext w
      simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hw_root, hw_par⟩
        refine ⟨φ.symm w, ⟨?_, ?_⟩, φ.apply_symm_apply w⟩
        · intro heq
          apply hw_root
          rw [← φ.apply_symm_apply w, heq, hroot]
        · apply φ.injective
          rw [hpar, φ.apply_symm_apply, hw_par]
      · rintro ⟨c, ⟨hc_root, hc_par⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro heq; apply hc_root; apply φ.injective; rw [heq, hroot]
        · rw [← hpar, hc_par]
    rw [hch, Finset.prod_map]
    refine Finset.prod_congr rfl fun c hc => ?_
    have hlt := depth_sub_child_lt T₁ hc
    exact ih c (by omega)

theorem P_node_iso {n : ℕ} {T₁ T₂ : RootedTree n} (h : RootedIso T₁ T₂) :
    P_node T₁ T₁.root = P_node T₂ T₂.root := by
  rcases h with ⟨φ, hroot, hpar⟩
  rw [← hroot]
  exact P_node_iso_vertex φ hroot hpar n T₁.root (Nat.sub_le _ _)

end Bonsai69
