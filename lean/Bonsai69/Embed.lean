import Bonsai69.Spec
import Bonsai69.Poly
import Bonsai69.TreeDef

/-!
# Embedding inductive rooted trees (`RTree`) into finite rooted trees (`RootedTree n`)

This module constructs `toRootedTree : (t : RTree) → RootedTree t.size` via two elementary
operations (`singleRootTree` and `attachSubtree`), proves that `P_node` and `D'_node` agree
with `P_tree` and `D'_tree`, and builds adjacent rootings (`SameUnrootedAdjacentRoots`) for
any pair of forests `(f₁, f₂)`.
-/

namespace Bonsai69

open scoped BigOperators

/-! ### Helper lemmas on `depth`, `children`, `cast`, and `reindex` -/

lemma depth_root {n : ℕ} (T : RootedTree n) : depth T T.root = 0 := by
  simp [depth, strictAncestors_root]

lemma mem_children_parent {n : ℕ} (T : RootedTree n) {v : Fin n} (hv : v ≠ T.root) :
    v ∈ children T (T.parent v) := by
  simp [children, hv]

lemma iterate_eq_of_fix {α : Type*} {f : α → α} {r : α} (hfix : f r = r)
    {v : α} {k m : ℕ} (hkm : k ≤ m) (hk : f^[k] v = r) : f^[m] v = r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [add_comm, Function.iterate_add_apply, hk]
  clear hk hkm v
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, hfix]

/-- Cast a `RootedTree n` along an equality `n = m`. -/
def RootedTree.cast {n m : ℕ} (h : n = m) (T : RootedTree n) : RootedTree m :=
  h ▸ T

lemma P_node_cast {n m : ℕ} (h : n = m) (T : RootedTree n) :
    P_node (T.cast h) (T.cast h).root = P_node T T.root := by
  subst h
  rfl

lemma D'_node_cast {n m : ℕ} (h : n = m) (T : RootedTree n) :
    D'_node (T.cast h) = D'_node T := by
  subst h
  rfl

lemma sameUnrootedAdjacentRoots_cast {n m : ℕ} (h : n = m) {T₁ T₂ : RootedTree n}
    (hadj : SameUnrootedAdjacentRoots T₁ T₂) :
    SameUnrootedAdjacentRoots (T₁.cast h) (T₂.cast h) := by
  subst h
  exact hadj

/-- Transport a `RootedTree n` along an equivalence `Fin n ≃ Fin m`. -/
def RootedTree.reindex {n m : ℕ} (e : Fin n ≃ Fin m) (T : RootedTree n) : RootedTree m where
  root := e T.root
  parent v := e (T.parent (e.symm v))
  parent_root := by simp [T.parent_root]
  reaches_root v := by
    have hiter : ∀ k w, (fun u => e (T.parent (e.symm u)))^[k] w = e (T.parent^[k] (e.symm w)) := by
      intro k
      induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Equiv.symm_apply_apply]
    have hnm : n = m := by simpa using Fintype.card_congr e
    rw [hiter]
    exact congrArg e (parent_iterate_eq_root_of_le T (Nat.le_of_eq hnm) (T.reaches_root (e.symm v)))

private lemma children_iso_vertex {n : ℕ} {T₁ T₂ : RootedTree n} (φ : Equiv.Perm (Fin n))
    (hroot : φ T₁.root = T₂.root) (hpar : ∀ v, φ (T₁.parent v) = T₂.parent (φ v)) (v : Fin n) :
    children T₂ (φ v) = (children T₁ v).map φ.toEmbedding := by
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
    · intro heq
      apply hc_root
      apply φ.injective
      rw [heq, hroot]
    · rw [← hpar, hc_par]

private lemma depth_iso_vertex {n : ℕ} {T₁ T₂ : RootedTree n} (φ : Equiv.Perm (Fin n))
    (hroot : φ T₁.root = T₂.root) (hpar : ∀ v, φ (T₁.parent v) = T₂.parent (φ v)) :
    ∀ k (v : Fin n), T₁.parent^[k] v = T₁.root → depth T₂ (φ v) = depth T₁ v := by
  intro k
  induction k with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq] at hv
    rw [hv, hroot, depth_root, depth_root]
  | succ k ih =>
    intro v hv
    by_cases hvr : v = T₁.root
    · rw [hvr, hroot, depth_root, depth_root]
    · have hc1 : v ∈ children T₁ (T₁.parent v) := mem_children_parent T₁ hvr
      have hφr : φ v ≠ T₂.root := by
        intro heq
        apply hvr
        apply φ.injective
        rw [heq, hroot]
      have hc2 : φ v ∈ children T₂ (φ (T₁.parent v)) := by
        simp [children, hφr, hpar v]
      rw [depth_child T₂ hc2, depth_child T₁ hc1]
      congr 1
      apply ih (T₁.parent v)
      rwa [Function.iterate_succ_apply] at hv

theorem D'_node_iso {n : ℕ} {T₁ T₂ : RootedTree n} (h : RootedIso T₁ T₂) :
    D'_node T₁ = D'_node T₂ := by
  rcases h with ⟨φ, hroot, hpar⟩
  unfold D'_node
  refine Fintype.sum_equiv φ _ _ fun v => ?_
  have hd : depth T₂ (φ v) = depth T₁ v := depth_iso_vertex φ hroot hpar n v (T₁.reaches_root v)
  have hch := children_iso_vertex φ hroot hpar v
  rw [hd, hch, Finset.prod_map]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  exact P_node_iso_vertex φ hroot hpar n c (Nat.sub_le _ _)

lemma P_node_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (T : RootedTree n) :
    P_node (T.reindex e) (T.reindex e).root = P_node T T.root := by
  have hnm : n = m := by simpa using Fintype.card_congr e
  subst hnm
  exact (P_node_iso ⟨e, rfl, fun v => by simp [RootedTree.reindex]⟩).symm

lemma D'_node_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (T : RootedTree n) :
    D'_node (T.reindex e) = D'_node T := by
  have hnm : n = m := by simpa using Fintype.card_congr e
  subst hnm
  exact (D'_node_iso ⟨e, rfl, fun v => by simp [RootedTree.reindex]⟩).symm

/-! ### Decomposition of `P_node` and `D'_node` at the root -/

/-- Product of `P_node` over the children of the root of `T`. -/
noncomputable def rootProd {n : ℕ} (T : RootedTree n) : PZPoly :=
  ∏ c ∈ children T T.root, P_node T c

/-- Sum of `D'_node` terms over all non-root vertices of `T`. -/
noncomputable def nonRootD' {n : ℕ} (T : RootedTree n) : PZPoly :=
  ∑ v ∈ Finset.univ.erase T.root, pVar ^ depth T v * zVar * ∏ c ∈ children T v, P_node T c

lemma P_node_root_eq {n : ℕ} (T : RootedTree n) :
    P_node T T.root = yVar + xVar * rootProd T :=
  P_node_eq T T.root

lemma D'_node_eq_root_add_nonRoot {n : ℕ} (T : RootedTree n) :
    D'_node T = zVar * rootProd T + nonRootD' T := by
  unfold D'_node rootProd nonRootD'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T.root)]
  simp [depth_root]

lemma rootProd_cast {n m : ℕ} (h : n = m) (T : RootedTree n) :
    rootProd (T.cast h) = rootProd T := by
  subst h
  rfl

lemma nonRootD'_cast {n m : ℕ} (h : n = m) (T : RootedTree n) :
    nonRootD' (T.cast h) = nonRootD' T := by
  subst h
  rfl

/-! ### Elementary tree constructors: `singleRootTree` and `attachSubtree` -/

/-- The unique 1-vertex rooted tree on `Fin 1`. -/
def singleRootTree : RootedTree 1 where
  root := 0
  parent _ := 0
  parent_root := rfl
  reaches_root v := by
    have hv : v = 0 := Fin.eq_zero v
    simp [hv]

lemma children_singleRootTree : children singleRootTree singleRootTree.root = ∅ := by
  ext c
  have hc : c = singleRootTree.root := Fin.eq_zero c
  simp [children, hc]

lemma rootProd_singleRootTree : rootProd singleRootTree = 1 := by
  simp [rootProd, children_singleRootTree]

lemma nonRootD'_singleRootTree : nonRootD' singleRootTree = 0 := by
  have he : (Finset.univ.erase singleRootTree.root : Finset (Fin 1)) = ∅ := by
    ext v
    have hv : v = singleRootTree.root := Fin.eq_zero v
    simp [hv]
  unfold nonRootD'
  rw [he]
  simp

/-- Helper embedding `Fin n ↪ Fin (n + m)` via `Fin.castAdd m`. -/
private def castAddEmb (n m : ℕ) : Fin n ↪ Fin (n + m) :=
  ⟨Fin.castAdd m, fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Helper embedding `Fin m ↪ Fin (n + m)` via `Fin.natAdd n`. -/
private def natAddEmb (n m : ℕ) : Fin m ↪ Fin (n + m) :=
  ⟨Fin.natAdd n, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩

private lemma castAddEmb_apply (n m : ℕ) (i : Fin n) :
    castAddEmb n m i = Fin.castAdd m i := rfl

private lemma natAddEmb_apply (n m : ℕ) (j : Fin m) :
    natAddEmb n m j = Fin.natAdd n j := rfl

private lemma castAdd_ne_natAdd {n m : ℕ} (i : Fin n) (j : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

/-- Raw parent function for `attachSubtree T S`. -/
private def attachParent {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (v : Fin (n + m)) :
    Fin (n + m) :=
  if h : v.1 < n then
    Fin.castAdd m (T.parent ⟨v.1, h⟩)
  else
    let j : Fin m := ⟨v.1 - n, by omega⟩
    if j = S.root then Fin.castAdd m T.root else Fin.natAdd n (S.parent j)

private lemma attachParent_left {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (i : Fin n) :
    attachParent T S (Fin.castAdd m i) = Fin.castAdd m (T.parent i) := by
  unfold attachParent
  simp [i.2]

private lemma attachParent_right_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    attachParent T S (Fin.natAdd n S.root) = Fin.castAdd m T.root := by
  unfold attachParent
  have hnot : ¬ (n + S.root.1 < n) := by omega
  simp [hnot]

private lemma attachParent_right_ne {n m : ℕ} (T : RootedTree n) (S : RootedTree m)
    {j : Fin m} (hj : j ≠ S.root) :
    attachParent T S (Fin.natAdd n j) = Fin.natAdd n (S.parent j) := by
  unfold attachParent
  have hnot : ¬ (n + j.1 < n) := by omega
  simp [hnot, hj]

/-- Attach `S` as a new child subtree of `T.root` on `Fin (n + m)`. -/
def attachSubtree {n m : ℕ} (T : RootedTree n) (S : RootedTree m) : RootedTree (n + m) where
  root := Fin.castAdd m T.root
  parent := attachParent T S
  parent_root := by
    rw [attachParent_left, T.parent_root]
  reaches_root v := by
    have hfix : attachParent T S (Fin.castAdd m T.root) = Fin.castAdd m T.root := by
      rw [attachParent_left, T.parent_root]
    by_cases hv : v.1 < n
    · set i : Fin n := ⟨v.1, hv⟩
      have hveq : v = Fin.castAdd m i := by ext; rfl
      rw [hveq]
      have hiter : ∀ k (x : Fin n),
          (attachParent T S)^[k] (Fin.castAdd m x) = Fin.castAdd m (T.parent^[k] x) := by
        intro k
        induction k with
        | zero => intro x; rfl
        | succ k ih =>
          intro x
          rw [Function.iterate_succ_apply, attachParent_left, ih, Function.iterate_succ_apply]
      rw [hiter (n + m) i, parent_iterate_eq_root_of_le T (Nat.le_add_right n m) (T.reaches_root i)]
    · set j : Fin m := ⟨v.1 - n, by omega⟩
      have hveq : v = Fin.natAdd n j := by ext; simp [j]; omega
      rw [hveq]
      have hreach : ∀ k (x : Fin m), S.parent^[k] x = S.root →
          (attachParent T S)^[k + 1] (Fin.natAdd n x) = Fin.castAdd m T.root := by
        intro k
        induction k with
        | zero =>
          intro x hx
          simp only [Function.iterate_zero, id_eq] at hx
          rw [hx, Function.iterate_one, attachParent_right_root]
        | succ k ih =>
          intro x hx
          by_cases hxr : x = S.root
          · rw [hxr]
            exact iterate_eq_of_fix hfix (by omega : 1 ≤ k + 2)
              (by rw [Function.iterate_one, attachParent_right_root])
          · rw [Function.iterate_succ_apply, attachParent_right_ne T S hxr]
            apply ih (S.parent x)
            rwa [Function.iterate_succ_apply] at hx
      have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) T.root.2
      exact iterate_eq_of_fix hfix (by omega : m + 1 ≤ n + m) (hreach m j (S.reaches_root j))

lemma attachSubtree_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    (attachSubtree T S).root = Fin.castAdd m T.root := rfl

lemma attachSubtree_parent_left {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (i : Fin n) :
    (attachSubtree T S).parent (Fin.castAdd m i) = Fin.castAdd m (T.parent i) :=
  attachParent_left T S i

lemma attachSubtree_parent_right_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    (attachSubtree T S).parent (Fin.natAdd n S.root) = Fin.castAdd m T.root :=
  attachParent_right_root T S

lemma attachSubtree_parent_right_ne {n m : ℕ} (T : RootedTree n) (S : RootedTree m)
    {j : Fin m} (hj : j ≠ S.root) :
    (attachSubtree T S).parent (Fin.natAdd n j) = Fin.natAdd n (S.parent j) :=
  attachParent_right_ne T S hj

private lemma fin_add_cases {n m : ℕ} (v : Fin (n + m)) :
    (∃ i : Fin n, v = Fin.castAdd m i) ∨ (∃ j : Fin m, v = Fin.natAdd n j) := by
  by_cases h : v.1 < n
  · exact Or.inl ⟨⟨v.1, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨v.1 - n, by omega⟩, Fin.ext (by simp; omega)⟩

/-! ### `children`, `depth`, `P_node`, `rootProd`, and `nonRootD'` of `attachSubtree` -/

lemma children_attachSubtree_left_ne {n m : ℕ} (T : RootedTree n) (S : RootedTree m)
    {i : Fin n} (hi : i ≠ T.root) :
    children (attachSubtree T S) (Fin.castAdd m i) = (children T i).map (castAddEmb n m) := by
  ext c
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    castAddEmb_apply]
  rw [attachSubtree_root]
  constructor
  · rintro ⟨hc_root, hc_par⟩
    rcases fin_add_cases c with ⟨i', rfl⟩ | ⟨j, rfl⟩
    · rw [attachSubtree_parent_left] at hc_par
      refine ⟨i', ⟨?_, (castAddEmb n m).injective hc_par⟩, rfl⟩
      intro heq
      apply hc_root
      rw [heq]
    · exfalso
      by_cases hj : j = S.root
      · rw [hj, attachSubtree_parent_right_root] at hc_par
        exact hi ((castAddEmb n m).injective hc_par).symm
      · rw [attachSubtree_parent_right_ne T S hj] at hc_par
        exact castAdd_ne_natAdd i (S.parent j) hc_par.symm
  · rintro ⟨i', ⟨hi'_root, hi'_par⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · intro heq
      exact hi'_root ((castAddEmb n m).injective heq)
    · rw [attachSubtree_parent_left, hi'_par]

lemma children_attachSubtree_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    children (attachSubtree T S) (attachSubtree T S).root =
      insert (Fin.natAdd n S.root) ((children T T.root).map (castAddEmb n m)) := by
  ext c
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_map, castAddEmb_apply]
  rw [attachSubtree_root]
  constructor
  · rintro ⟨hc_root, hc_par⟩
    rcases fin_add_cases c with ⟨i', rfl⟩ | ⟨j, rfl⟩
    · rw [attachSubtree_parent_left] at hc_par
      refine Or.inr ⟨i', ⟨?_, (castAddEmb n m).injective hc_par⟩, rfl⟩
      intro heq
      exact hc_root (by rw [heq])
    · by_cases hj : j = S.root
      · exact Or.inl (by rw [hj])
      · exfalso
        rw [attachSubtree_parent_right_ne T S hj] at hc_par
        exact castAdd_ne_natAdd T.root (S.parent j) hc_par.symm
  · rintro (rfl | ⟨i', ⟨hi'_root, hi'_par⟩, rfl⟩)
    · exact ⟨(castAdd_ne_natAdd T.root S.root).symm, attachSubtree_parent_right_root T S⟩
    · refine ⟨?_, ?_⟩
      · intro heq
        exact hi'_root ((castAddEmb n m).injective heq)
      · rw [attachSubtree_parent_left, hi'_par]

lemma children_attachSubtree_right {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (j : Fin m) :
    children (attachSubtree T S) (Fin.natAdd n j) = (children S j).map (natAddEmb n m) := by
  ext c
  simp only [children, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
    natAddEmb_apply]
  rw [attachSubtree_root]
  constructor
  · rintro ⟨_, hc_par⟩
    rcases fin_add_cases c with ⟨i, rfl⟩ | ⟨j', rfl⟩
    · rw [attachSubtree_parent_left] at hc_par
      exact absurd hc_par (castAdd_ne_natAdd (T.parent i) j)
    · by_cases hj' : j' = S.root
      · rw [hj', attachSubtree_parent_right_root] at hc_par
        exact absurd hc_par (castAdd_ne_natAdd T.root j)
      · rw [attachSubtree_parent_right_ne T S hj'] at hc_par
        exact ⟨j', ⟨hj', (natAddEmb n m).injective hc_par⟩, rfl⟩
  · rintro ⟨j', ⟨hj'_root, hj'_par⟩, rfl⟩
    exact ⟨(castAdd_ne_natAdd T.root j').symm, by rw [attachSubtree_parent_right_ne T S hj'_root, hj'_par]⟩

lemma depth_attachSubtree_left {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (i : Fin n) :
    depth (attachSubtree T S) (Fin.castAdd m i) = depth T i := by
  have haux : ∀ k (x : Fin n), T.parent^[k] x = T.root →
      depth (attachSubtree T S) (Fin.castAdd m x) = depth T x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [Function.iterate_zero, id_eq] at hx
      rw [hx, ← attachSubtree_root T S, depth_root, depth_root]
    | succ k ih =>
      intro x hx
      by_cases hxr : x = T.root
      · rw [hxr, ← attachSubtree_root T S, depth_root, depth_root]
      · have hcT : x ∈ children T (T.parent x) := mem_children_parent T hxr
        have hcA : Fin.castAdd m x ∈ children (attachSubtree T S) (Fin.castAdd m (T.parent x)) := by
          simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [attachSubtree_root, attachSubtree_parent_left]
          exact ⟨fun heq => hxr ((castAddEmb n m).injective heq), rfl⟩
        rw [depth_child (attachSubtree T S) hcA, depth_child T hcT]
        congr 1
        apply ih (T.parent x)
        rwa [Function.iterate_succ_apply] at hx
  exact haux n i (T.reaches_root i)

lemma depth_attachSubtree_right {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (j : Fin m) :
    depth (attachSubtree T S) (Fin.natAdd n j) = depth S j + 1 := by
  have haux : ∀ k (x : Fin m), S.parent^[k] x = S.root →
      depth (attachSubtree T S) (Fin.natAdd n x) = depth S x + 1 := by
    intro k
    induction k with
    | zero =>
      intro x hx
      simp only [Function.iterate_zero, id_eq] at hx
      rw [hx]
      have hcA : Fin.natAdd n S.root ∈ children (attachSubtree T S) (attachSubtree T S).root := by
        rw [children_attachSubtree_root]
        exact Finset.mem_insert_self _ _
      rw [depth_child (attachSubtree T S) hcA, depth_root, depth_root]
    | succ k ih =>
      intro x hx
      by_cases hxr : x = S.root
      · rw [hxr]
        have hcA : Fin.natAdd n S.root ∈ children (attachSubtree T S) (attachSubtree T S).root := by
          rw [children_attachSubtree_root]
          exact Finset.mem_insert_self _ _
        rw [depth_child (attachSubtree T S) hcA, depth_root, depth_root]
      · have hcS : x ∈ children S (S.parent x) := mem_children_parent S hxr
        have hcA : Fin.natAdd n x ∈ children (attachSubtree T S) (Fin.natAdd n (S.parent x)) := by
          simp only [children, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [attachSubtree_root, attachSubtree_parent_right_ne T S hxr]
          exact ⟨(castAdd_ne_natAdd T.root x).symm, rfl⟩
        rw [depth_child (attachSubtree T S) hcA, depth_child S hcS]
        congr 1
        apply ih (S.parent x)
        rwa [Function.iterate_succ_apply] at hx
  exact haux m j (S.reaches_root j)

lemma P_node_attachSubtree_right {n m : ℕ} (T : RootedTree n) (S : RootedTree m) (j : Fin m) :
    P_node (attachSubtree T S) (Fin.natAdd n j) = P_node S j := by
  have haux : ∀ k (x : Fin m), m - depth S x ≤ k →
      P_node (attachSubtree T S) (Fin.natAdd n x) = P_node S x := by
    intro k
    induction k with
    | zero =>
      intro x hx
      have := depth_lt_n S x
      omega
    | succ k ih =>
      intro x hx
      rw [P_node_eq, P_node_eq, children_attachSubtree_right, Finset.prod_map]
      congr 2
      refine Finset.prod_congr rfl fun c hc => ?_
      have hlt := depth_sub_child_lt S hc
      exact ih c (by omega)
  exact haux m j (Nat.sub_le _ _)

lemma P_node_attachSubtree_left_ne {n m : ℕ} (T : RootedTree n) (S : RootedTree m)
    {i : Fin n} (hi : i ≠ T.root) :
    P_node (attachSubtree T S) (Fin.castAdd m i) = P_node T i := by
  have haux : ∀ k (x : Fin n), x ≠ T.root → n - depth T x ≤ k →
      P_node (attachSubtree T S) (Fin.castAdd m x) = P_node T x := by
    intro k
    induction k with
    | zero =>
      intro x _ hx
      have := depth_lt_n T x
      omega
    | succ k ih =>
      intro x hxr hx
      rw [P_node_eq, P_node_eq, children_attachSubtree_left_ne T S hxr, Finset.prod_map]
      congr 2
      refine Finset.prod_congr rfl fun c hc => ?_
      have hc_ne : c ≠ T.root := (Finset.mem_filter.mp hc).2.1
      have hlt := depth_sub_child_lt T hc
      exact ih c hc_ne (by omega)
  exact haux n i hi (Nat.sub_le _ _)

lemma rootProd_attachSubtree {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    rootProd (attachSubtree T S) = P_node S S.root * rootProd T := by
  unfold rootProd
  rw [children_attachSubtree_root]
  have hnotmem : Fin.natAdd n S.root ∉ (children T T.root).map (castAddEmb n m) := by
    simp only [Finset.mem_map, castAddEmb_apply, not_exists, not_and]
    intro c _ heq
    exact castAdd_ne_natAdd c S.root heq
  rw [Finset.prod_insert hnotmem, Finset.prod_map, P_node_attachSubtree_right]
  congr 1
  refine Finset.prod_congr rfl fun c hc => ?_
  have hc_ne : c ≠ T.root := (Finset.mem_filter.mp hc).2.1
  exact P_node_attachSubtree_left_ne T S hc_ne

private lemma erase_attachSubtree_root {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    (Finset.univ.erase (attachSubtree T S).root : Finset (Fin (n + m))) =
      ((Finset.univ.erase T.root).map (castAddEmb n m)) ∪
      (Finset.univ.map (natAddEmb n m)) := by
  ext v
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_union,
    Finset.mem_map, castAddEmb_apply, natAddEmb_apply, attachSubtree_root]
  constructor
  · intro hv
    rcases fin_add_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine Or.inl ⟨i, ?_, rfl⟩
      intro heq
      exact hv (by rw [heq])
    · exact Or.inr ⟨j, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, rfl⟩)
    · intro heq
      exact hi ((castAddEmb n m).injective heq)
    · exact (castAdd_ne_natAdd T.root j).symm

private lemma disjoint_castAdd_natAdd {n m : ℕ} (T : RootedTree n) :
    Disjoint ((Finset.univ.erase T.root).map (castAddEmb n m))
      (Finset.univ.map (natAddEmb n m)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [Finset.mem_map, castAddEmb_apply, natAddEmb_apply] at hv1 hv2
  rcases hv1 with ⟨i, _, rfl⟩
  rcases hv2 with ⟨j, _, heq⟩
  exact castAdd_ne_natAdd i j heq.symm

lemma nonRootD'_attachSubtree {n m : ℕ} (T : RootedTree n) (S : RootedTree m) :
    nonRootD' (attachSubtree T S) = nonRootD' T + pVar * D'_node S := by
  unfold nonRootD' D'_node
  rw [erase_attachSubtree_root T S, Finset.sum_union (disjoint_castAdd_natAdd T),
    Finset.sum_map, Finset.sum_map]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi_ne : i ≠ T.root := (Finset.mem_erase.mp hi).1
    rw [castAddEmb_apply, depth_attachSubtree_left, children_attachSubtree_left_ne T S hi_ne,
      Finset.prod_map]
    refine congrArg (pVar ^ depth T i * zVar * ·) ?_
    refine Finset.prod_congr rfl fun c hc => ?_
    rw [castAddEmb_apply]
    exact P_node_attachSubtree_left_ne T S (Finset.mem_filter.mp hc).2.1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [natAddEmb_apply, depth_attachSubtree_right, children_attachSubtree_right, Finset.prod_map]
    have hprod :
        (∏ c ∈ children S j, P_node (attachSubtree T S) (natAddEmb n m c)) =
        ∏ c ∈ children S j, P_node S c := by
      refine Finset.prod_congr rfl fun c _ => ?_
      rw [natAddEmb_apply]
      exact P_node_attachSubtree_right T S c
    rw [hprod, pow_succ', mul_assoc, mul_assoc, mul_assoc]

/-! ### Converting inductive `RTree` to `RootedTree t.size` -/

mutual
  /-- Convert an inductive rooted tree `t : RTree` into a `RootedTree t.size`. -/
  def toRootedTree : (t : RTree) → RootedTree t.size
    | .node cs => attachForest cs

  /-- Build a rooted tree whose root has the forest `cs` attached as child subtrees. -/
  def attachForest : (cs : List RTree) → RootedTree (1 + RForest.size cs)
    | [] => singleRootTree
    | t :: ts =>
      (attachSubtree (attachForest ts) (toRootedTree t)).cast (by
        simp only [RForest.size]
        omega)
end

private lemma mem_size_le_forest_size {u : RTree} {cs : List RTree} (hu : u ∈ cs) :
    u.size ≤ RForest.size cs := by
  induction cs with
  | nil => cases hu
  | cons t ts ih =>
    simp only [RForest.size]
    rcases List.mem_cons.mp hu with rfl | hmem
    · omega
    · have := ih hmem; omega

private lemma attachForest_props (cs : List RTree)
    (ih : ∀ u ∈ cs,
      P_node (toRootedTree u) (toRootedTree u).root = P_tree u ∧
      D'_node (toRootedTree u) = D'_tree u) :
    rootProd (attachForest cs) = P_forest cs ∧
    nonRootD' (attachForest cs) = pVar * D'_forest cs := by
  induction cs with
  | nil =>
    simp only [attachForest, P_forest, D'_forest, mul_zero]
    exact ⟨rootProd_singleRootTree, nonRootD'_singleRootTree⟩
  | cons t ts ihts =>
    have ht := ih t (List.mem_cons_self ..)
    have hts := ihts fun u hu => ih u (List.mem_cons_of_mem t hu)
    constructor
    · simp only [attachForest, rootProd_cast, rootProd_attachSubtree, P_forest]
      rw [ht.1, hts.1]
    · simp only [attachForest, nonRootD'_cast, nonRootD'_attachSubtree, D'_forest]
      rw [ht.2, hts.2]
      ring

private lemma toRootedTree_props (t : RTree) :
    P_node (toRootedTree t) (toRootedTree t).root = P_tree t ∧
    D'_node (toRootedTree t) = D'_tree t := by
  match t with
  | .node cs =>
    have hcs : ∀ u ∈ cs,
        P_node (toRootedTree u) (toRootedTree u).root = P_tree u ∧
        D'_node (toRootedTree u) = D'_tree u := by
      intro u hu
      have hlt : u.size < (RTree.node cs).size := by
        have hle := mem_size_le_forest_size hu
        simp only [RTree.size]
        omega
      exact toRootedTree_props u
    have hf := attachForest_props cs hcs
    constructor
    · change P_node (attachForest cs) (attachForest cs).root = P_tree (.node cs)
      rw [P_node_root_eq, hf.1, P_tree]
    · change D'_node (attachForest cs) = D'_tree (.node cs)
      rw [D'_node_eq_root_add_nonRoot, hf.1, hf.2, D'_tree]
termination_by t.size

/-- `P_node` at the root of `toRootedTree t` equals the inductive polynomial `P_tree t`. -/
theorem P_node_toRootedTree (t : RTree) :
    P_node (toRootedTree t) (toRootedTree t).root = P_tree t :=
  (toRootedTree_props t).1

/-- `D'_node` of `toRootedTree t` equals the inductive polynomial `D'_tree t`. -/
theorem D'_node_toRootedTree (t : RTree) :
    D'_node (toRootedTree t) = D'_tree t :=
  (toRootedTree_props t).2

/-! ### Adjacent rootings (`SameUnrootedAdjacentRoots`) for two forests -/

/-- Swap equivalence `Fin (m + n) ≃ Fin (n + m)` exchanging the left `Fin m` and right `Fin n`
blocks. -/
private def finAddComm (m n : ℕ) : Fin (m + n) ≃ Fin (n + m) where
  toFun v :=
    if h : v.1 < m then Fin.natAdd n ⟨v.1, h⟩
    else Fin.castAdd m ⟨v.1 - m, by omega⟩
  invFun v :=
    if h : v.1 < n then Fin.natAdd m ⟨v.1, h⟩
    else Fin.castAdd n ⟨v.1 - n, by omega⟩
  left_inv v := by
    ext
    by_cases h : v.1 < m
    · have hnot : ¬ (n + v.1 < n) := by omega
      simp [h, hnot]
    · have hlt : v.1 - m < n := by omega
      simp [h, hlt]
      omega
  right_inv v := by
    ext
    by_cases h : v.1 < n
    · have hnot : ¬ (m + v.1 < m) := by omega
      simp [h, hnot]
    · have hlt : v.1 - n < m := by omega
      simp [h, hlt]
      omega

private lemma finAddComm_castAdd {m n : ℕ} (j : Fin m) :
    finAddComm m n (Fin.castAdd n j) = Fin.natAdd n j := by
  ext
  simp [finAddComm, j.2]

private lemma finAddComm_natAdd {m n : ℕ} (i : Fin n) :
    finAddComm m n (Fin.natAdd m i) = Fin.castAdd m i := by
  ext
  have hnot : ¬ (m + i.1 < m) := by omega
  simp [finAddComm, hnot]

private lemma finAddComm_symm_castAdd {m n : ℕ} (i : Fin n) :
    (finAddComm m n).symm (Fin.castAdd m i) = Fin.natAdd m i := by
  ext
  simp [finAddComm, i.2]

private lemma finAddComm_symm_natAdd {m n : ℕ} (j : Fin m) :
    (finAddComm m n).symm (Fin.natAdd n j) = Fin.castAdd n j := by
  ext
  have hnot : ¬ (n + j.1 < n) := by omega
  simp [finAddComm, hnot]

private lemma sameUnrootedAdjacentRoots_attachSubtree {n m : ℕ}
    (T : RootedTree n) (S : RootedTree m) :
    SameUnrootedAdjacentRoots (attachSubtree T S)
      ((attachSubtree S T).reindex (finAddComm m n)) := by
  have hroot2 : ((attachSubtree S T).reindex (finAddComm m n)).root = Fin.natAdd n S.root := by
    simp [RootedTree.reindex, attachSubtree_root, finAddComm_castAdd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [attachSubtree_root, hroot2]
    exact castAdd_ne_natAdd T.root S.root
  · rw [attachSubtree_root, hroot2, attachSubtree_parent_right_root]
  · rw [attachSubtree_root, hroot2]
    simp [RootedTree.reindex, finAddComm_symm_castAdd, attachSubtree_parent_right_root,
      finAddComm_castAdd]
  · intro v hv1 hv2
    rw [attachSubtree_root] at hv1
    rw [hroot2] at hv2
    rcases fin_add_cases v with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · have hi : i ≠ T.root := fun heq => hv1 (by rw [heq])
      rw [attachSubtree_parent_left]
      simp [RootedTree.reindex, finAddComm_symm_castAdd, attachSubtree_parent_right_ne S T hi,
        finAddComm_natAdd]
    · have hj : j ≠ S.root := fun heq => hv2 (by rw [heq])
      rw [attachSubtree_parent_right_ne T S hj]
      simp [RootedTree.reindex, finAddComm_symm_natAdd, attachSubtree_parent_left,
        finAddComm_castAdd]

/-- For any two forests `f₁, f₂ : List RTree`, the trees `B(B(f₂) :: f₁)` and `B(B(f₁) :: f₂)`
are realized as adjacent rootings of the same underlying unrooted tree. -/
theorem exists_adjacent_rootings (f₁ f₂ : List RTree) :
    ∃ (T₁ T₂ : RootedTree (RTree.node (RTree.node f₂ :: f₁)).size),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      P_node T₁ T₁.root = P_tree (.node (.node f₂ :: f₁)) ∧
      P_node T₂ T₂.root = P_tree (.node (.node f₁ :: f₂)) ∧
      D'_node T₁ = D'_tree (.node (.node f₂ :: f₁)) ∧
      D'_node T₂ = D'_tree (.node (.node f₁ :: f₂)) := by
  let U₁ : RootedTree (1 + RForest.size f₁) := attachForest f₁
  let U₂ : RootedTree (1 + RForest.size f₂) := attachForest f₂
  have h1 : (1 + RForest.size f₁) + (1 + RForest.size f₂) =
      (RTree.node (RTree.node f₂ :: f₁)).size := by
    simp only [RTree.size, RForest.size]
    omega
  have h2 : (1 + RForest.size f₂) + (1 + RForest.size f₁) =
      (RTree.node (RTree.node f₁ :: f₂)).size := by
    simp only [RTree.size, RForest.size]
    omega
  let A₁ : RootedTree ((1 + RForest.size f₁) + (1 + RForest.size f₂)) := attachSubtree U₁ U₂
  let A₂ : RootedTree ((1 + RForest.size f₁) + (1 + RForest.size f₂)) :=
    (attachSubtree U₂ U₁).reindex (finAddComm (1 + RForest.size f₂) (1 + RForest.size f₁))
  refine ⟨A₁.cast h1, A₂.cast h1, ?_, ?_, ?_, ?_, ?_⟩
  · exact sameUnrootedAdjacentRoots_cast h1 (sameUnrootedAdjacentRoots_attachSubtree U₁ U₂)
  · have hEq : A₁.cast h1 = toRootedTree (.node (.node f₂ :: f₁)) := rfl
    rw [hEq, P_node_toRootedTree]
  · rw [P_node_cast, P_node_reindex]
    have hEq : (attachSubtree U₂ U₁).cast h2 = toRootedTree (.node (.node f₁ :: f₂)) := rfl
    rw [← P_node_cast h2 (attachSubtree U₂ U₁), hEq, P_node_toRootedTree]
  · have hEq : A₁.cast h1 = toRootedTree (.node (.node f₂ :: f₁)) := rfl
    rw [hEq, D'_node_toRootedTree]
  · rw [D'_node_cast, D'_node_reindex]
    have hEq : (attachSubtree U₂ U₁).cast h2 = toRootedTree (.node (.node f₁ :: f₂)) := rfl
    rw [← D'_node_cast h2 (attachSubtree U₂ U₁), hEq, D'_node_toRootedTree]

end Bonsai69
