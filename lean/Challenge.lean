module

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Challenge: Disproof of Conjecture 6.9 of Lillo and Rosas (arXiv:2612.18870v1)

This file defines finite rooted trees, uniform bijective labelings, strict-ancestor
records, bonsai components obtained by cutting edges above non-root records, and the
expected number of bonsai trees of order `m`, matching Section 2 and Conjecture 6.9
(p. 20) of Adrián Lillo and Mercedes Rosas, *Record partitions determine rooted forests:
a Hopf-algebraic approach*, arXiv:2612.18870v1 (11 December 2026).

It states four target theorems refuting Conjecture 6.9:
- `Bonsai69.disprove_lillo_rosas_conj_6_9`
- `Bonsai69.counterexample_order_134`
- `Bonsai69.counterexample_family_134_plus_18k`
- `Bonsai69.counterexample_all_mod6_ge_164`
-/

namespace Bonsai69

open scoped BigOperators

/-- A finite rooted tree on `Fin n` (with `n ≥ 1`), specified by a designated root and a
parent map fixing the root such that iterating `parent` reaches the root from every vertex. -/
structure RootedTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  parent_root : parent root = root
  reaches_root : ∀ v : Fin n, parent^[n] v = root

/-- Two rooted trees on `Fin n` are isomorphic if there is a bijection preserving roots
and parent relations. -/
def RootedIso {n : ℕ} (T₁ T₂ : RootedTree n) : Prop :=
  ∃ φ : Equiv.Perm (Fin n), φ T₁.root = T₂.root ∧ ∀ v : Fin n, φ (T₁.parent v) = T₂.parent (φ v)

/-- `u` is a strict ancestor of `v` in `T` if `u ≠ v` and `u` lies on the path from `v` to
the root of `T`. -/
def IsStrictAncestor {n : ℕ} (T : RootedTree n) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ k : ℕ, k ≤ n ∧ T.parent^[k] v = u

instance instDecidableIsStrictAncestor {n : ℕ} (T : RootedTree n) (u v : Fin n) :
    Decidable (IsStrictAncestor T u v) := by
  unfold IsStrictAncestor
  infer_instance

/-- Under a bijective labeling `L : Equiv.Perm (Fin n)` (assigning each vertex a distinct
label in `0, ..., n - 1`, order-isomorphic to `1, ..., n`), vertex `v` is a *record* if its
label strictly exceeds the label of every strict ancestor of `v`. Every root is vacuously a
record. -/
def IsRecord {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (v : Fin n) : Prop :=
  ∀ u : Fin n, IsStrictAncestor T u v → L u < L v

instance instDecidableIsRecord {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (v : Fin n) :
    Decidable (IsRecord T L v) := by
  unfold IsRecord
  infer_instance

/-- Cutting the edge between each non-root record and its parent produces a forest where
each record becomes its own component root and every non-record retains its parent. -/
def cutParent {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (v : Fin n) : Fin n :=
  if IsRecord T L v then v else T.parent v

/-- The unique record at the root of the bonsai tree containing `w`. -/
def bonsaiRoot {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (w : Fin n) : Fin n :=
  (cutParent T L)^[n] w

/-- The bonsai tree (connected component after cutting above all non-root records) rooted at `v`. -/
def bonsaiComponent {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (v : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => bonsaiRoot T L w = v)

/-- The number of bonsai trees of order `m` in the labeled rooted tree `(T, L)`. -/
def bonsaiCount {n : ℕ} (T : RootedTree n) (L : Equiv.Perm (Fin n)) (m : ℕ) : ℕ :=
  (Finset.univ.filter (fun v => IsRecord T L v ∧ (bonsaiComponent T L v).card = m)).card

/-- The expected number `E_m(T)` of bonsai trees of order `m` under a uniformly random
bijective labeling of `T`. -/
def expectedBonsaiCount {n : ℕ} (T : RootedTree n) (m : ℕ) : ℚ :=
  (∑ L : Equiv.Perm (Fin n), (bonsaiCount T L m : ℚ)) / (Nat.factorial n : ℚ)

/-- Two rooted trees share the same underlying unrooted tree with adjacent roots if their
undirected edge sets coincide and their roots are adjacent. -/
def SameUnrootedAdjacentRoots {n : ℕ} (T₁ T₂ : RootedTree n) : Prop :=
  T₁.root ≠ T₂.root ∧
  T₁.parent T₂.root = T₁.root ∧
  T₂.parent T₁.root = T₂.root ∧
  ∀ v : Fin n, v ≠ T₁.root → v ≠ T₂.root → T₁.parent v = T₂.parent v

/-- **Conjecture 6.9 of Lillo and Rosas (arXiv:2612.18870v1, p. 20):**
the sequence `m ↦ expectedBonsaiCount T m` is a complete invariant of rooted trees. -/
def LilloRosasConjecture6_9 : Prop :=
  ∀ {n : ℕ} (T₁ T₂ : RootedTree n),
    (∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m) → RootedIso T₁ T₂

/-- **Disproof of Conjecture 6.9 of Lillo and Rosas (arXiv:2612.18870v1, p. 20).** -/
theorem disprove_lillo_rosas_conj_6_9 : ¬ LilloRosasConjecture6_9 := by
  sorry

/-- Explicit 134-vertex counterexample: one unrooted tree with two adjacent non-isomorphic
rootings having identical expected bonsai counts at every order. -/
theorem counterexample_order_134 :
    ∃ (T₁ T₂ : RootedTree 134),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m := by
  sorry

/-- First infinite family: orders `134 + 18 * k` for every `k : ℕ`. -/
theorem counterexample_family_134_plus_18k (k : ℕ) :
    ∃ (T₁ T₂ : RootedTree (134 + 18 * k)),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m := by
  sorry

/-- Second infinite family: every order `n ≥ 164` with `n % 6 = 2`. -/
theorem counterexample_all_mod6_ge_164 (n : ℕ) (hn : 164 ≤ n) (hmod : n % 6 = 2) :
    ∃ (T₁ T₂ : RootedTree n),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m := by
  sorry

end Bonsai69
