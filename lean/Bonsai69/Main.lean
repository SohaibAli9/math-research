module

public import Mathlib.Algebra.BigOperators.Field
public import Bonsai69.Spec
public import Bonsai69.Poly
public import Bonsai69.TreeDef
public import Bonsai69.PermCount
public import Bonsai69.Combinatorics
public import Bonsai69.Embed

@[expose] public section

/-!
# Formal Disproof of Conjecture 6.9 of Lillo and Rosas (arXiv:2612.18870v1)

This file assembles the polynomial, permutation-counting, tree-combinatorics, and
embedding modules to prove:
- `expectedBonsaiCount_eq_betaInt`: exact equality between `expectedBonsaiCount T m`
  and the `z^m` coefficient of `betaInt (D'_node T)` for every finite rooted tree `T`.
- `counterexample_order_134`: explicit 134-vertex tree with two adjacent non-isomorphic
  rootings having identical expected bonsai counts at every order.
- `counterexample_family_134_plus_18k`: infinite family at every order `134 + 18 * k`.
- `counterexample_all_mod6_ge_164`: infinite family at every order `n ≥ 164` with `n % 6 = 2`.
- `disprove_lillo_rosas_conj_6_9`: `¬ LilloRosasConjecture6_9`.

Zero `sorry`, zero `native_decide`, standard axioms only.
-/

namespace Bonsai69

open scoped BigOperators
open Polynomial

/-- Linearity of `betaInt` over a finite sum. -/
private lemma betaInt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → PZPoly) :
    betaInt (∑ i ∈ s, f i) = ∑ i ∈ s, betaInt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [betaInt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, betaInt_add, ih, Finset.sum_insert ha]

/-- Exact value of `betaInt` on a single anchored-subtree monomial `z^|S| p^(d + |S| - 1) (1 - p)^b`. -/
private lemma betaInt_anchored_term (d m b : ℕ) :
    betaInt (zVar ^ m * pVar ^ d * (1 - pVar) ^ b) =
      Polynomial.C (((Nat.factorial d : ℚ) * (Nat.factorial b : ℚ)) /
        (Nat.factorial (d + b + 1) : ℚ)) * (Polynomial.X : ZPoly) ^ m := by
  have h1 :
      zVar ^ m * pVar ^ d * (1 - pVar) ^ b =
        Polynomial.C ((Polynomial.X : ZPoly) ^ m) * ((Polynomial.X : PZPoly) ^ d * (1 - Polynomial.X) ^ b) := by
    simp only [zVar, pVar, map_pow]
    ring
  rw [h1, betaInt_C_mul, betaInt_pow_mul_one_sub_pow, mul_comm]

/-- For every rooted tree `T` on `Fin n` and every order `m`, the expected number of bonsai
trees of order `m` equals the `z^m`-coefficient of `betaInt (D'_node T)`. -/
theorem expectedBonsaiCount_eq_betaInt {n : ℕ} (T : RootedTree n) (m : ℕ) :
    expectedBonsaiCount T m = (betaInt (D'_node T)).coeff m := by
  classical
  have hLHS :
      expectedBonsaiCount T m =
        ∑ v : Fin n,
          ∑ S ∈ (anchoredSubtrees T v).filter (fun S => S.card = m),
            ((Nat.factorial (depth T v + (S.card - 1)) : ℚ) * (Nat.factorial (boundary T S).card : ℚ)) /
              (Nat.factorial (depth T v + (S.card - 1) + (boundary T S).card + 1) : ℚ) := by
    unfold expectedBonsaiCount bonsaiCount
    have hsum_cast :
        (∑ L : Equiv.Perm (Fin n),
            (((Finset.univ.filter (fun v => IsRecord T L v ∧ (bonsaiComponent T L v).card = m)).card : ℕ) : ℚ)) =
          ∑ v : Fin n,
            ((Finset.univ.filter (fun L : Equiv.Perm (Fin n) =>
              IsRecord T L v ∧ (bonsaiComponent T L v).card = m)).card : ℚ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]
      rw [Finset.sum_comm]
    rw [hsum_cast, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hpart :
        (Finset.univ.filter (fun L : Equiv.Perm (Fin n) =>
            IsRecord T L v ∧ (bonsaiComponent T L v).card = m)).card =
          ∑ S ∈ (anchoredSubtrees T v).filter (fun S => S.card = m),
            (Finset.univ.filter (fun L : Equiv.Perm (Fin n) =>
              (∀ a ∈ strictAncestors T v ∪ S.erase v, L a < L v) ∧
              (∀ b ∈ boundary T S, L v < L b))).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext L
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          anchoredSubtrees]
        constructor
        · rintro ⟨hrec, hcard⟩
          refine ⟨bonsaiComponent T L v, ⟨?_, hcard⟩, ?_⟩
          · exact ((bonsaiComponent_iff_anchored T L v (bonsaiComponent T L v)).mp ⟨hrec, rfl⟩).1
          · exact ((bonsaiComponent_iff_anchored T L v (bonsaiComponent T L v)).mp ⟨hrec, rfl⟩).2
        · rintro ⟨S, ⟨hanch, hcard⟩, hlt, hgt⟩
          have hpair := (bonsaiComponent_iff_anchored T L v S).mpr ⟨hanch, hlt, hgt⟩
          exact ⟨hpair.1, hpair.2.symm ▸ hcard⟩
      · intro S₁ hS₁ S₂ hS₂ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro L hL₁ hL₂
        rw [Finset.mem_coe] at hS₁ hS₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, anchoredSubtrees] at hS₁ hS₂ hL₁ hL₂
        have h1 := ((bonsaiComponent_iff_anchored T L v S₁).mpr ⟨hS₁.1, hL₁.1, hL₁.2⟩).2
        have h2 := ((bonsaiComponent_iff_anchored T L v S₂).mpr ⟨hS₂.1, hL₂.1, hL₂.2⟩).2
        exact hne (h1.symm.trans h2)
    rw [hpart, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun S hS => ?_
    simp only [Finset.mem_filter, anchoredSubtrees, Finset.mem_univ, true_and] at hS
    rcases anchoredSubtree_disjoint T v S hS.1 with ⟨hvA, hvB, hAB, hcardA⟩
    rw [prob_perm_lt_and_gt v (strictAncestors T v ∪ S.erase v) (boundary T S) hvA hvB hAB, hcardA]
  have hRHS :
      (betaInt (D'_node T)).coeff m =
        ∑ v : Fin n,
          ∑ S ∈ (anchoredSubtrees T v).filter (fun S => S.card = m),
            ((Nat.factorial (depth T v + (S.card - 1)) : ℚ) * (Nat.factorial (boundary T S).card : ℚ)) /
              (Nat.factorial (depth T v + (S.card - 1) + (boundary T S).card + 1) : ℚ) := by
    unfold D'_node
    rw [betaInt_finset_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmul :
        pVar ^ depth T v * zVar * ∏ c ∈ children T v, P_node T c =
          ∑ S ∈ anchoredSubtrees T v,
            zVar ^ S.card * pVar ^ (depth T v + (S.card - 1)) * (1 - pVar) ^ (boundary T S).card := by
      rw [mul_assoc, P_node_eq_sum_anchored T v, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [pow_add]
      ring
    rw [hmul, betaInt_finset_sum, Polynomial.finsetSum_coeff]
    have hterm :
        ∀ S ∈ anchoredSubtrees T v,
          (betaInt (zVar ^ S.card * pVar ^ (depth T v + (S.card - 1)) *
              (1 - pVar) ^ (boundary T S).card)).coeff m =
            if S.card = m then
              ((Nat.factorial (depth T v + (S.card - 1)) : ℚ) * (Nat.factorial (boundary T S).card : ℚ)) /
                (Nat.factorial (depth T v + (S.card - 1) + (boundary T S).card + 1) : ℚ)
            else 0 := by
      intro S _
      rw [betaInt_anchored_term, Polynomial.coeff_C_mul_X_pow]
      by_cases h : m = S.card
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_filter]
  rw [hLHS, hRHS]

/-- Generic transport from any two forests `(f₁, f₂)` whose joined rootings differ in `P_tree`
and agree in `betaInt ∘ D'_tree`. Keeps `whnf` completely O(1) without expanding tree sizes. -/
private theorem pair_from_forests {f₁ f₂ : List RTree} {N : ℕ}
    (hsize : (RTree.node (RTree.node f₂ :: f₁)).size = N)
    (hPne : P_tree (.node (.node f₂ :: f₁)) ≠ P_tree (.node (.node f₁ :: f₂)))
    (hDeq : betaInt (D'_tree (.node (.node f₂ :: f₁))) = betaInt (D'_tree (.node (.node f₁ :: f₂)))) :
    ∃ (T₁ T₂ : RootedTree N),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m := by
  subst hsize
  obtain ⟨T₁, T₂, hadj, hP1, hP2, hD1, hD2⟩ := exists_adjacent_rootings f₁ f₂
  refine ⟨T₁, T₂, hadj, ?_, ?_⟩
  · intro hiso
    have hPeq := P_node_iso hiso
    rw [hP1, hP2] at hPeq
    exact hPne hPeq
  · intro m
    rw [expectedBonsaiCount_eq_betaInt, expectedBonsaiCount_eq_betaInt, hD1, hD2, hDeq]

/-- Forest of `k` leaves, of total order `k`. -/
def leafForest (k : ℕ) : List RTree := List.replicate k leafT

lemma leafForest_size (k : ℕ) : RForest.size (leafForest k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [leafForest, List.replicate_succ, RForest.size, leafT, RTree.size] at ih ⊢
    omega

/-- **Main Theorem (first infinite family):** For every `k : ℕ`, there exist two adjacent,
non-isomorphic rootings of the same unrooted tree of order `134 + 18 * k` with identical
expected bonsai counts at every order `m`. -/
theorem counterexample_family_134_plus_18k (k : ℕ) :
    ∃ (T₁ T₂ : RootedTree (134 + 18 * k)),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m := by
  let K := leafForest k
  have hsize : (WPlus K).size = 134 + 18 * k := by
    rw [WPlus_size, leafForest_size]
  exact pair_from_forests hsize (P_tree_W_ne K) (betaInt_D'_W_eq K)

/-- Explicit 134-vertex counterexample (`k = 0`). -/
theorem counterexample_order_134 :
    ∃ (T₁ T₂ : RootedTree 134),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m :=
  counterexample_family_134_plus_18k 0

/-- Second infinite family (Section 5 of `PROOF.md`): orders `164 + 18*k + 12*j`. -/
theorem counterexample_family_164_plus_18k_12j (k j : ℕ) :
    ∃ (T₁ T₂ : RootedTree (164 + 18 * k + 12 * j)),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m := by
  let K := leafForest k
  let J := leafForest j
  have hsize : (W2Plus K J).size = 164 + 18 * k + 12 * j := by
    rw [W2Plus_size, leafForest_size, leafForest_size]
  exact pair_from_forests hsize (P_tree_W2_ne K J) (betaInt_D'_W2_eq K J)

/-- **Corollary (Section 5 of `PROOF.md`):** Every order `n ≥ 164` with `n % 6 = 2` admits
two non-isomorphic adjacent rootings of one unrooted tree with identical expected bonsai counts. -/
theorem counterexample_all_mod6_ge_164 (n : ℕ) (hn : 164 ≤ n) (hmod : n % 6 = 2) :
    ∃ (T₁ T₂ : RootedTree n),
      SameUnrootedAdjacentRoots T₁ T₂ ∧
      ¬ RootedIso T₁ T₂ ∧
      ∀ m : ℕ, expectedBonsaiCount T₁ m = expectedBonsaiCount T₂ m := by
  by_cases h170 : n = 170
  · subst h170
    exact counterexample_family_134_plus_18k 2
  · have hstep : ∃ k j : ℕ, 164 + 18 * k + 12 * j = n := by
      have hdiv : (n - 164) % 6 = 0 := by omega
      set t := (n - 164) / 6
      have ht : n = 164 + 6 * t := by omega
      by_cases heven : t % 2 = 0
      · refine ⟨0, t / 2, ?_⟩; omega
      · have ht3 : 3 ≤ t := by omega
        refine ⟨1, (t - 3) / 2, ?_⟩; omega
    rcases hstep with ⟨k, j, rfl⟩
    exact counterexample_family_164_plus_18k_12j k j

/-- **Disproof of Conjecture 6.9 of Lillo and Rosas (arXiv:2612.18870v1, p. 20).** -/
theorem disprove_lillo_rosas_conj_6_9 : ¬ LilloRosasConjecture6_9 := by
  intro hconj
  obtain ⟨T₁, T₂, -, hne, heq⟩ := counterexample_order_134
  exact hne (hconj T₁ T₂ heq)

end Bonsai69
