module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Inductive rooted trees, root-percolation polynomials, and the Beta functional

This module implements the algebraic core of the disproof of Conjecture 6.9 of Lillo and Rosas
(arXiv:2612.18870v1):
- Inductive finite rooted trees `RTree` (with unordered forests represented as `List RTree`).
- The bivariate polynomials `P` and `D'` in `ℚ[z][p]` (with `x = z * p`, `y = 1 - p`, where `D'`
  is `D / p`, avoiding polynomial division).
- The purely rational linear functional `betaInt : ℚ[z][p] → ℚ[z]` sending `p^k ↦ 1/(k+1)`,
  avoiding real analysis and measure theory while matching exact finite permutation counts.
- Sections 2 through 5 of `PROOF.md`: for every forest `K`, the pair `(W_plus K, W_minus K)`
  satisfies `betaInt (D'_tree (W_plus K)) = betaInt (D'_tree (W_minus K))` and
  `P_tree (W_plus K) ≠ P_tree (W_minus K)`, and similarly for the second family `(W2_plus K J, W2_minus K J)`.
-/

namespace Bonsai69

open Polynomial

/-- Univariate polynomials in `z` over `ℚ`. -/
abbrev ZPoly := Polynomial ℚ

/-- Bivariate polynomials in `(p, z)` represented as `(ℚ[z])[p]`. -/
abbrev PZPoly := Polynomial ZPoly

/-- The indeterminate `p`. -/
noncomputable def pVar : PZPoly := Polynomial.X

/-- The boundary indeterminate `y = 1 - p`. -/
noncomputable def yVar : PZPoly := 1 - Polynomial.X

/-- The size indeterminate `z` embedded into `(ℚ[z])[p]`. -/
noncomputable def zVar : PZPoly := Polynomial.C Polynomial.X

/-- The inclusion indeterminate `x = z * p`. -/
noncomputable def xVar : PZPoly := zVar * pVar

/-- Inductive finite rooted trees (a root with a list of child subtrees). -/
inductive RTree : Type where
  | node (children : List RTree) : RTree
  deriving Repr

/- Number of vertices in a rooted tree and a rooted forest. -/
mutual
  def RTree.size : RTree → ℕ
    | .node cs => 1 + RForest.size cs

  def RForest.size : List RTree → ℕ
    | [] => 0
    | t :: ts => t.size + RForest.size ts
end

lemma RForest.size_append (f g : List RTree) :
    RForest.size (f ++ g) = RForest.size f + RForest.size g := by
  induction f with
  | nil => simp [RForest.size]
  | cons t ts ih => simp [RForest.size, ih, Nat.add_assoc]

/- Root-percolation polynomial `P_F(z*p, 1-p)` and scaled record polynomial `D'_F = D_F(z*p, 1-p)/p`. -/
mutual
  noncomputable def P_tree : RTree → PZPoly
    | .node cs => yVar + xVar * P_forest cs

  noncomputable def P_forest : List RTree → PZPoly
    | [] => 1
    | t :: ts => P_tree t * P_forest ts
end

mutual
  noncomputable def D'_tree : RTree → PZPoly
    | .node cs => zVar * P_forest cs + pVar * D'_forest cs

  noncomputable def D'_forest : List RTree → PZPoly
    | [] => 0
    | t :: ts => D'_tree t + D'_forest ts
end

lemma P_forest_append (f g : List RTree) :
    P_forest (f ++ g) = P_forest f * P_forest g := by
  induction f with
  | nil => simp [P_forest]
  | cons t ts ih => simp [P_forest, ih, mul_assoc]

lemma D'_forest_append (f g : List RTree) :
    D'_forest (f ++ g) = D'_forest f + D'_forest g := by
  induction f with
  | nil => simp [D'_forest]
  | cons t ts ih => simp [D'_forest, ih, add_assoc]

/-! ### Purely rational Beta linear functional -/

/-- Rational integration on `[0, 1]` with respect to `p`: sends `∑ k, c_k p^k` to
`∑ k, (1 / (k + 1)) • c_k`. -/
noncomputable def betaInt (f : PZPoly) : ZPoly :=
  f.sum fun k c => ((1 : ℚ) / ((k + 1 : ℕ) : ℚ)) • c

lemma betaInt_zero : betaInt 0 = 0 := by
  simp [betaInt]

lemma betaInt_add (f g : PZPoly) : betaInt (f + g) = betaInt f + betaInt g := by
  unfold betaInt
  refine Polynomial.sum_add_index _ _ _ (fun k => ?_) (fun k a b => ?_)
  · simp
  · rw [smul_add]

lemma betaInt_neg (f : PZPoly) : betaInt (-f) = -betaInt f := by
  have h := betaInt_add f (-f)
  rw [add_neg_cancel, betaInt_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma betaInt_sub (f g : PZPoly) : betaInt (f - g) = betaInt f - betaInt g := by
  rw [sub_eq_add_neg, betaInt_add, betaInt_neg, ← sub_eq_add_neg]

lemma betaInt_C_mul (q : ZPoly) (f : PZPoly) : betaInt (Polynomial.C q * f) = q * betaInt f := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [mul_add, betaInt_add, ih₁, ih₂, betaInt_add, mul_add]
  | monomial n c =>
    rw [Polynomial.C_mul_monomial]
    simp only [betaInt]
    by_cases hq : q * c = 0
    · rw [hq, Polynomial.monomial_zero_right, Polynomial.sum_zero_index]
      by_cases hc : c = 0
      · simp [hc]
      · rw [Polynomial.sum_monomial_index _ _ (by simp)]
        rw [mul_smul_comm, hq, smul_zero]
    · have hc : c ≠ 0 := by intro h; apply hq; simp [h]
      rw [Polynomial.sum_monomial_index _ _ (by simp)]
      rw [Polynomial.sum_monomial_index _ _ (by simp)]
      rw [mul_smul_comm]

lemma betaInt_monomial (k : ℕ) (c : ZPoly) :
    betaInt (Polynomial.monomial k c) = ((1 : ℚ) / ((k + 1 : ℕ) : ℚ)) • c := by
  unfold betaInt
  exact Polynomial.sum_monomial_index _ _ (by simp)

lemma betaInt_X_pow (a : ℕ) :
    betaInt ((Polynomial.X : PZPoly) ^ a) = Polynomial.C ((1 : ℚ) / ((a + 1 : ℕ) : ℚ)) := by
  rw [Polynomial.X_pow_eq_monomial, betaInt_monomial]
  simp [Polynomial.smul_eq_C_mul]

/-- Exact Beta formula for `betaInt`: `∫_0^1 p^a (1 - p)^b dp = a! b! / (a + b + 1)!`. -/
theorem betaInt_pow_mul_one_sub_pow (a b : ℕ) :
    betaInt ((Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ b) =
      Polynomial.C (((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ)) /
        (Nat.factorial (a + b + 1) : ℚ)) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    rw [betaInt_X_pow]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have ha : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have ha1 : ((a : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    have hsplit :
        (Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ (b + 1) =
        (Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ b -
        (Polynomial.X : PZPoly) ^ (a + 1) * (1 - Polynomial.X) ^ b := by
      ring
    rw [hsplit, betaInt_sub, ih a, ih (a + 1), ← map_sub]
    congr 1
    have h1 : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
    have h2 : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
    rw [h1, h2, Nat.factorial_succ (a + b + 1), Nat.factorial_succ b, Nat.factorial_succ a]
    push_cast
    have hfa : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
    have hfb : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
    have hfab : (Nat.factorial (a + b + 1) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + b + 1))
    have hpos : ((a + b + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- The symmetry cancellation `∫_0^1 p^a (1 - p)^a (1 - 2p) dp = 0`. -/
theorem betaInt_symm_zero (a : ℕ) :
    betaInt ((Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ a * (1 - 2 * Polynomial.X)) = 0 := by
  have hsplit :
      (Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ a * (1 - 2 * Polynomial.X) =
      (Polynomial.X : PZPoly) ^ a * (1 - Polynomial.X) ^ (a + 1) -
      (Polynomial.X : PZPoly) ^ (a + 1) * (1 - Polynomial.X) ^ a := by
    ring
  rw [hsplit, betaInt_sub, betaInt_pow_mul_one_sub_pow, betaInt_pow_mul_one_sub_pow]
  have hidx : a + (a + 1) + 1 = a + 1 + a + 1 := by omega
  rw [hidx, mul_comm (Nat.factorial a : ℚ) (Nat.factorial (a + 1) : ℚ), sub_self]

/-! ### Sections 2, 3, and 4 of `PROOF.md`: explicit counterexample family -/

/-- A leaf `L = B(∅)`. -/
def leafT : RTree := .node []

/-- A two-vertex path `Q = B(L)`. -/
def path2T : RTree := .node [leafT]

/-- Input forests `H, S, T` parameterized by an arbitrary forest `K`. -/
def forestH (K : List RTree) : List RTree :=
  [leafT, .node (path2T :: K)]

def forestS (K : List RTree) : List RTree :=
  [leafT, leafT, .node (path2T :: K)]

def forestT (K : List RTree) : List RTree :=
  [path2T, .node (leafT :: leafT :: K)]

/-- The three seed forests `F₁, F₂, F₃` of order `6 + |K|`. -/
def seedF1 (K : List RTree) : List RTree := [.node (forestS K)]
def seedF2 (K : List RTree) : List RTree := [leafT, .node (forestH K)]
def seedF3 (K : List RTree) : List RTree := [.node (forestT K)]

lemma seedF1_size (K : List RTree) : RForest.size (seedF1 K) = 6 + RForest.size K := by
  simp [seedF1, forestS, leafT, path2T, RTree.size, RForest.size]; omega

lemma seedF2_size (K : List RTree) : RForest.size (seedF2 K) = 6 + RForest.size K := by
  simp [seedF2, forestH, leafT, path2T, RTree.size, RForest.size]; omega

lemma seedF3_size (K : List RTree) : RForest.size (seedF3 K) = 6 + RForest.size K := by
  simp [seedF3, forestT, leafT, path2T, RTree.size, RForest.size]; omega

/-- Cell `(i, j)` of the 3x3 forest array `G` parameterized by `C, E, K`.
For the primary family (`134 + 18k`), `C = [leafT]` and `E = []`. -/
def cellG (C E K : List RTree) (i j : Fin 3) : List RTree :=
  let Fj := match j with
    | ⟨0, _⟩ => seedF1 K
    | ⟨1, _⟩ => seedF2 K
    | ⟨2, _⟩ => seedF3 K
  match i with
  | ⟨0, _⟩ => Fj
  | ⟨1, _⟩ => [.node (C ++ Fj)]
  | ⟨2, _⟩ => [.node (E ++ Fj)]

/-- Branch `R_σ = B(G_{0,j0} ++ G_{1,j1} ++ G_{2,j2})`. -/
def branchR (C E K : List RTree) (j0 j1 j2 : Fin 3) : RTree :=
  .node (cellG C E K 0 j0 ++ cellG C E K 1 j1 ++ cellG C E K 2 j2)

/-- Even-parity forest `V_+` (permutations `012, 120, 201`). -/
def forestVPlus (C E K : List RTree) : List RTree :=
  [branchR C E K 0 1 2, branchR C E K 1 2 0, branchR C E K 2 0 1]

/-- Odd-parity forest `V_-` (permutations `021, 102, 210`). -/
def forestVMinus (C E K : List RTree) : List RTree :=
  [branchR C E K 0 2 1, branchR C E K 1 0 2, branchR C E K 2 1 0]

/-- The two halves `U_+ = B(V_+)` and `U_- = B(V_-)`. -/
def treeUPlus (C E K : List RTree) : RTree := .node (forestVPlus C E K)
def treeUMinus (C E K : List RTree) : RTree := .node (forestVMinus C E K)

/-- The two adjacent rootings `W_+ = B(U_- :: V_+)` and `W_- = B(U_+ :: V_-)` of the
same unrooted tree. -/
def treeWPlus (C E K : List RTree) : RTree := .node (treeUMinus C E K :: forestVPlus C E K)
def treeWMinus (C E K : List RTree) : RTree := .node (treeUPlus C E K :: forestVMinus C E K)

/-- Primary family (`134 + 18k`): `C = [leafT]`, `E = []`. -/
def WPlus (K : List RTree) : RTree := treeWPlus [leafT] [] K
def WMinus (K : List RTree) : RTree := treeWMinus [leafT] [] K

/-- Size of `treeWPlus C E K` and `treeWMinus C E K`. -/
lemma treeWPlus_size (C E K : List RTree) :
    (treeWPlus C E K).size = 134 + 18 * RForest.size K + 6 * (RForest.size C + RForest.size E) - 6 := by
  simp only [treeWPlus, treeUMinus, forestVPlus, forestVMinus, branchR, cellG,
    RTree.size, RForest.size, RForest.size_append, seedF1_size, seedF2_size, seedF3_size]
  omega

lemma treeWMinus_size (C E K : List RTree) :
    (treeWMinus C E K).size = 134 + 18 * RForest.size K + 6 * (RForest.size C + RForest.size E) - 6 := by
  simp only [treeWMinus, treeUPlus, forestVPlus, forestVMinus, branchR, cellG,
    RTree.size, RForest.size, RForest.size_append, seedF1_size, seedF2_size, seedF3_size]
  omega

lemma WPlus_size (K : List RTree) : (WPlus K).size = 134 + 18 * RForest.size K := by
  have h := treeWPlus_size [leafT] [] K
  simp only [RForest.size, leafT, RTree.size] at h
  exact h

lemma WMinus_size (K : List RTree) : (WMinus K).size = 134 + 18 * RForest.size K := by
  have h := treeWMinus_size [leafT] [] K
  simp only [RForest.size, leafT, RTree.size] at h
  exact h

/-- Purely algebraic core identity (Section 3 of `PROOF.md`) over any commutative ring `R`:
avoiding nested tree expansion lets `ring` close this in milliseconds. -/
private lemma generic_V_diff {R : Type*} [CommRing R] (x y pC pE a1 a2 a3 : R) :
    let u012 := a1 * (y + x * pC * a2) * (y + x * pE * a3)
    let u120 := a2 * (y + x * pC * a3) * (y + x * pE * a1)
    let u201 := a3 * (y + x * pC * a1) * (y + x * pE * a2)
    let u021 := a1 * (y + x * pC * a3) * (y + x * pE * a2)
    let u102 := a2 * (y + x * pC * a1) * (y + x * pE * a3)
    let u210 := a3 * (y + x * pC * a2) * (y + x * pE * a1)
    (y + x * u012) * (y + x * u120) * (y + x * u201) -
      (y + x * u021) * (y + x * u102) * (y + x * u210) =
    x ^ 3 * y ^ 4 * (pC - pE) * (a2 - a1) * (a3 - a1) * (a3 - a2) := by
  intro u012 u120 u201 u021 u102 u210
  have he1 : (u012 + u120 + u201) - (u021 + u102 + u210) = 0 := by
    dsimp only [u012, u120, u201, u021, u102, u210]; ring
  have he3 : u012 * u120 * u201 - u021 * u102 * u210 = 0 := by
    dsimp only [u012, u120, u201, u021, u102, u210]; ring
  have he2 :
      (u012 * u120 + u120 * u201 + u201 * u012) -
        (u021 * u102 + u102 * u210 + u210 * u021) =
      x * y ^ 3 * (pC - pE) * (a2 - a1) * (a3 - a1) * (a3 - a2) := by
    dsimp only [u012, u120, u201, u021, u102, u210]; ring
  have hexp :
      (y + x * u012) * (y + x * u120) * (y + x * u201) -
        (y + x * u021) * (y + x * u102) * (y + x * u210) =
      x * y ^ 2 * ((u012 + u120 + u201) - (u021 + u102 + u210)) +
      x ^ 2 * y * ((u012 * u120 + u120 * u201 + u201 * u012) -
        (u021 * u102 + u102 * u210 + u210 * u021)) +
      x ^ 3 * (u012 * u120 * u201 - u021 * u102 * u210) := by ring
  rw [hexp, he1, he2, he3]
  ring

private lemma seed_diffs (K : List RTree) :
    P_forest (seedF2 K) - P_forest (seedF1 K) = yVar * (xVar + yVar - 1) ∧
    P_forest (seedF3 K) - P_forest (seedF1 K) = -xVar * yVar ^ 2 * (xVar + yVar - 1) ∧
    P_forest (seedF3 K) - P_forest (seedF2 K) = -yVar * (xVar + yVar - 1) * (1 + xVar * yVar) := by
  simp only [seedF1, seedF2, seedF3, forestS, forestH, forestT, path2T, leafT, P_tree, P_forest]
  refine ⟨by ring, by ring, by ring⟩

private lemma P_forestV_diff (C E K : List RTree) :
    P_forest (forestVPlus C E K) - P_forest (forestVMinus C E K) =
      xVar ^ 4 * yVar ^ 8 * (xVar + yVar - 1) ^ 3 * (P_forest C - P_forest E) * (1 + xVar * yVar) := by
  have hV :
      P_forest (forestVPlus C E K) - P_forest (forestVMinus C E K) =
        xVar ^ 3 * yVar ^ 4 * (P_forest C - P_forest E) *
          (P_forest (seedF2 K) - P_forest (seedF1 K)) *
          (P_forest (seedF3 K) - P_forest (seedF1 K)) *
          (P_forest (seedF3 K) - P_forest (seedF2 K)) := by
    have hg := generic_V_diff xVar yVar (P_forest C) (P_forest E)
      (P_forest (seedF1 K)) (P_forest (seedF2 K)) (P_forest (seedF3 K))
    simpa only [forestVPlus, forestVMinus, branchR, cellG, P_tree, P_forest, P_forest_append,
      mul_one, mul_assoc] using hg
  rcases seed_diffs K with ⟨h21, h31, h32⟩
  rw [hV, h21, h31, h32]
  ring

/-- Key algebraic lemma for Sections 2–4: closed form of `P_tree (treeWPlus C E K) - P_tree (treeWMinus C E K)`. -/
theorem P_diff_treeW (C E K : List RTree) :
    P_tree (treeWPlus C E K) - P_tree (treeWMinus C E K) =
      xVar ^ 5 * yVar ^ 8 * (xVar + yVar - 1) ^ 3 * (P_forest C - P_forest E) * (1 + xVar * yVar) * yVar := by
  have hstep :
      P_tree (treeWPlus C E K) - P_tree (treeWMinus C E K) =
        xVar * yVar * (P_forest (forestVPlus C E K) - P_forest (forestVMinus C E K)) := by
    simp only [treeWPlus, treeWMinus, treeUPlus, treeUMinus, P_tree, P_forest]
    ring
  rw [hstep, P_forestV_diff]
  ring

/-- Key algebraic lemma: `D'_forest (forestVPlus C E K) = D'_forest (forestVMinus C E K)`. -/
theorem D'_forestV_eq (C E K : List RTree) :
    D'_forest (forestVPlus C E K) = D'_forest (forestVMinus C E K) := by
  simp only [forestVPlus, forestVMinus, branchR, cellG,
    D'_tree, D'_forest, D'_forest_append, P_tree, P_forest, P_forest_append]
  set pC := P_forest C
  set pE := P_forest E
  set a1 := P_forest (seedF1 K)
  set a2 := P_forest (seedF2 K)
  set a3 := P_forest (seedF3 K)
  set d1 := D'_forest (seedF1 K)
  set d2 := D'_forest (seedF2 K)
  set d3 := D'_forest (seedF3 K)
  set dC := D'_forest C
  set dE := D'_forest E
  ring

/-- Key algebraic lemma for Sections 2–4: closed form of `D'_tree (treeWPlus C E K) - D'_tree (treeWMinus C E K)`. -/
theorem D'_diff_treeW (C E K : List RTree) :
    D'_tree (treeWPlus C E K) - D'_tree (treeWMinus C E K) =
      (yVar - pVar) * zVar ^ 5 * pVar ^ 4 * yVar ^ 8 *
        (xVar + yVar - 1) ^ 3 * (P_forest C - P_forest E) * (1 + xVar * yVar) := by
  have hD : D'_forest (forestVPlus C E K) = D'_forest (forestVMinus C E K) := D'_forestV_eq C E K
  have hW :
      D'_tree (treeWPlus C E K) - D'_tree (treeWMinus C E K) =
        (yVar - pVar) * zVar * (P_forest (forestVPlus C E K) - P_forest (forestVMinus C E K)) := by
    simp only [treeWPlus, treeWMinus, treeUPlus, treeUMinus, D'_tree, D'_forest, P_tree, P_forest]
    rw [hD]
    ring
  rw [hW, P_forestV_diff]
  simp only [xVar]
  ring

/-- Specialized `D'` difference for the primary family `(WPlus K, WMinus K)`. -/
theorem D'_diff_W (K : List RTree) :
    D'_tree (WPlus K) - D'_tree (WMinus K) =
      zVar ^ 5 * (zVar - 1) ^ 4 *
        (pVar ^ 8 * (1 - pVar) ^ 8 * (1 - 2 * pVar) +
         zVar * (pVar ^ 9 * (1 - pVar) ^ 9 * (1 - 2 * pVar))) := by
  unfold WPlus WMinus
  rw [D'_diff_treeW]
  simp only [P_forest, P_tree, leafT, xVar, yVar, pVar, zVar]
  ring

/-- **Main algebraic equality:** for every forest `K`, `betaInt (D'_tree (WPlus K)) = betaInt (D'_tree (WMinus K))`. -/
theorem betaInt_D'_W_eq (K : List RTree) :
    betaInt (D'_tree (WPlus K)) = betaInt (D'_tree (WMinus K)) := by
  apply sub_eq_zero.mp
  rw [← betaInt_sub, D'_diff_W]
  have hfactor :
      zVar ^ 5 * (zVar - 1) ^ 4 *
        (pVar ^ 8 * (1 - pVar) ^ 8 * (1 - 2 * pVar) +
         zVar * (pVar ^ 9 * (1 - pVar) ^ 9 * (1 - 2 * pVar))) =
      Polynomial.C (Polynomial.X ^ 5 * (Polynomial.X - 1) ^ 4) *
        (Polynomial.X ^ 8 * (1 - Polynomial.X) ^ 8 * (1 - 2 * Polynomial.X)) +
      Polynomial.C (Polynomial.X ^ 6 * (Polynomial.X - 1) ^ 4) *
        (Polynomial.X ^ 9 * (1 - Polynomial.X) ^ 9 * (1 - 2 * Polynomial.X)) := by
    simp only [zVar, pVar, map_mul, map_pow, map_sub, map_one]
    ring
  rw [hfactor, betaInt_add, betaInt_C_mul, betaInt_C_mul,
    betaInt_symm_zero 8, betaInt_symm_zero 9]
  simp

/-- **Main algebraic non-equality:** for every forest `K`, `P_tree (WPlus K) ≠ P_tree (WMinus K)`. -/
theorem P_tree_W_ne (K : List RTree) : P_tree (WPlus K) ≠ P_tree (WMinus K) := by
  intro heq
  have hdiff : P_tree (WPlus K) - P_tree (WMinus K) = 0 := sub_eq_zero.mpr heq
  unfold WPlus WMinus at hdiff
  rw [P_diff_treeW] at hdiff
  have heval := congrArg (fun f : PZPoly => (f.eval (Polynomial.C (1 / 2 : ℚ))).eval (2 : ℚ)) hdiff
  simp only [P_forest, P_tree, leafT, xVar, yVar, pVar, zVar,
    eval_zero, eval_one, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at heval
  norm_num at heval

/-- Second family (Section 5 of `PROOF.md`): `C = [B(L B(J))]`, `E = [B(B(LJ))]`. -/
def forestC2 (J : List RTree) : List RTree := [.node [leafT, .node J]]
def forestE2 (J : List RTree) : List RTree := [.node [.node (leafT :: J)]]

def W2Plus (K J : List RTree) : RTree := treeWPlus (forestC2 J) (forestE2 J) K
def W2Minus (K J : List RTree) : RTree := treeWMinus (forestC2 J) (forestE2 J) K

lemma W2Plus_size (K J : List RTree) :
    (W2Plus K J).size = 164 + 18 * RForest.size K + 12 * RForest.size J := by
  have h := treeWPlus_size (forestC2 J) (forestE2 J) K
  simp only [W2Plus, forestC2, forestE2, RForest.size, RTree.size, leafT] at h ⊢
  omega

lemma W2Minus_size (K J : List RTree) :
    (W2Minus K J).size = 164 + 18 * RForest.size K + 12 * RForest.size J := by
  have h := treeWMinus_size (forestC2 J) (forestE2 J) K
  simp only [W2Minus, forestC2, forestE2, RForest.size, RTree.size, leafT] at h ⊢
  omega

theorem betaInt_D'_W2_eq (K J : List RTree) :
    betaInt (D'_tree (W2Plus K J)) = betaInt (D'_tree (W2Minus K J)) := by
  apply sub_eq_zero.mp
  rw [← betaInt_sub]
  unfold W2Plus W2Minus
  rw [D'_diff_treeW]
  have hCE : P_forest (forestC2 J) - P_forest (forestE2 J) = xVar * yVar * (xVar + yVar - 1) := by
    simp only [forestC2, forestE2, P_forest, P_tree, leafT]
    ring
  rw [hCE]
  have hfactor :
      (yVar - pVar) * zVar ^ 5 * pVar ^ 4 * yVar ^ 8 * (xVar + yVar - 1) ^ 3 *
        (xVar * yVar * (xVar + yVar - 1)) * (1 + xVar * yVar) =
      Polynomial.C (Polynomial.X ^ 6 * (Polynomial.X - 1) ^ 4) *
        (Polynomial.X ^ 9 * (1 - Polynomial.X) ^ 9 * (1 - 2 * Polynomial.X)) +
      Polynomial.C (Polynomial.X ^ 7 * (Polynomial.X - 1) ^ 4) *
        (Polynomial.X ^ 10 * (1 - Polynomial.X) ^ 10 * (1 - 2 * Polynomial.X)) := by
    simp only [xVar, yVar, pVar, zVar, map_mul, map_pow, map_sub, map_one]
    ring
  rw [hfactor, betaInt_add, betaInt_C_mul, betaInt_C_mul,
    betaInt_symm_zero 9, betaInt_symm_zero 10]
  simp

theorem P_tree_W2_ne (K J : List RTree) : P_tree (W2Plus K J) ≠ P_tree (W2Minus K J) := by
  intro heq
  have hdiff : P_tree (W2Plus K J) - P_tree (W2Minus K J) = 0 := sub_eq_zero.mpr heq
  unfold W2Plus W2Minus at hdiff
  rw [P_diff_treeW] at hdiff
  have hCE : P_forest (forestC2 J) - P_forest (forestE2 J) = xVar * yVar * (xVar + yVar - 1) := by
    simp only [forestC2, forestE2, P_forest, P_tree, leafT]
    ring
  rw [hCE] at hdiff
  have heval := congrArg (fun f : PZPoly => (f.eval (Polynomial.C (1 / 2 : ℚ))).eval (2 : ℚ)) hdiff
  simp only [xVar, yVar, pVar, zVar,
    eval_zero, eval_one, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at heval
  norm_num at heval

end Bonsai69
