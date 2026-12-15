module

public import Kourovka2052.Spec
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Maschke
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed

@[expose] public section

/-!
# Complex Character Theory Core for Kourovka Notebook Problem 20.52

This file develops the finite-group complex character theory required for the disproof of
Kourovka Notebook Problem 20.52 (`PROOF.md` §§1, 5.1 and `SOLVABILITY.md` §1):

1. **Irreducible complex characters** via the Wedderburn–Artin decomposition of `ℂ[G]`:
   - indexed by `Fin (classNum G)` with degrees `irrepDeg G i > 0`,
   - pairwise non-isomorphic irreducible representations `irrepRep G i` and characters `irrepChar G i`,
   - `sum_sq_irrepDeg`: `∑ i, (irrepDeg G i)^2 = Nat.card G`,
   - `sum_irrepDeg_mul_irrepChar`: regular character decomposition,
   - `irrepChar_orthonormal`: Schur orthogonality,
   - `exists_unique_irrep_of_isIrreducible`: completeness of `irrepRep G`,
   - `isIntegral_classSum_scalar`: class-sum central scalars are algebraic integers,
   - `irrepDeg_dvd_card`: `irrepDeg G i ∣ Nat.card G`.
2. **Burnside's odd-order congruences**:
   - `sixteen_dvd_card_sub_classNum`,
   - `fortyeight_dvd_card_sub_classNum`.
3. **Burnside's `p^a`-class-size theorem** for nonabelian simple groups:
   - `not_prime_pow_conjClass_card_of_isSimpleGroup`.
4. **Brauer's permutation lemma and invariant character lower bound**:
   - `card_fixed_conjClasses_eq_card_fixed_irreps`,
   - `card_quotient_le_card_fixed_conjClasses`,
   - `card_quotient_le_card_fixed_conjClasses_conj`.
-/

namespace Kourovka2052

open scoped MonoidAlgebra BigOperators IntermediateField
open Module LinearMap

section HelperAlgebra

/-- A matrix over a commutative ring that commutes with every matrix is a scalar matrix. -/
lemma mem_center_matrix_iff {m : ℕ} [NeZero m] {R : Type*} [CommRing R]
    (A : Matrix (Fin m) (Fin m) R) :
    A ∈ Subalgebra.center R (Matrix (Fin m) (Fin m) R) ↔
      ∃ c : R, A = Matrix.scalar (Fin m) c := by
  constructor
  · intro hA
    rw [Subalgebra.mem_center_iff] at hA
    refine ⟨A 0 0, ?_⟩
    ext r s
    by_cases hrs : r = s
    · subst hrs
      have hcomm := hA (Matrix.single r 0 (1 : R))
      have h_rs := congr_fun (congr_fun hcomm r) 0
      simp only [Matrix.mul_apply, Matrix.single_apply] at h_rs
      simp only [true_and, ite_mul, one_mul, zero_mul, Finset.mem_univ, ↓reduceIte, mul_ite,
        mul_one, mul_zero, and_true, Finset.sum_ite_eq] at h_rs
      simp [Matrix.scalar_apply, h_rs.symm]
    · have hcomm2 := hA (Matrix.single s s (1 : R))
      have h_rs2 := congr_fun (congr_fun hcomm2 r) s
      simp only [Matrix.mul_apply, Matrix.single_apply] at h_rs2
      have hne : s ≠ r := Ne.symm hrs
      simp only [hne, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero, and_true,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ] at h_rs2
      simp [Matrix.scalar_apply, hrs, h_rs2.symm]
  · rintro ⟨c, rfl⟩
    rw [Subalgebra.mem_center_iff]
    intro B
    exact (Matrix.scalar_comm c (Commute.all _) B).symm

/-- Trace of left multiplication by a matrix `A` on `Matrix (Fin m) (Fin m) R` equals
`m * Matrix.trace A`. -/
lemma trace_mulLeft_matrix {m : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin m) (Fin m) R) :
    LinearMap.trace R (Matrix (Fin m) (Fin m) R) (LinearMap.mulLeft R A) =
      (m : R) * Matrix.trace A := by
  let b : Basis (Fin m × Fin m) R (Matrix (Fin m) (Fin m) R) :=
    Matrix.stdBasis R (Fin m) (Fin m)
  rw [LinearMap.trace_eq_matrix_trace R b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, b]
  rw [Fintype.sum_prod_type_right]
  have hterm : ∀ j i : Fin m,
      ((Matrix.stdBasis R (Fin m) (Fin m)).repr (A * Matrix.single i j 1)) (i, j) = A i i := by
    intro j i
    change (A * Matrix.single i j (1 : R)) i j = A i i
    simp [Matrix.mul_apply, Matrix.single_apply]
  have h1 : ∑ j : Fin m, ∑ i : Fin m,
      ((Matrix.stdBasis R (Fin m) (Fin m)).repr
        (LinearMap.mulLeft R A (Matrix.stdBasis R (Fin m) (Fin m) (i, j)))) (i, j) =
      ∑ _j : Fin m, ∑ i : Fin m, A i i := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simpa [Matrix.stdBasis_eq_single] using hterm j i
  rw [h1]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- Trace of left multiplication on a finite product of algebras is the sum of the component
traces. -/
lemma trace_mulLeft_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    {A : ι → Type*} [∀ i, Ring (A i)] [∀ i, Algebra R (A i)]
    [∀ i, Module.Free R (A i)] [∀ i, Module.Finite R (A i)]
    (a : ∀ i, A i) :
    LinearMap.trace R (∀ i, A i) (LinearMap.mulLeft R a) =
      ∑ i : ι, LinearMap.trace R (A i) (LinearMap.mulLeft R (a i)) := by
  let φ : (∀ i, A i) →ₗ[R] (∀ i, A i) := LinearMap.mulLeft R a
  have hφ : φ = ∑ i : ι, (LinearMap.single R A i).comp
      ((LinearMap.mulLeft R (a i)).comp (LinearMap.proj i)) := by
    ext x j
    simp [φ]
  rw [show LinearMap.mulLeft R a = φ from rfl, hφ, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  have hcomp : ((LinearMap.mulLeft R (a i)).comp (LinearMap.proj (R := R) (φ := A) i)).comp
      (LinearMap.single R A i) = LinearMap.mulLeft R (a i) := by
    ext x
    simp
  exact congrArg (LinearMap.trace R (A i)) hcomp

/-- Trace of left multiplication by `MonoidAlgebra.single g 1` on `ℂ[G]` is `|G|` if `g = 1`
and `0` otherwise. -/
lemma trace_mulLeft_single_monoidAlgebra {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    LinearMap.trace ℂ (MonoidAlgebra ℂ G)
      (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ))) =
      if g = 1 then (Nat.card G : ℂ) else 0 := by
  let b := MonoidAlgebra.basis G ℂ
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, b]
  have hcoeff : ∀ x : G,
      ((MonoidAlgebra.basis G ℂ).repr
        (LinearMap.mulLeft ℂ (MonoidAlgebra.single g (1 : ℂ))
          (MonoidAlgebra.basis G ℂ x))) x = if g = 1 then (1 : ℂ) else 0 := by
    intro x
    change (MonoidAlgebra.single g (1 : ℂ) * MonoidAlgebra.single x (1 : ℂ)).coeff x = _
    rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp
  simp_rw [hcoeff]
  by_cases hg : g = 1
  · rw [ite_eq_left_iff.mpr (fun h => absurd hg h), ite_eq_left_iff.mpr (fun h => absurd hg h),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  · simp [hg]

/-- An element `z ∈ ℂ[G]` is central iff its coefficients are constant on conjugacy classes. -/
lemma mem_center_monoidAlgebra_iff {G : Type*} [Group G] (z : MonoidAlgebra ℂ G) :
    z ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) ↔ ∀ a b : G, IsConj a b → z.coeff a = z.coeff b := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hz a b hab
    rw [isConj_iff] at hab
    obtain ⟨c, rfl⟩ := hab
    have hcomm := hz (MonoidAlgebra.single c (1 : ℂ))
    have hmul : MonoidAlgebra.single c (1 : ℂ) * z * MonoidAlgebra.single c⁻¹ (1 : ℂ) = z := by
      rw [hcomm, mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, one_mul]
      change z * 1 = z
      exact mul_one z
    have hc := congrArg (fun u : MonoidAlgebra ℂ G => u.coeff (c * a * c⁻¹)) hmul
    have hcalc : (MonoidAlgebra.single c (1 : ℂ) * z * MonoidAlgebra.single c⁻¹ (1 : ℂ)).coeff
        (c * a * c⁻¹) = z.coeff a := by
      rw [mul_assoc]
      rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := a * c⁻¹)]
      · rw [one_mul]
        rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (m₂ := a)]
        · rw [mul_one]
        · intro m' _
          exact ⟨fun h => mul_right_cancel h, fun h => by rw [h]⟩
      · intro m' _
        exact ⟨fun h => mul_left_cancel (a := c) (by simpa [mul_assoc] using h),
          fun h => by rw [h, mul_assoc]⟩
    rw [hcalc] at hc
    exact hc
  · intro hz y
    classical
    rw [← y.sum_coeff_single]
    rw [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hsingle : MonoidAlgebra.single c (y.coeff c) =
        y.coeff c • MonoidAlgebra.single c (1 : ℂ) := by
      simp [MonoidAlgebra.smul_single]
    rw [hsingle, smul_mul_assoc, mul_smul_comm]
    congr 1
    ext g
    have hl : (MonoidAlgebra.single c (1 : ℂ) * z).coeff g = z.coeff (c⁻¹ * g) := by
      rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff (m₂ := c⁻¹ * g)]
      · rw [one_mul]
      · intro m' _
        exact ⟨fun h => by rw [← h, inv_mul_cancel_left], fun h => by rw [h, mul_inv_cancel_left]⟩
    have hr : (z * MonoidAlgebra.single c (1 : ℂ)).coeff g = z.coeff (g * c⁻¹) := by
      rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (m₂ := g * c⁻¹)]
      · rw [mul_one]
      · intro m' _
        exact ⟨fun h => by rw [← h, mul_inv_cancel_right], fun h => by rw [h, inv_mul_cancel_right]⟩
    rw [hl, hr]
    apply hz
    rw [isConj_iff]
    exact ⟨c, by group⟩

/-- Linear equivalence between `Subalgebra.center ℂ ℂ[G]` and complex class functions
`ConjClasses G → ℂ`. -/
noncomputable def centerMonoidAlgebraEquiv {G : Type*} [Group G] [Finite G] :
    Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₗ[ℂ] (ConjClasses G → ℂ) :=
  letI : Fintype G := Fintype.ofFinite G
  { toFun := fun z c => Quotient.liftOn c (fun g => z.1.coeff g)
      (fun a b hab => (mem_center_monoidAlgebra_iff z.1).mp z.2 a b hab)
    map_add' := fun z w => by
      ext c
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
      rfl
    map_smul' := fun r z => by
      ext c
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
      rfl
    invFun := fun f =>
      ⟨MonoidAlgebra.coeffEquiv.symm (Finsupp.equivFunOnFinite.symm (fun g => f (ConjClasses.mk g))),
        (mem_center_monoidAlgebra_iff _).mpr fun a b hab => by
          change f (ConjClasses.mk a) = f (ConjClasses.mk b)
          rw [ConjClasses.mk_eq_mk_iff_isConj.mpr hab]⟩
    left_inv := fun z => by
      ext g
      rfl
    right_inv := fun f => by
      ext c
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
      rfl }

/-- Linear equivalence between the center of a finite product of matrix algebras
`Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ` (with `d i ≠ 0`) and `Fin n → ℂ`. -/
noncomputable def centerPiMatrixEquiv {n : ℕ} {d : Fin n → ℕ} [∀ i, NeZero (d i)] :
    Subalgebra.center ℂ (∀ i : Fin n, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
  { toFun := fun f i => f.1 i 0 0
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun c =>
      ⟨fun i => Matrix.scalar (Fin (d i)) (c i), by
        rw [Subalgebra.mem_center_iff]
        intro B
        funext i
        exact (Matrix.scalar_comm (c i) (Commute.all _) (B i)).symm⟩
    left_inv := fun f => by
      ext i r s
      have hi : f.1 i ∈ Subalgebra.center ℂ (Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
        rw [Subalgebra.mem_center_iff]
        intro B
        have hcomm := (Subalgebra.mem_center_iff.mp f.2) (Pi.single i B)
        have hi' := congr_fun hcomm i
        simpa using hi'
      obtain ⟨c, hc⟩ := (mem_center_matrix_iff (f.1 i)).mp hi
      have hc0 : f.1 i 0 0 = c := by simp [hc]
      change Matrix.scalar (Fin (d i)) (f.1 i 0 0) r s = f.1 i r s
      rw [hc0, ← hc]
    right_inv := fun c => by
      funext i
      simp }

end HelperAlgebra

/-!
## Section 1: Wedderburn–Artin Decomposition and Irreducible Complex Characters
-/

section IrrepCore

variable (G : Type*) [Group G] [Finite G]

/-- Internal Wedderburn–Artin decomposition witness for `ℂ[G]`. -/
theorem wedderburnWitness :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℂ) := by
  let _ : Fintype G := Fintype.ofFinite G
  have : NeZero (Nat.card G : ℂ) := by
    rw [neZero_iff]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have : FiniteDimensional ℂ (MonoidAlgebra ℂ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℂ)
  exact IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)

/-- Raw number of Wedderburn–Artin matrix blocks of `ℂ[G]`. -/
noncomputable def rawIrrepCount : ℕ :=
  (wedderburnWitness G).choose

/-- Raw block sizes in the Wedderburn–Artin decomposition of `ℂ[G]`. -/
noncomputable def rawIrrepDeg : Fin (rawIrrepCount G) → ℕ :=
  (wedderburnWitness G).choose_spec.choose

instance rawIrrepDeg_neZero (i : Fin (rawIrrepCount G)) : NeZero (rawIrrepDeg G i) :=
  (wedderburnWitness G).choose_spec.choose_spec.1 i

/-- Canonical Wedderburn–Artin algebra isomorphism for `ℂ[G]`. -/
noncomputable def wedderburnEquivRaw :
    MonoidAlgebra ℂ G ≃ₐ[ℂ]
      ∀ i : Fin (rawIrrepCount G), Matrix (Fin (rawIrrepDeg G i)) (Fin (rawIrrepDeg G i)) ℂ :=
  Classical.choice (wedderburnWitness G).choose_spec.choose_spec.2

/-- The number of Wedderburn–Artin blocks of `ℂ[G]` equals `classNum G`. -/
theorem rawIrrepCount_eq_classNum : rawIrrepCount G = classNum G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let e := wedderburnEquivRaw G
  let ec : Subalgebra.center ℂ (MonoidAlgebra ℂ G) ≃ₗ[ℂ]
      Subalgebra.center ℂ
        (∀ i : Fin (rawIrrepCount G), Matrix (Fin (rawIrrepDeg G i)) (Fin (rawIrrepDeg G i)) ℂ) :=
    { toFun := fun z => ⟨e z.1, by
        rw [Subalgebra.mem_center_iff]
        intro y
        have h := (Subalgebra.mem_center_iff.mp z.2) (e.symm y)
        have := congrArg e h
        simpa [map_mul] using this⟩
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp
      invFun := fun z => ⟨e.symm z.1, by
        rw [Subalgebra.mem_center_iff]
        intro y
        have h := (Subalgebra.mem_center_iff.mp z.2) (e y)
        have := congrArg e.symm h
        simpa [map_mul] using this⟩
      left_inv := fun z => by ext; simp
      right_inv := fun z => by ext; simp }
  let eqv : (ConjClasses G → ℂ) ≃ₗ[ℂ] (Fin (rawIrrepCount G) → ℂ) :=
    (centerMonoidAlgebraEquiv.symm.trans ec).trans centerPiMatrixEquiv
  have hfin := eqv.finrank_eq
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hfin
  rw [Fintype.card_fin, Fintype.card_eq_nat_card] at hfin
  exact hfin.symm

/-- Reindexing equivalence `Fin (classNum G) ≃ Fin (rawIrrepCount G)`. -/
noncomputable def irrepIndexEquiv : Fin (classNum G) ≃ Fin (rawIrrepCount G) :=
  finCongr (rawIrrepCount_eq_classNum G).symm

/-- Degree of the `i`-th irreducible complex representation of `G`. -/
noncomputable def irrepDeg (i : Fin (classNum G)) : ℕ :=
  rawIrrepDeg G (irrepIndexEquiv G i)

instance irrepDeg_neZero (i : Fin (classNum G)) : NeZero (irrepDeg G i) :=
  rawIrrepDeg_neZero G (irrepIndexEquiv G i)

theorem irrepDeg_pos (i : Fin (classNum G)) : 0 < irrepDeg G i :=
  Nat.pos_of_ne_zero (NeZero.ne (irrepDeg G i))

/-- Reindexed Wedderburn–Artin algebra isomorphism for `ℂ[G]`, indexed by `Fin (classNum G)`. -/
noncomputable def wedderburnEquiv :
    MonoidAlgebra ℂ G ≃ₐ[ℂ]
      ∀ i : Fin (classNum G), Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ :=
  (wedderburnEquivRaw G).trans
    (AlgEquiv.piCongrLeft' ℂ
      (fun i : Fin (rawIrrepCount G) => Matrix (Fin (rawIrrepDeg G i)) (Fin (rawIrrepDeg G i)) ℂ)
      (irrepIndexEquiv G).symm)

/-- The `i`-th irreducible matrix representation of `G` over `ℂ`. -/
noncomputable def irrepMat (i : Fin (classNum G)) :
    G →* Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ where
  toFun g := (wedderburnEquiv G (MonoidAlgebra.single g 1)) i
  map_one' := by
    have h1 : (MonoidAlgebra.single (1 : G) (1 : ℂ)) = 1 := rfl
    rw [h1, map_one]
    rfl
  map_mul' g h := by
    have hm : MonoidAlgebra.single (g * h) (1 : ℂ) =
        MonoidAlgebra.single g 1 * MonoidAlgebra.single h 1 := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hm, map_mul]
    rfl

/-- The `i`-th irreducible complex representation of `G` on `Fin (irrepDeg G i) → ℂ`. -/
noncomputable def irrepRep (i : Fin (classNum G)) :
    Representation ℂ G (Fin (irrepDeg G i) → ℂ) where
  toFun g := Matrix.toLin' (irrepMat G i g)
  map_one' := by
    rw [map_one]
    exact Matrix.toLin'_one
  map_mul' g h := by
    rw [map_mul]
    exact Matrix.toLin'_mul _ _

/-- The `i`-th irreducible complex character of `G`. -/
noncomputable def irrepChar (i : Fin (classNum G)) (g : G) : ℂ :=
  (irrepRep G i).character g

theorem irrepChar_eq_trace (i : Fin (classNum G)) (g : G) :
    irrepChar G i g = Matrix.trace (irrepMat G i g) := by
  simp [irrepChar, Representation.character, irrepRep]

@[simp]
theorem irrepChar_one (i : Fin (classNum G)) : irrepChar G i 1 = irrepDeg G i := by
  simp [irrepChar, Representation.char_one]

theorem irrepChar_conj (i : Fin (classNum G)) (g h : G) :
    irrepChar G i (h * g * h⁻¹) = irrepChar G i g :=
  (irrepRep G i).char_conj g h

theorem irrepChar_isIntegral (i : Fin (classNum G)) (g : G) :
    IsIntegral ℤ (irrepChar G i g) :=
  (irrepRep G i).isIntegral_character g

/-- Helper: acting by an element `z ∈ ℂ[G]` on `irrepRep G i` equals multiplying by
`(wedderburnEquiv G z) i`. -/
lemma irrepRep_sum_apply [Fintype G] (i : Fin (classNum G)) (z : MonoidAlgebra ℂ G)
    (v : Fin (irrepDeg G i) → ℂ) :
    (∑ g : G, z.coeff g • irrepRep G i g v) = ((wedderburnEquiv G z) i).mulVec v := by
  have hz : z = ∑ g : G, z.coeff g • MonoidAlgebra.single g (1 : ℂ) := by
    ext g
    simp
  have hez : (wedderburnEquiv G z) i = ∑ g : G, z.coeff g • irrepMat G i g := by
    conv_lhs => rw [hz]
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply]
    rfl
  rw [hez]
  simp only [irrepRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply]
  rw [Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.smul_mulVec]

/-- Every `irrepRep G i` is irreducible. -/
instance irrepRep_isIrreducible (i : Fin (classNum G)) : (irrepRep G i).IsIrreducible := by
  let _ : Fintype G := Fintype.ofFinite G
  classical
  have hnt : Nontrivial (Subrepresentation (irrepRep G i)) := by
    refine ⟨⊥, ⊤, ?_⟩
    intro h
    let e0 : Fin (irrepDeg G i) → ℂ := Pi.single (0 : Fin (irrepDeg G i)) (1 : ℂ)
    have hmem : e0 ∈ (⊥ : Subrepresentation (irrepRep G i)).toSubmodule := by
      rw [h]; trivial
    have hzero : e0 = 0 := (Submodule.mem_bot ℂ).mp hmem
    have h0 := congr_fun hzero 0
    simp [e0] at h0
  refine ⟨fun W => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      apply Subrepresentation.toSubmodule_injective
      ext v
      exact ⟨fun hv => (Submodule.mem_bot ℂ).mpr (h v hv),
        fun hv => by rw [(Submodule.mem_bot ℂ).mp hv]; exact W.toSubmodule.zero_mem⟩
    obtain ⟨v, hvW, hv0⟩ := hex
    have hk : ∃ k : Fin (irrepDeg G i), v k ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (funext h)
    obtain ⟨k, hvk⟩ := hk
    apply Subrepresentation.toSubmodule_injective
    ext w
    change w ∈ W.toSubmodule ↔ w ∈ (⊤ : Submodule ℂ _)
    simp only [Submodule.mem_top, iff_true]
    let A : Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ :=
      Matrix.of fun r s => if s = k then (v k)⁻¹ * w r else 0
    have hAv : A.mulVec v = w := by
      funext r
      simp [A, Matrix.mulVec, dotProduct]
      field_simp [hvk]
    let z : MonoidAlgebra ℂ G := (wedderburnEquiv G).symm (Pi.single i A)
    have hzv : (∑ g : G, z.coeff g • irrepRep G i g v) = w := by
      rw [irrepRep_sum_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same, hAv]
    rw [← hzv]
    exact W.toSubmodule.sum_mem fun g _ => W.toSubmodule.smul_mem _ (W.apply_mem_toSubmodule g hvW)

/-- Distinct indices give non-isomorphic irreducible representations. -/
theorem irrepRep_not_equiv {i j : Fin (classNum G)} (hij : i ≠ j) :
    IsEmpty ((irrepRep G i).Equiv (irrepRep G j)) := by
  let _ : Fintype G := Fintype.ofFinite G
  classical
  refine ⟨fun φ => ?_⟩
  let z : MonoidAlgebra ℂ G := (wedderburnEquiv G).symm (Pi.single i 1)
  let v : Fin (irrepDeg G i) → ℂ := Pi.single 0 1
  have h1 : (∑ g : G, z.coeff g • irrepRep G i g v) = v := by
    rw [irrepRep_sum_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_same, Matrix.one_mulVec]
  have h2 : (∑ g : G, z.coeff g • irrepRep G j g (φ v)) = 0 := by
    rw [irrepRep_sum_apply, AlgEquiv.apply_symm_apply, Pi.single_eq_of_ne hij.symm, Matrix.zero_mulVec]
  have hcomm : φ (∑ g : G, z.coeff g • irrepRep G i g v) =
      ∑ g : G, z.coeff g • irrepRep G j g (φ v) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_smul]
    congr 1
    exact congrArg (fun f => f v) (φ.isIntertwining' g)
  rw [h1, h2] at hcomm
  have hv0 : v = 0 := φ.toLinearEquiv.injective (by simpa using hcomm)
  have h0 := congr_fun hv0 0
  simp [v] at h0

/-- Schur orthogonality for the irreducible complex characters `irrepChar G`. -/
theorem irrepChar_orthonormal [Fintype G] (i j : Fin (classNum G)) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, irrepChar G i g * irrepChar G j g⁻¹ =
      if i = j then 1 else 0 := by
  classical
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := Representation.char_orthonormal (irrepRep G i) (irrepRep G j)
  by_cases hij : i = j
  · subst hij
    simpa [irrepChar, Nonempty.intro (Representation.Equiv.refl _)] using h
  · have : IsEmpty ((irrepRep G j).Equiv (irrepRep G i)) :=
      irrepRep_not_equiv G (Ne.symm hij)
    rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
    have hne : ¬ Nonempty ((irrepRep G j).Equiv (irrepRep G i)) := not_nonempty_iff.mpr this
    simpa [irrepChar, hne] using h

/-- Sum of squares of the irreducible character degrees equals `|G|`. -/
theorem sum_sq_irrepDeg : ∑ i : Fin (classNum G), irrepDeg G i ^ 2 = Nat.card G := by
  let _ : Fintype G := Fintype.ofFinite G
  have h1 : Module.finrank ℂ (MonoidAlgebra ℂ G) = Nat.card G := by
    rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis G ℂ), Fintype.card_eq_nat_card]
  have h2 : Module.finrank ℂ (MonoidAlgebra ℂ G) =
      Module.finrank ℂ (∀ i : Fin (classNum G), Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ) :=
    (wedderburnEquiv G).toLinearEquiv.finrank_eq
  rw [Module.finrank_pi_fintype] at h2
  have h3 : ∀ i : Fin (classNum G),
      Module.finrank ℂ (Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ) = irrepDeg G i ^ 2 := by
    intro i
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  simp_rw [h3] at h2
  omega

/-- Regular character decomposition: `∑ i, (irrepDeg G i) * irrepChar G i g = |G|` if `g = 1`
and `0` otherwise. -/
theorem sum_irrepDeg_mul_irrepChar (g : G) :
    ∑ i : Fin (classNum G), (irrepDeg G i : ℂ) * irrepChar G i g =
      @ite ℂ (g = 1) (Classical.propDecidable _) (Nat.card G : ℂ) 0 := by
  let _ : Fintype G := Fintype.ofFinite G
  classical
  let e := wedderburnEquiv G
  have hconj : LinearMap.mulLeft ℂ (e (MonoidAlgebra.single g 1)) =
      e.toLinearEquiv.conj (LinearMap.mulLeft ℂ (MonoidAlgebra.single g 1)) := by
    ext x
    simp [LinearEquiv.conj_apply]
  have htr : LinearMap.trace ℂ (MonoidAlgebra ℂ G)
        (LinearMap.mulLeft ℂ (MonoidAlgebra.single g 1)) =
      LinearMap.trace ℂ
        (∀ i : Fin (classNum G), Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ)
        (LinearMap.mulLeft ℂ (e (MonoidAlgebra.single g 1))) := by
    rw [hconj, LinearMap.trace_conj']
  rw [trace_mulLeft_single_monoidAlgebra] at htr
  rw [trace_mulLeft_pi] at htr
  simp_rw [trace_mulLeft_matrix] at htr
  simpa [irrepChar_eq_trace, irrepMat, e] using htr.symm

/-- Complex class functions on `G`, realized as `ConjClasses G → ℂ`. -/
abbrev ClassFn (G : Type*) [Group G] := ConjClasses G → ℂ

/-- View `irrepChar G i` as a class function on `ConjClasses G`. -/
noncomputable def irrepCharClassFn (i : Fin (classNum G)) : ClassFn G :=
  fun c => Quotient.liftOn c (irrepChar G i) fun a b hab => by
    change IsConj a b at hab
    rw [isConj_iff] at hab
    obtain ⟨h, rfl⟩ := hab
    exact (irrepChar_conj G i a h).symm

@[simp]
theorem irrepCharClassFn_mk (i : Fin (classNum G)) (g : G) :
    irrepCharClassFn G i (ConjClasses.mk g) = irrepChar G i g :=
  rfl

/-- The irreducible characters form a `ℂ`-basis of `ClassFn G`. -/
noncomputable def irrepCharBasis : Basis (Fin (classNum G)) ℂ (ClassFn G) := by
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  have hli : LinearIndependent ℂ (irrepCharClassFn G) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ j : Fin (classNum G), c j * irrepChar G j g) * irrepChar G i g⁻¹ = 0 := by
      have hzero : ∀ g : G, (∑ j : Fin (classNum G), c j * irrepChar G j g) = 0 := by
        intro g
        have := congr_fun hc (ConjClasses.mk g)
        simpa [Finset.sum_apply, smul_eq_mul] using this
      simp [hzero]
    have hswap : (Nat.card G : ℂ)⁻¹ *
        ∑ g : G, (∑ j : Fin (classNum G), c j * irrepChar G j g) * irrepChar G i g⁻¹ = c i := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      have hterm : ∀ j : Fin (classNum G),
          (Nat.card G : ℂ)⁻¹ * ∑ g : G, c j * (irrepChar G j g * irrepChar G i g⁻¹) =
            c j * (if j = i then 1 else 0) := by
        intro j
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Nat.card G : ℂ)⁻¹, mul_assoc,
          irrepChar_orthonormal]
      simp_rw [hterm]
      simp
    rw [hswap] at hsum
    exact hsum
  refine basisOfLinearIndependentOfCardEqFinrank hli ?_
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_eq_nat_card]

@[simp]
theorem irrepCharBasis_apply (i : Fin (classNum G)) :
    irrepCharBasis G i = irrepCharClassFn G i := by
  simp [irrepCharBasis]

/-- Expansion of any complex class function in the irreducible character basis. -/
theorem classFn_eq_sum_irrepChar [Fintype G] (f : ClassFn G) :
    f = ∑ i : Fin (classNum G),
      ((Nat.card G : ℂ)⁻¹ * ∑ g : G, f (ConjClasses.mk g) * irrepChar G i g⁻¹) •
        irrepCharClassFn G i := by
  have hrep := (irrepCharBasis G).sum_repr f
  have hcoord : ∀ i : Fin (classNum G),
      (Nat.card G : ℂ)⁻¹ * ∑ g : G, f (ConjClasses.mk g) * irrepChar G i g⁻¹ =
        (irrepCharBasis G).repr f i := by
    intro i
    conv_lhs => rw [← hrep]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, irrepCharBasis_apply,
      irrepCharClassFn_mk]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ j : Fin (classNum G),
        (Nat.card G : ℂ)⁻¹ * ∑ g : G,
          (irrepCharBasis G).repr f j * (irrepChar G j g * irrepChar G i g⁻¹) =
          (irrepCharBasis G).repr f j * (if j = i then 1 else 0) := by
      intro j
      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (Nat.card G : ℂ)⁻¹, mul_assoc,
        irrepChar_orthonormal]
    simp_rw [hterm]
    simp
  conv_lhs => rw [← hrep]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [irrepCharBasis_apply, hcoord i]

/-- Every irreducible complex representation of `G` is isomorphic to `irrepRep G i` for a unique
`i : Fin (classNum G)`. -/
theorem exists_unique_irrep_of_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ∃! i : Fin (classNum G), Nonempty ((irrepRep G i).Equiv ρ) := by
  let _ : Fintype G := Fintype.ofFinite G
  have : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hex : ∃ i : Fin (classNum G), Nonempty ((irrepRep G i).Equiv ρ) := by
    by_contra hnone
    push Not at hnone
    let f : ClassFn G := fun c => Quotient.liftOn c ρ.character fun a b hab => by
      change IsConj a b at hab
      rw [isConj_iff] at hab
      obtain ⟨h, rfl⟩ := hab
      exact (ρ.char_conj a h).symm
    have hcoeff : ∀ i : Fin (classNum G),
        (Nat.card G : ℂ)⁻¹ * ∑ g : G, f (ConjClasses.mk g) * irrepChar G i g⁻¹ = 0 := by
      intro i
      classical
      have horth := Representation.char_orthonormal ρ (irrepRep G i)
      have hempty : ¬ Nonempty ((irrepRep G i).Equiv ρ) := not_nonempty_iff.mpr (hnone i)
      change (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * (irrepRep G i).character g⁻¹ = 0
      simpa [hempty] using horth
    have hf0 : f = 0 := by
      rw [classFn_eq_sum_irrepChar G f]
      simp_rw [hcoeff]
      simp
    have hnorm := Representation.char_orthonormal ρ ρ
    have h1 : (Nat.card G : ℂ)⁻¹ * ∑ g : G, ρ.character g * ρ.character g⁻¹ = 1 := by
      simpa [Nonempty.intro (Representation.Equiv.refl ρ)] using hnorm
    have h0 : ∀ g : G, ρ.character g = 0 := fun g => congr_fun hf0 (ConjClasses.mk g)
    simp [h0] at h1
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  by_contra hji
  obtain ⟨e1⟩ := hi
  obtain ⟨e2⟩ := hj
  exact (irrepRep_not_equiv G hji).false (e2.trans e1.symm)

/-- Character of any irreducible complex representation equals `irrepChar G i` for a unique `i`. -/
theorem exists_unique_irrepChar_eq_of_isIrreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] :
    ∃! i : Fin (classNum G), irrepChar G i = ρ.character := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨i, ⟨e⟩, _⟩ := exists_unique_irrep_of_isIrreducible G ρ
  refine ⟨i, Representation.char_iso e, fun j hj => ?_⟩
  by_contra hji
  have h1 := irrepChar_orthonormal G j i
  rw [ite_eq_right_iff.mpr (fun h => absurd h hji)] at h1
  have hji_char : irrepChar G j = irrepChar G i := hj.trans (Representation.char_iso e).symm
  rw [hji_char] at h1
  have h2 := irrepChar_orthonormal G i i
  rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at h2
  rw [h2] at h1
  exact one_ne_zero h1

/-- Class-sum central scalar integrality: for every irreducible character `χ_i` of degree `d_i`
and every `x : G`, `(|C_x| * χ_i(x)) / d_i` is an algebraic integer. -/
theorem isIntegral_classSum_scalar (i : Fin (classNum G)) (x : G) :
    IsIntegral ℤ
      ((Nat.card (ConjClasses.mk x).carrier : ℂ) * irrepChar G i x / (irrepDeg G i : ℂ)) := by
  let _ : Fintype G := Fintype.ofFinite G
  classical
  let s : Finset G := (ConjClasses.mk x).carrier.toFinset
  have hs_card : (s.card : ℂ) = (Nat.card (ConjClasses.mk x).carrier : ℂ) := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  -- Integral class sum in `ℤ[G]`
  let K_int : MonoidAlgebra ℤ G := ∑ y ∈ s, MonoidAlgebra.single y (1 : ℤ)
  have : Module.Finite ℤ (MonoidAlgebra ℤ G) :=
    Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  have hK_int : IsIntegral ℤ K_int := IsIntegral.of_finite ℤ K_int
  -- Complex class sum in `ℂ[G]`
  let K_cplx : MonoidAlgebra ℂ G := ∑ y ∈ s, MonoidAlgebra.single y (1 : ℂ)
  -- `K_cplx` lies in the center of `ℂ[G]`
  have hK_center : K_cplx ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ G) := by
    rw [mem_center_monoidAlgebra_iff]
    intro a b hab
    have hcoeff : ∀ g : G, K_cplx.coeff g = if g ∈ s then (1 : ℂ) else 0 := by
      intro g
      have hsum : K_cplx.coeff g = ∑ y ∈ s, (MonoidAlgebra.single y (1 : ℂ)).coeff g := by
        simp [K_cplx, MonoidAlgebra.coeff_sum]
      rw [hsum]
      simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hg : g ∈ s
      · rw [ite_eq_left_iff.mpr (fun h => absurd hg h), Finset.sum_eq_single g]
        · simp
        · intro y _ hyg; simp [hyg]
        · intro h; exact (h hg).elim
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hg)]
        refine Finset.sum_eq_zero fun y hy => ?_
        have : y ≠ g := fun h => hg (h ▸ hy)
        simp [this]
    rw [hcoeff a, hcoeff b]
    have hab_mem : a ∈ s ↔ b ∈ s := by
      simp only [s, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq]
      rw [ConjClasses.mk_eq_mk_iff_isConj.mpr hab]
    simp [hab_mem]
  -- Therefore `(wedderburnEquiv G K_cplx) i` is a scalar matrix `ω • 1`
  have hmat_center : (wedderburnEquiv G K_cplx) i ∈
      Subalgebra.center ℂ (Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ) := by
    rw [Subalgebra.mem_center_iff]
    intro B
    have hcomm := (Subalgebra.mem_center_iff.mp hK_center)
      ((wedderburnEquiv G).symm (Pi.single i B))
    have h1 := congr_fun (congrArg (wedderburnEquiv G) hcomm) i
    simpa [map_mul] using h1
  obtain ⟨ω, hω⟩ := (mem_center_matrix_iff ((wedderburnEquiv G K_cplx) i)).mp hmat_center
  -- Compute `ω` via trace
  have heq : (wedderburnEquiv G K_cplx) i = ∑ y ∈ s, irrepMat G i y := by
    simp [K_cplx, map_sum, irrepMat]
  have htr : Matrix.trace ((wedderburnEquiv G K_cplx) i) =
      (Nat.card (ConjClasses.mk x).carrier : ℂ) * irrepChar G i x := by
    rw [heq, Matrix.trace_sum]
    have hconst : ∀ y ∈ s, Matrix.trace (irrepMat G i y) = irrepChar G i x := by
      intro y hy
      rw [← irrepChar_eq_trace]
      have hyx : ConjClasses.mk y = ConjClasses.mk x := by
        simpa [s, Set.mem_toFinset, ConjClasses.mem_carrier_iff_mk_eq] using hy
      obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hyx)
      rw [← hh, irrepChar_conj]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hs_card]
  have htr2 : Matrix.trace ((wedderburnEquiv G K_cplx) i) = (irrepDeg G i : ℂ) * ω := by
    rw [hω]
    simp [Matrix.trace, Matrix.scalar_apply, Finset.sum_const, nsmul_eq_mul]
  have hd0 : (irrepDeg G i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (irrepDeg G i))
  have hω_eq : ω = (Nat.card (ConjClasses.mk x).carrier : ℂ) * irrepChar G i x / (irrepDeg G i : ℂ) := by
    rw [eq_div_iff hd0, mul_comm, ← htr2, htr]
  rw [← hω_eq]
  -- Push the monic annihilating polynomial of `K_int` through `φ : ℤ[G] →+* Matrix ...`
  obtain ⟨P, hPmonic, hP0⟩ := hK_int
  refine ⟨P, hPmonic, ?_⟩
  let φ : MonoidAlgebra ℤ G →+* Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ :=
    MonoidAlgebra.liftNCRingHom (Int.castRingHom _) (irrepMat G i) fun z g =>
      (Int.commute_cast _ _).symm
  have hφK : φ K_int = Matrix.scalar (Fin (irrepDeg G i)) ω := by
    rw [← hω, heq]
    simp [K_int, φ, map_sum, MonoidAlgebra.liftNCRingHom_single]
  have hPφ : Polynomial.eval₂ (Int.castRingHom (Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ))
      (φ K_int) P = 0 := by
    have h1 := congrArg φ hP0
    rw [map_zero] at h1
    rw [Polynomial.hom_eval₂] at h1
    have hring : φ.comp (algebraMap ℤ (MonoidAlgebra ℤ G)) =
        Int.castRingHom (Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ) :=
      RingHom.ext_int _ _
    rwa [hring] at h1
  rw [hφK] at hPφ
  have hscal : Polynomial.eval₂
      (Int.castRingHom (Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ))
      (Matrix.scalar (Fin (irrepDeg G i)) ω) P =
      Matrix.scalar (Fin (irrepDeg G i)) (Polynomial.eval₂ (algebraMap ℤ ℂ) ω P) := by
    have hsc := (Polynomial.hom_eval₂ P (algebraMap ℤ ℂ)
      (Matrix.scalar (Fin (irrepDeg G i))) ω).symm
    have hring : (Matrix.scalar (Fin (irrepDeg G i))).comp (algebraMap ℤ ℂ) =
        Int.castRingHom (Matrix (Fin (irrepDeg G i)) (Fin (irrepDeg G i)) ℂ) :=
      RingHom.ext_int _ _
    rw [hring] at hsc
    exact hsc
  rw [hscal] at hPφ
  have h00 := congr_fun (congr_fun hPφ 0) 0
  simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq] at h00
  exact h00

/-- A rational number whose image in `ℂ` is integral over `ℤ` is an integer. -/
lemma exists_int_of_isIntegral_rat_cast {q : ℚ} (hq : IsIntegral ℤ (q : ℂ)) :
    ∃ z : ℤ, (z : ℚ) = q := by
  have hq' : IsIntegral ℤ q := by
    have hinj : Function.Injective (algebraMap ℚ ℂ) := RingHom.injective (algebraMap ℚ ℂ)
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) hinj).mp hq
  exact (isIntegrallyClosed_iff (R := ℤ) (K := ℚ)).mp inferInstance hq'

/-- Frobenius / Schur degree divisibility: every irreducible complex character degree divides `|G|`. -/
theorem irrepDeg_dvd_card (i : Fin (classNum G)) : irrepDeg G i ∣ Nat.card G := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  classical
  have hnorm : ∑ g : G, irrepChar G i g * irrepChar G i g⁻¹ = (Nat.card G : ℂ) := by
    have h := irrepChar_orthonormal G i i
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)] at h
    have hG0 : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    exact ((inv_mul_eq_one₀ hG0).mp h).symm
  -- Group the sum over `G` by conjugacy classes
  have hgroup : ∑ g : G, irrepChar G i g * irrepChar G i g⁻¹ =
      ∑ c : ConjClasses G, (Nat.card c.carrier : ℂ) *
        irrepChar G i (Quotient.out c) * irrepChar G i (Quotient.out c)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := ConjClasses.mk) (fun _ _ => Finset.mem_univ _)
      (f := fun g : G => irrepChar G i g * irrepChar G i g⁻¹)]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hconst : ∀ g ∈ Finset.univ.filter (fun g : G => ConjClasses.mk g = c),
        irrepChar G i g * irrepChar G i g⁻¹ =
          irrepChar G i (Quotient.out c) * irrepChar G i (Quotient.out c)⁻¹ := by
      intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have hmk : ConjClasses.mk g = ConjClasses.mk (Quotient.out c) := by
        rw [hg]
        exact (Quotient.out_eq c).symm
      obtain ⟨h, hh⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hmk)
      have hinv : h * g⁻¹ * h⁻¹ = (Quotient.out c)⁻¹ := by
        rw [← hh]
        group
      rw [← hinv, ← hh, irrepChar_conj, irrepChar_conj]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    congr 1
    have hcard : (Finset.univ.filter (fun g : G => ConjClasses.mk g = c)).card =
        Nat.card c.carrier := by
      rw [Nat.card_eq_fintype_card]
      rw [← Set.toFinset_card]
      congr 1
      ext g
      simp [ConjClasses.mem_carrier_iff_mk_eq]
    exact_mod_cast hcard
  have hdiv : (((Nat.card G : ℚ) / (irrepDeg G i : ℚ) : ℚ) : ℂ) =
      ∑ c : ConjClasses G,
        ((Nat.card (ConjClasses.mk (Quotient.out c)).carrier : ℂ) *
          irrepChar G i (Quotient.out c) / (irrepDeg G i : ℂ)) *
          irrepChar G i (Quotient.out c)⁻¹ := by
    push_cast
    rw [← hnorm, hgroup, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hcar : ConjClasses.mk (Quotient.out c) = c := Quotient.out_eq c
    rw [hcar]
    ring
  have hint : IsIntegral ℤ (((Nat.card G : ℚ) / (irrepDeg G i : ℚ) : ℚ) : ℂ) := by
    rw [hdiv]
    refine IsIntegral.sum _ fun c _ => ?_
    exact (isIntegral_classSum_scalar G i (Quotient.out c)).mul
      (irrepChar_isIntegral G i (Quotient.out c)⁻¹)
  obtain ⟨z, hz⟩ := exists_int_of_isIntegral_rat_cast hint
  have hd_pos : 0 < irrepDeg G i := irrepDeg_pos G i
  have hmul : (z : ℚ) * (irrepDeg G i : ℚ) = (Nat.card G : ℚ) := by
    rw [hz, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hd_pos.ne')]
  have hmul_int : z * (irrepDeg G i : ℤ) = (Nat.card G : ℤ) := by
    exact_mod_cast hmul
  have hz_nonneg : 0 ≤ z := by
    nlinarith [show (0 : ℤ) < (irrepDeg G i : ℤ) from by exact_mod_cast hd_pos,
      show (0 : ℤ) ≤ (Nat.card G : ℤ) from Nat.cast_nonneg _]
  refine ⟨z.toNat, ?_⟩
  have htoNat : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nonneg
  zify
  rw [htoNat, mul_comm, hmul_int]

omit [Finite G] in
/-- The trivial representation of `G` on `ℂ` is irreducible. -/
theorem isIrreducible_trivial : (Representation.trivial ℂ G ℂ).IsIrreducible := by
  have : Nontrivial (Subrepresentation (Representation.trivial ℂ G ℂ)) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have hmem : (1 : ℂ) ∈ (⊥ : Subrepresentation (Representation.trivial ℂ G ℂ)).toSubmodule := by
      rw [h]; trivial
    exact one_ne_zero ((Submodule.mem_bot ℂ).mp hmem)
  refine ⟨fun W => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      apply Subrepresentation.toSubmodule_injective
      ext v
      exact ⟨fun hv => (Submodule.mem_bot ℂ).mpr (h v hv),
        fun hv => by rw [(Submodule.mem_bot ℂ).mp hv]; exact W.toSubmodule.zero_mem⟩
    obtain ⟨v, hvW, hv0⟩ := hex
    apply Subrepresentation.toSubmodule_injective
    ext w
    change w ∈ W.toSubmodule ↔ w ∈ (⊤ : Submodule ℂ ℂ)
    simp only [Submodule.mem_top, iff_true]
    have hw : w = (w * v⁻¹) • v := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv0]
    rw [hw]
    exact W.toSubmodule.smul_mem _ hvW

/-- There is a unique index `i₀ : Fin (classNum G)` whose irreducible character is the trivial
character `g ↦ 1`. -/
theorem exists_unique_trivial_irrep :
    ∃! i : Fin (classNum G), ∀ g : G, irrepChar G i g = 1 := by
  have : (Representation.trivial ℂ G ℂ).IsIrreducible := isIrreducible_trivial G
  obtain ⟨i, hi, huniq⟩ := exists_unique_irrepChar_eq_of_isIrreducible G
    (Representation.trivial ℂ G ℂ)
  have htriv : ∀ g : G, (Representation.trivial ℂ G ℂ).character g = 1 := by
    intro g
    simp [Representation.character, Representation.trivial]
  refine ⟨i, fun g => by rw [congr_fun hi g, htriv g], fun j hj => huniq j ?_⟩
  ext g
  rw [hj g, htriv g]

end IrrepCore

/-!
## Section 2: Burnside's Odd-Order Congruences (`16 ∣ |G| - k(G)` and `48 ∣ |G| - k(G)`)
-/

section OddOrderCongruences

variable {G : Type*} [Group G] [Finite G]

/-- Dual of an irreducible representation is irreducible. -/
lemma isIrreducible_dual {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) [ρ.IsIrreducible] : ρ.dual.IsIrreducible := by
  let _ : Fintype G := Fintype.ofFinite G
  have : FiniteDimensional ℂ V := ρ.asModuleEquiv.finiteDimensional
  have : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h1 : Module.finrank ℂ (Representation.IntertwiningMap ρ.dual ρ.dual) = 1 := by
    classical
    have h := Representation.card_inv_mul_sum_char_mul_char_eq_finrank ρ.dual ρ.dual
    have hsum : ∑ g : G, ρ.dual.character g * ρ.dual.character g⁻¹ =
        ∑ g : G, ρ.character g * ρ.character g⁻¹ := by
      simp_rw [Representation.char_dual, inv_inv]
      exact Fintype.sum_equiv (Equiv.inv G) _ _ (fun g => by simp)
    rw [hsum] at h
    have hρ := Representation.char_orthonormal ρ ρ
    have hrefl : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl ρ⟩
    simp only [hrefl, ↓reduceIte] at hρ
    rw [hρ] at h
    exact Nat.cast_injective (R := ℂ) (by simpa using h.symm)
  have hV_nt : Nontrivial V := by
    classical
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 := Representation.char_orthonormal ρ ρ
    have hrefl : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl ρ⟩
    simp only [hrefl, ↓reduceIte] at h0
    have htr : ∀ g : G, ρ.character g = 0 := fun g => by
      have : ρ g = 0 := Subsingleton.elim _ _
      simp [Representation.character, this]
    simp [htr] at h0
  have : Nontrivial (Subrepresentation ρ.dual) := by
    have hdual_nt : Nontrivial (Module.Dual ℂ V) := by
      have hpos : 0 < Module.finrank ℂ (Module.Dual ℂ V) := by
        rw [Subspace.dual_finrank_eq]
        exact Module.finrank_pos
      exact Module.nontrivial_of_finrank_pos hpos
    obtain ⟨f, hf⟩ := exists_ne (0 : Module.Dual ℂ V)
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have hmem : f ∈ (⊥ : Subrepresentation ρ.dual).toSubmodule := by rw [h]; trivial
    exact hf ((Submodule.mem_bot ℂ).mp hmem)
  refine ⟨fun W => ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · by_cases htop : W = ⊤
    · exact Or.inr htop
    · exfalso
      have : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
      have : ρ.dual.IsSemisimpleRepresentation := inferInstance
      obtain ⟨W', hcompl⟩ := exists_isCompl W
      have hcompl_sub : IsCompl W.toSubmodule W'.toSubmodule := by
        constructor
        · rw [disjoint_iff]
          have hd := hcompl.disjoint.eq_bot
          rw [← Subrepresentation.toSubmodule_inf, hd]
          rfl
        · rw [codisjoint_iff]
          have hc := hcompl.codisjoint.eq_top
          rw [← Subrepresentation.toSubmodule_sup, hc]
          rfl
      let p : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V :=
        W.toSubmodule.projection W'.toSubmodule hcompl_sub
      have hp_comm : ∀ g : G, p.comp (ρ.dual g) = (ρ.dual g).comp p := by
        intro g
        ext f
        have hdecomp : f = p f + W'.toSubmodule.projection W.toSubmodule hcompl_sub.symm f := by
          exact (Submodule.projection_add_projection_eq_self hcompl_sub f).symm
        set a : Module.Dual ℂ V := p f
        set b : Module.Dual ℂ V := W'.toSubmodule.projection W.toSubmodule hcompl_sub.symm f
        have ha_mem : a ∈ W.toSubmodule := Submodule.projection_apply_mem hcompl_sub f
        have hb_mem : b ∈ W'.toSubmodule := Submodule.projection_apply_mem hcompl_sub.symm f
        have ha : (ρ.dual g) a ∈ W.toSubmodule := W.apply_mem_toSubmodule g ha_mem
        have hb : (ρ.dual g) b ∈ W'.toSubmodule := W'.apply_mem_toSubmodule g hb_mem
        have hpa : p ((ρ.dual g) a) = (ρ.dual g) a :=
          Submodule.projection_apply_of_mem_left hcompl_sub ha
        have hpb : p ((ρ.dual g) b) = 0 :=
          Submodule.projection_apply_of_mem_right hcompl_sub hb
        simp only [LinearMap.comp_apply]
        conv_lhs => rw [hdecomp, map_add, map_add, hpa, hpb, add_zero]
      let P : Representation.IntertwiningMap ρ.dual ρ.dual :=
        { toLinearMap := p
          isIntertwining' := fun g => hp_comm g }
      let I : Representation.IntertwiningMap ρ.dual ρ.dual :=
        { toLinearMap := LinearMap.id
          isIntertwining' := fun _ => rfl }
      have hPne0 : P ≠ 0 := by
        intro hP0
        apply hbot
        apply Subrepresentation.toSubmodule_injective
        ext x
        constructor
        · intro hx
          have hx1 : p x = x := Submodule.projection_apply_of_mem_left hcompl_sub hx
          have hx0 : p x = 0 := congrArg (fun T : Representation.IntertwiningMap ρ.dual ρ.dual => T x) hP0
          rw [hx1] at hx0
          exact (Submodule.mem_bot ℂ).mpr hx0
        · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact W.toSubmodule.zero_mem
      have hIne0 : I ≠ 0 := by
        intro hI
        have hW : ∃ f ∈ W.toSubmodule, f ≠ 0 := by
          by_contra h
          push Not at h
          apply hbot
          apply Subrepresentation.toSubmodule_injective
          ext x
          exact ⟨fun hx => (Submodule.mem_bot ℂ).mpr (h x hx),
            fun hx => by rw [(Submodule.mem_bot ℂ).mp hx]; exact W.toSubmodule.zero_mem⟩
        obtain ⟨f, _, hf⟩ := hW
        exact hf (congrArg (fun T : Representation.IntertwiningMap ρ.dual ρ.dual => T f) hI)
      have hPI : ∀ c : ℂ, c • I ≠ P := by
        intro c hc
        by_cases hc0 : c = 0
        · subst hc0; simp at hc; exact hPne0 hc.symm
        · apply htop
          apply Subrepresentation.toSubmodule_injective
          ext x
          change x ∈ W.toSubmodule ↔ x ∈ (⊤ : Submodule ℂ _)
          simp only [Submodule.mem_top, iff_true]
          have hx := congrArg (fun T : Representation.IntertwiningMap ρ.dual ρ.dual => T x) hc
          have hmem : p x ∈ W.toSubmodule := Submodule.projection_apply_mem hcompl_sub x
          have hcx : c • x = p x := hx
          have hx' : x = c⁻¹ • p x := by rw [← hcx, smul_smul, inv_mul_cancel₀ hc0, one_smul]
          rw [hx']
          exact W.toSubmodule.smul_mem _ hmem
      -- Since `finrank = 1`, `P` is a scalar multiple of `I`
      have hspan : Submodule.span ℂ ({I} : Set (Representation.IntertwiningMap ρ.dual ρ.dual)) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_singleton hIne0, h1]
      have hmemP : P ∈ Submodule.span ℂ ({I} : Set (Representation.IntertwiningMap ρ.dual ρ.dual)) := by
        rw [hspan]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmemP
      exact hPI c hc

omit [Finite G] in
/-- In a finite group of odd order, the only conjugacy class fixed by inversion is `{1}`. -/
lemma conj_inv_eq_self_iff_eq_one (hodd : Odd (Nat.card G)) (x : G) :
    IsConj x x⁻¹ ↔ x = 1 := by
  constructor
  · intro h
    rw [isConj_iff] at h
    obtain ⟨g, hg⟩ := h
    have hg2 : g ^ 2 * x * (g ^ 2)⁻¹ = x := by
      calc g ^ 2 * x * (g ^ 2)⁻¹
          = g * (g * x * g⁻¹) * g⁻¹ := by rw [sq]; group
        _ = g * x⁻¹ * g⁻¹ := by rw [hg]
        _ = (g * x * g⁻¹)⁻¹ := by group
        _ = (x⁻¹)⁻¹ := by rw [hg]
        _ = x := inv_inv x
    have hg_odd : Odd (orderOf g) := hodd.of_dvd_nat (orderOf_dvd_natCard g)
    obtain ⟨m, hm⟩ := hg_odd
    have hg2m : g ^ (2 * m) * x * (g ^ (2 * m))⁻¹ = x := by
      have : ∀ k : ℕ, (g ^ 2) ^ k * x * ((g ^ 2) ^ k)⁻¹ = x := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc (g ^ 2) ^ (k + 1) * x * ((g ^ 2) ^ (k + 1))⁻¹
              = g ^ 2 * ((g ^ 2) ^ k * x * ((g ^ 2) ^ k)⁻¹) * (g ^ 2)⁻¹ := by
                rw [pow_succ']; group
            _ = g ^ 2 * x * (g ^ 2)⁻¹ := by rw [ih]
            _ = x := hg2
      simpa [pow_mul] using this m
    have hgp : g ^ (2 * m + 1) = 1 := by
      rw [← hm, pow_orderOf_eq_one]
    have hg_eq : g = (g ^ (2 * m))⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_succ']
      exact hgp
    have hxcomm : g * x * g⁻¹ = x := by
      rw [hg_eq]
      calc (g ^ (2 * m))⁻¹ * x * ((g ^ (2 * m))⁻¹)⁻¹
          = (g ^ (2 * m))⁻¹ * (g ^ (2 * m) * x * (g ^ (2 * m))⁻¹) * g ^ (2 * m) := by
            rw [hg2m, inv_inv]
        _ = x := by group
    have hx2 : x ^ 2 = 1 := by
      have hxeq : x⁻¹ = x := by rw [← hg, hxcomm]
      calc x ^ 2 = x * x := sq x
        _ = x⁻¹ * x := by rw [hxeq]
        _ = 1 := inv_mul_cancel x
    have hord_dvd : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one hx2
    have hord_odd : Odd (orderOf x) := hodd.of_dvd_nat (orderOf_dvd_natCard x)
    have hord_eq : orderOf x = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hord_dvd with h1 | h2
      · exact h1
      · rw [h2] at hord_odd
        exact absurd hord_odd (by decide)
    exact orderOf_eq_one_iff.mp hord_eq
  · rintro rfl
    simp

/-- Trace of a permutation linear operator on a finite basis equals the number of fixed points. -/
lemma trace_of_perm_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (b : Basis ι ℂ V)
    (T : V →ₗ[ℂ] V) (σ : ι → ι) (hT : ∀ i, T (b i) = b (σ i)) :
    LinearMap.trace ℂ V T = ((Finset.univ.filter fun i => σ i = i).card : ℂ) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hdiag : ∀ i : ι, (b.repr (T (b i))) i = if σ i = i then (1 : ℂ) else 0 := by
    intro i
    rw [hT i, b.repr_self, Finsupp.single_apply]
  simp_rw [hdiag]
  simp [Finset.sum_boole]

/-- For a finite group of odd order, the inversion involution on irreducible characters has
only the trivial character as a fixed point. -/
theorem odd_card_unique_real_irrep (hodd : Odd (Nat.card G)) :
    ∃! i : Fin (classNum G), ∀ g : G, irrepChar G i g⁻¹ = irrepChar G i g := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  classical
  -- Inversion operator on `ConjClasses G`
  let invClass : ConjClasses G → ConjClasses G :=
    Quotient.lift (fun g => ConjClasses.mk g⁻¹) fun a b hab => by
      change IsConj a b at hab
      rw [ConjClasses.mk_eq_mk_iff_isConj]
      rw [isConj_iff] at hab ⊢
      obtain ⟨h, rfl⟩ := hab
      exact ⟨h, by group⟩
  have hinv_mk : ∀ g : G, invClass (ConjClasses.mk g) = ConjClasses.mk g⁻¹ := fun _ => rfl
  have hinv_invol : ∀ c : ConjClasses G, invClass (invClass c) = c := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    simp [hinv_mk]
  -- Linear operator `T : ClassFn G →ₗ[ℂ] ClassFn G` given by `(T f) c = f (invClass c)`
  let T : ClassFn G →ₗ[ℂ] ClassFn G :=
    { toFun := fun f c => f (invClass c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Compute trace of `T` in the standard basis `Pi.basisFun ℂ (ConjClasses G)`
  have hT_std : ∀ c : ConjClasses G,
      T (Pi.basisFun ℂ (ConjClasses G) c) = Pi.basisFun ℂ (ConjClasses G) (invClass c) := by
    intro c
    ext d
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply]
    have : invClass d = c ↔ d = invClass c := by
      constructor <;> intro h <;> [rw [← h, hinv_invol]; rw [h, hinv_invol]]
    simp [this]
  have htr1 : LinearMap.trace ℂ (ClassFn G) T = 1 := by
    rw [trace_of_perm_basis (Pi.basisFun ℂ (ConjClasses G)) T invClass hT_std]
    have hfilt : (Finset.univ.filter fun c : ConjClasses G => invClass c = c) =
        {ConjClasses.mk 1} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
      rw [hinv_mk, ConjClasses.mk_eq_mk_iff_isConj, ConjClasses.mk_eq_mk_iff_isConj, isConj_one_left]
      exact ⟨fun h => (conj_inv_eq_self_iff_eq_one hodd g).mp h.symm,
        fun h => by rw [h]; simp⟩
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  -- Compute trace of `T` in the irreducible character basis `irrepCharBasis G`
  have hdual : ∀ i : Fin (classNum G),
      ∃ j : Fin (classNum G), irrepChar G j = (irrepRep G i).dual.character := by
    intro i
    have : (irrepRep G i).dual.IsIrreducible := isIrreducible_dual (irrepRep G i)
    obtain ⟨j, hj, _⟩ := exists_unique_irrepChar_eq_of_isIrreducible G (irrepRep G i).dual
    exact ⟨j, hj⟩
  choose σ hσ using hdual
  have hT_char : ∀ i : Fin (classNum G),
      T (irrepCharBasis G i) = irrepCharBasis G (σ i) := by
    intro i
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    change irrepCharBasis G i (invClass (ConjClasses.mk g)) = irrepCharBasis G (σ i) (ConjClasses.mk g)
    rw [irrepCharBasis_apply, irrepCharBasis_apply, hinv_mk, irrepCharClassFn_mk, irrepCharClassFn_mk]
    have := congr_fun (hσ i) g
    rw [Representation.char_dual] at this
    exact this.symm
  have htr2 : LinearMap.trace ℂ (ClassFn G) T =
      ((Finset.univ.filter fun i : Fin (classNum G) => σ i = i).card : ℂ) :=
    trace_of_perm_basis (irrepCharBasis G) T σ hT_char
  have hcard1 : (Finset.univ.filter fun i : Fin (classNum G) => σ i = i).card = 1 := by
    have : ((Finset.univ.filter fun i : Fin (classNum G) => σ i = i).card : ℂ) = (1 : ℕ) := by
      rw [Nat.cast_one, ← htr2, htr1]
    exact Nat.cast_injective this
  obtain ⟨i₀, hi₀_triv, _⟩ := exists_unique_trivial_irrep G
  have hfix_iff : ∀ i : Fin (classNum G),
      σ i = i ↔ ∀ g : G, irrepChar G i g⁻¹ = irrepChar G i g := by
    intro i
    constructor
    · intro h g
      have := congr_fun (hσ i) g
      rw [h, Representation.char_dual] at this
      exact this.symm
    · intro h
      have hchar : irrepChar G i = (irrepRep G i).dual.character := by
        ext g
        rw [Representation.char_dual]
        exact (h g).symm
      have : (irrepRep G i).dual.IsIrreducible := isIrreducible_dual (irrepRep G i)
      obtain ⟨k, _, huniq⟩ := exists_unique_irrepChar_eq_of_isIrreducible G (irrepRep G i).dual
      have h1 := huniq (σ i) (hσ i)
      have h2 := huniq i hchar
      rw [h1, h2]
  have hi₀_fix : σ i₀ = i₀ := (hfix_iff i₀).mpr fun g => by rw [hi₀_triv, hi₀_triv]
  refine ⟨i₀, fun g => by rw [hi₀_triv, hi₀_triv], fun j hj => ?_⟩
  have hj_fix : σ j = j := (hfix_iff j).mpr hj
  have hmem_j : j ∈ Finset.univ.filter (fun i : Fin (classNum G) => σ i = i) := by
    simp [hj_fix]
  have hmem_i₀ : i₀ ∈ Finset.univ.filter (fun i : Fin (classNum G) => σ i = i) := by
    simp [hi₀_fix]
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard1
  rw [hk, Finset.mem_singleton] at hmem_j hmem_i₀
  rw [hmem_j, hmem_i₀]

/-- Helper: sum of an involution-invariant function over a finite set with no fixed points
is twice a partial sum, hence divisible by `2 * m` whenever every value is divisible by `m`. -/
lemma two_mul_dvd_sum_of_fixed_point_free_involution {n m : ℕ} (S : Finset (Fin n))
    (σ : Fin n → Fin n) (f : Fin n → ℕ)
    (hmem : ∀ i ∈ S, σ i ∈ S)
    (hinvol : ∀ i ∈ S, σ (σ i) = i)
    (hno_fix : ∀ i ∈ S, σ i ≠ i)
    (hinv : ∀ i ∈ S, f (σ i) = f i)
    (hdvd : ∀ i ∈ S, m ∣ f i) :
    2 * m ∣ ∑ i ∈ S, f i := by
  let S₁ := S.filter fun i => i < σ i
  let S₂ := S.filter fun i => σ i < i
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [S₁, S₂, Finset.mem_filter] at hi1 hi2
    exact lt_asymm hi1.2 hi2.2
  have hunion : S₁ ∪ S₂ = S := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hi
      rcases lt_trichotomy i (σ i) with hlt | heq | hgt
      · exact Or.inl ⟨hi, hlt⟩
      · exact absurd heq.symm (hno_fix i hi)
      · exact Or.inr ⟨hi, hgt⟩
  have hsum_eq : ∑ i ∈ S₂, f i = ∑ i ∈ S₁, f i := by
    refine Finset.sum_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [S₁, S₂, Finset.mem_filter] at hi ⊢
      exact ⟨hmem i hi.1, by rw [hinvol i hi.1]; exact hi.2⟩
    · intro i₁ hi₁ i₂ hi₂ h
      simp only [S₂, Finset.mem_filter] at hi₁ hi₂
      have := congrArg σ h
      rwa [hinvol i₁ hi₁.1, hinvol i₂ hi₂.1] at this
    · intro j hj
      simp only [S₁, S₂, Finset.mem_filter] at hj ⊢
      exact ⟨σ j, ⟨hmem j hj.1, by rw [hinvol j hj.1]; exact hj.2⟩, hinvol j hj.1⟩
    · intro i hi
      simp only [S₂, Finset.mem_filter] at hi
      exact (hinv i hi.1).symm
  rw [← hunion, Finset.sum_union hdisj, hsum_eq, ← two_mul]
  exact mul_dvd_mul_left 2 (Finset.dvd_sum fun i hi => hdvd i (Finset.mem_filter.mp hi).1)

/-- For any odd natural number `b`, `8 ∣ b^2 - 1`. -/
lemma eight_dvd_sq_sub_one_of_odd {b : ℕ} (hb : Odd b) : 8 ∣ b ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ := hb
  have h : (2 * k + 1) ^ 2 - 1 = 4 * (k * (k + 1)) := by
    have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
    omega
  rw [h]
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · refine ⟨t * (2 * t + 1), ?_⟩; ring
  · refine ⟨(2 * t + 1) * (t + 1), ?_⟩; ring

/-- For any odd natural number `b` not divisible by `3`, `24 ∣ b^2 - 1`. -/
lemma twentyfour_dvd_sq_sub_one {b : ℕ} (hb : Odd b) (h3 : ¬ 3 ∣ b) : 24 ∣ b ^ 2 - 1 := by
  have h8 : 8 ∣ b ^ 2 - 1 := eight_dvd_sq_sub_one_of_odd hb
  have h3' : 3 ∣ b ^ 2 - 1 := by
    set q := b / 3
    have hmod : b = 3 * q + 1 ∨ b = 3 * q + 2 := by omega
    rcases hmod with h1 | h2
    · refine ⟨3 * q ^ 2 + 2 * q, ?_⟩
      have : b ^ 2 = 3 * (3 * q ^ 2 + 2 * q) + 1 := by rw [h1]; ring
      omega
    · refine ⟨3 * q ^ 2 + 4 * q + 1, ?_⟩
      have : b ^ 2 = 3 * (3 * q ^ 2 + 4 * q + 1) + 1 := by rw [h2]; ring
      omega
  have hcop : Nat.Coprime 8 3 := by decide
  simpa using hcop.mul_dvd_of_dvd_of_dvd h8 h3'

/-- Core pairing lemma for finite groups of odd order: if `m ∣ (irrepDeg G i)^2 - 1` for every
non-trivial irreducible character `i`, then `2 * m ∣ Nat.card G - classNum G`. -/
lemma two_mul_dvd_card_sub_classNum_of_odd (hodd : Odd (Nat.card G)) {m : ℕ}
    (hdvd : ∀ i : Fin (classNum G), m ∣ irrepDeg G i ^ 2 - 1) :
    2 * m ∣ Nat.card G - classNum G := by
  classical
  obtain ⟨i₀, hi₀_triv, _⟩ := exists_unique_trivial_irrep G
  obtain ⟨i₁, _, hi₁_uniq⟩ := odd_card_unique_real_irrep (G := G) hodd
  have hi₀_eq : i₀ = i₁ := hi₁_uniq i₀ fun g => by rw [hi₀_triv, hi₀_triv]
  subst i₁
  have hdual : ∀ i : Fin (classNum G),
      ∃ j : Fin (classNum G), irrepChar G j = (irrepRep G i).dual.character := by
    intro i
    have : (irrepRep G i).dual.IsIrreducible := isIrreducible_dual (irrepRep G i)
    obtain ⟨j, hj, _⟩ := exists_unique_irrepChar_eq_of_isIrreducible G (irrepRep G i).dual
    exact ⟨j, hj⟩
  choose σ hσ using hdual
  have hσ_char : ∀ i g, irrepChar G (σ i) g = irrepChar G i g⁻¹ := fun i g => by
    rw [congr_fun (hσ i) g, Representation.char_dual]; rfl
  have hσ_deg : ∀ i, irrepDeg G (σ i) = irrepDeg G i := by
    intro i
    have h1 := hσ_char i 1
    simp only [inv_one, irrepChar_one] at h1
    exact Nat.cast_injective h1
  have hσ_invol : ∀ i, σ (σ i) = i := by
    intro i
    have heq : irrepChar G (σ (σ i)) = irrepChar G i := by
      ext g
      rw [hσ_char, hσ_char, inv_inv]
    obtain ⟨k, _, huniq⟩ := exists_unique_irrepChar_eq_of_isIrreducible G (irrepRep G i)
    rw [huniq (σ (σ i)) heq, huniq i rfl]
  have hσ_fix : ∀ i, σ i = i ↔ i = i₀ := by
    intro i
    constructor
    · intro h
      refine hi₁_uniq i fun g => ?_
      rw [← hσ_char, h]
    · intro hi
      rw [hi]
      have hchar : irrepChar G (σ i₀) = (Representation.trivial ℂ G ℂ).character := by
        ext g
        rw [hσ_char, hi₀_triv]
        simp [Representation.character, Representation.trivial]
      have : (Representation.trivial ℂ G ℂ).IsIrreducible := isIrreducible_trivial G
      obtain ⟨k, _, huniq⟩ := exists_unique_irrepChar_eq_of_isIrreducible G
        (Representation.trivial ℂ G ℂ)
      have htriv_i₀ : irrepChar G i₀ = (Representation.trivial ℂ G ℂ).character := by
        ext g
        rw [hi₀_triv]
        simp [Representation.character, Representation.trivial]
      rw [huniq (σ i₀) hchar, huniq i₀ htriv_i₀]
  -- Rewrite `Nat.card G - classNum G = ∑ i ∈ univ.erase i₀, (irrepDeg G i ^ 2 - 1)`
  have hdiff : Nat.card G - classNum G =
      ∑ i ∈ Finset.univ.erase i₀, (irrepDeg G i ^ 2 - 1) := by
    have hsum := sum_sq_irrepDeg G
    have hge : ∀ i : Fin (classNum G), 1 ≤ irrepDeg G i ^ 2 := fun i => by
      have := irrepDeg_pos G i
      nlinarith
    have hsub : ∑ i : Fin (classNum G), (irrepDeg G i ^ 2 - 1) + classNum G = Nat.card G := by
      rw [← hsum]
      calc ∑ i : Fin (classNum G), (irrepDeg G i ^ 2 - 1) + classNum G
          = ∑ i : Fin (classNum G), (irrepDeg G i ^ 2 - 1) + ∑ _i : Fin (classNum G), 1 := by
            simp
        _ = ∑ i : Fin (classNum G), (irrepDeg G i ^ 2 - 1 + 1) := (Finset.sum_add_distrib).symm
        _ = ∑ i : Fin (classNum G), irrepDeg G i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have := hge i
            omega
    have hdi₀ : irrepDeg G i₀ = 1 := by
      have h1 : (irrepDeg G i₀ : ℂ) = (1 : ℕ) := by
        rw [Nat.cast_one, ← irrepChar_one G i₀, hi₀_triv 1]
      exact Nat.cast_injective h1
    have herase : ∑ i : Fin (classNum G), (irrepDeg G i ^ 2 - 1) =
        ∑ i ∈ Finset.univ.erase i₀, (irrepDeg G i ^ 2 - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      simp [hdi₀]
    omega
  rw [hdiff]
  refine two_mul_dvd_sum_of_fixed_point_free_involution (Finset.univ.erase i₀) σ
    (fun i => irrepDeg G i ^ 2 - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi ⊢
    intro h
    have := congrArg σ h
    rw [hσ_invol, (hσ_fix i₀).mpr rfl] at this
    exact hi this
  · intro i _; exact hσ_invol i
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
    exact fun h => hi ((hσ_fix i).mp h)
  · intro i _; rw [hσ_deg i]
  · intro i _; exact hdvd i

/-- **Burnside's odd-order congruence (mod 16)**: for any finite group `G` of odd order,
`16 ∣ |G| - k(G)`. -/
theorem sixteen_dvd_card_sub_classNum (hodd : Odd (Nat.card G)) :
    16 ∣ Nat.card G - classNum G := by
  have h := two_mul_dvd_card_sub_classNum_of_odd (G := G) hodd (m := 8) fun i =>
    eight_dvd_sq_sub_one_of_odd (hodd.of_dvd_nat (irrepDeg_dvd_card G i))
  simpa using h

/-- **Burnside's odd-order congruence (mod 48)**: for any finite group `G` of odd order
not divisible by `3`, `48 ∣ |G| - k(G)`. -/
theorem fortyeight_dvd_card_sub_classNum (hodd : Odd (Nat.card G)) (h3 : ¬ 3 ∣ Nat.card G) :
    48 ∣ Nat.card G - classNum G := by
  have h := two_mul_dvd_card_sub_classNum_of_odd (G := G) hodd (m := 24) fun i =>
    twentyfour_dvd_sq_sub_one (hodd.of_dvd_nat (irrepDeg_dvd_card G i))
      (fun h3d => h3 (dvd_trans h3d (irrepDeg_dvd_card G i)))
  simpa using h

end OddOrderCongruences

/-!
## Section 3: Burnside's `p^a`-Class-Size Theorem for Nonabelian Simple Groups
-/

section BurnsidePrimePowerClass

/-- If `α = (∑ k, ζ k) / b` is a nonzero algebraic integer where each `ζ k` is an `m`-th root
of unity (`b ≥ 1`, `m ≥ 1`), then all `ζ k` are equal to `α`. -/
lemma eq_of_average_roots_of_unity_isIntegral {b m : ℕ} (hb : 0 < b) (hm : 0 < m)
    (ζ : Fin b → ℂ) (hζ : ∀ k : Fin b, (ζ k) ^ m = 1)
    (hα_ne : (∑ k : Fin b, ζ k) / (b : ℂ) ≠ 0)
    (hα_int : IsIntegral ℤ ((∑ k : Fin b, ζ k) / (b : ℂ))) :
    ∀ k : Fin b, ζ k = (∑ j : Fin b, ζ j) / (b : ℂ) := by
  set α : ℂ := (∑ k : Fin b, ζ k) / (b : ℂ)
  -- Express every `ζ k` as a power of the primitive `m`-th root of unity `ω = exp(2πi/m)`
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm.ne'
  have : NeZero m := ⟨hm.ne'⟩
  have hexp : ∀ k : Fin b, ∃ e : ℕ, ω ^ e = ζ k := fun k => by
    obtain ⟨e, _, he⟩ := hω.eq_pow_of_pow_eq_one (hζ k)
    exact ⟨e, he⟩
  choose e he using hexp
  have hω_int_Q : IsIntegral ℚ ω := (hω.isIntegral hm).tower_top
  -- Work inside the algebraic number field `E = ℚ(ω) ⊆ ℂ`
  let E : IntermediateField ℚ ℂ := ℚ⟮ω⟯
  have : Algebra.IsAlgebraic ℚ E := IntermediateField.isAlgebraic_adjoin_simple hω_int_Q
  let ω_E : E := IntermediateField.AdjoinSimple.gen ℚ ω
  have hω_E_pow : ω_E ^ m = 1 := by
    apply Subtype.ext
    change ω ^ m = 1
    exact hω.pow_eq_one
  have hα_mem : α ∈ E := by
    have hsum : (∑ k : Fin b, ζ k) ∈ E := by
      refine E.sum_mem fun k _ => ?_
      rw [← he k]
      exact E.pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ω) (e k)
    exact E.div_mem hsum (E.algebraMap_mem (b : ℚ))
  let α_E : E := ⟨α, hα_mem⟩
  have hα_E_eq : α_E = (∑ k : Fin b, ω_E ^ e k) / (b : E) := by
    apply Subtype.ext
    change α = E.val ((∑ k : Fin b, ω_E ^ e k) / (b : E))
    rw [map_div₀, map_sum, map_natCast]
    simp only [α]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_pow]
    exact (he k).symm
  -- Every complex conjugate `β` of `α` over `ℚ` satisfies `‖β‖ ≤ 1`
  have hα_int_Q : IsIntegral ℚ α := hα_int.tower_top
  have hα_E_int_Q : IsIntegral ℚ α_E :=
    (isIntegral_algHom_iff E.val Subtype.val_injective).mp hα_int_Q
  have hminpoly_eq : minpoly ℚ α_E = minpoly ℚ α :=
    (minpoly.algHom_eq E.val Subtype.val_injective α_E).symm
  have hconj_norm_le : ∀ β : ℂ, Polynomial.aeval β (minpoly ℚ α) = 0 → ‖β‖ ≤ 1 := by
    intro β hβ
    let L : IntermediateField ℚ E := ℚ⟮α_E⟯
    let pb := IntermediateField.adjoin.powerBasis hα_E_int_Q
    have hgen_min : minpoly ℚ pb.gen = minpoly ℚ α := by
      rw [← hminpoly_eq]
      exact (minpoly.algHom_eq L.val Subtype.val_injective pb.gen).symm
    let f : L →ₐ[ℚ] ℂ := pb.lift β (by rwa [hgen_min])
    have hf_gen : f pb.gen = β := pb.lift_gen β (by rwa [hgen_min])
    have : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := ℚ) (L := L) (A := E)
    obtain ⟨ψ, hψ⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
      (K := ℚ) (L := L) (E := E) (M := ℂ) f
    have hψ_α : ψ α_E = β := by
      have h1 := congrArg (fun g : L →ₐ[ℚ] ℂ => g pb.gen) hψ
      change ψ α_E = f pb.gen at h1
      exact h1.trans hf_gen
    have hψ_ω_pow : (ψ ω_E) ^ m = 1 := by
      rw [← map_pow, hω_E_pow, map_one]
    have hψ_ω_norm : ‖ψ ω_E‖ = 1 := by
      have hp : ‖ψ ω_E‖ ^ m = 1 := by
        rw [← norm_pow, hψ_ω_pow, norm_one]
      have hnn : 0 ≤ ‖ψ ω_E‖ := norm_nonneg _
      nlinarith [pow_left_inj₀ hnn zero_le_one hm.ne' |>.mp (by simpa using hp)]
    have hβ_eq : β = (∑ k : Fin b, (ψ ω_E) ^ e k) / (b : ℂ) := by
      rw [← hψ_α, hα_E_eq, map_div₀, map_sum, map_natCast]
      congr 1
      exact Finset.sum_congr rfl fun k _ => map_pow ψ ω_E (e k)
    rw [hβ_eq, norm_div, Complex.norm_natCast]
    have hsum_le : ‖∑ k : Fin b, (ψ ω_E) ^ e k‖ ≤ (b : ℝ) := by
      calc ‖∑ k : Fin b, (ψ ω_E) ^ e k‖
          ≤ ∑ k : Fin b, ‖(ψ ω_E) ^ e k‖ := norm_sum_le _ _
        _ = ∑ _k : Fin b, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_pow, hψ_ω_norm, one_pow]
        _ = (b : ℝ) := by simp
    exact (div_le_one (Nat.cast_pos.mpr hb)).mpr hsum_le
  -- Now compare the product of norms of all roots of `minpoly ℚ α` with `|P_ℤ(0)| ≥ 1`
  let P_Z : Polynomial ℤ := minpoly ℤ α
  have hP_Q_eq : minpoly ℚ α = P_Z.map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hα_int
  let P_C : Polynomial ℂ := (minpoly ℚ α).map (algebraMap ℚ ℂ)
  have hP_C_eq : P_C = P_Z.map (algebraMap ℤ ℂ) := by
    simp only [P_C, hP_Q_eq, Polynomial.map_map]
    congr 1
  have hP_C_monic : P_C.Monic := (minpoly.monic hα_int_Q).map _
  have hP_C_splits : P_C.Splits := IsAlgClosed.splits P_C
  have hP_C_ne : P_C ≠ 0 := hP_C_monic.ne_zero
  -- Constant term of `P_Z` is nonzero since `P_Z` is irreducible and `α ≠ 0`
  have hc0_ne : P_Z.coeff 0 ≠ 0 := by
    intro hc0
    have hX_dvd : Polynomial.X ∣ P_Z := Polynomial.X_dvd_iff.mpr hc0
    obtain ⟨q, hq⟩ := hX_dvd
    have hirr : Irreducible P_Z := minpoly.irreducible hα_int
    rcases hirr.isUnit_or_isUnit hq with hX | hq_unit
    · exact Polynomial.not_isUnit_X hX
    · have hq_deg : q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hq_unit
      have hq_monic : q.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [(minpoly.monic hα_int).leadingCoeff, Polynomial.leadingCoeff_mul,
          Polynomial.leadingCoeff_X, one_mul] at hlc
        exact hlc.symm
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg
      rw [hq1, mul_one] at hq
      have h0 := minpoly.aeval ℤ α
      change Polynomial.aeval α P_Z = 0 at h0
      rw [hq, Polynomial.aeval_X] at h0
      exact hα_ne h0
  have hc0_norm_ge : (1 : ℝ) ≤ ‖(P_Z.coeff 0 : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have h1 : (1 : ℤ) ≤ |P_Z.coeff 0| := Int.one_le_abs hc0_ne
    exact_mod_cast h1
  -- Product of norms of roots of `P_C` equals `‖(P_Z.coeff 0 : ℂ)‖`
  have hnorm_prod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
    intro s
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [ih]
  have hprod_eq : (P_C.roots.map fun r => ‖r‖).prod = ‖(P_Z.coeff 0 : ℂ)‖ := by
    have hev0 := hP_C_splits.eval_eq_prod_roots_of_monic hP_C_monic 0
    have hlhs : P_C.eval 0 = (P_Z.coeff 0 : ℂ) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, hP_C_eq, Polynomial.coeff_map]
      simp
    rw [hlhs] at hev0
    have hnorm := congrArg norm hev0
    rw [hnorm_prod, Multiset.map_map] at hnorm
    have hneg : ∀ r : ℂ, ‖(0 : ℂ) - r‖ = ‖r‖ := fun r => by simp
    simpa [Function.comp, hneg] using hnorm.symm
  -- `α` is a root of `P_C`, and all roots of `P_C` have norm `≤ 1`
  have hα_mem_roots : α ∈ P_C.roots := by
    rw [Polynomial.mem_roots hP_C_ne, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
    exact minpoly.aeval ℚ α
  have hroot_le : ∀ r ∈ P_C.roots, ‖r‖ ≤ 1 := by
    intro r hr
    apply hconj_norm_le r
    have h1 := (Polynomial.mem_roots hP_C_ne).mp hr
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at h1
    exact h1
  have hmultiset_prod_le : ∀ s : Multiset ℝ, (∀ x ∈ s, 0 ≤ x) → (∀ x ∈ s, x ≤ 1) → s.prod ≤ 1 := by
    intro s hnn hle
    induction s using Multiset.induction with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.prod_cons]
      have ha0 : 0 ≤ a := hnn a (Multiset.mem_cons_self a s)
      have ha1 : a ≤ 1 := hle a (Multiset.mem_cons_self a s)
      have hs1 : s.prod ≤ 1 := ih (fun x hx => hnn x (Multiset.mem_cons_of_mem hx))
        (fun x hx => hle x (Multiset.mem_cons_of_mem hx))
      have hs0 : 0 ≤ s.prod := Multiset.prod_nonneg (fun x hx => hnn x (Multiset.mem_cons_of_mem hx))
      nlinarith
  have hα_norm_ge : (1 : ℝ) ≤ ‖α‖ := by
    obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem hα_mem_roots
    have hprod_le : (P_C.roots.map fun r => ‖r‖).prod ≤ ‖α‖ := by
      rw [ht, Multiset.map_cons, Multiset.prod_cons]
      have ht_le : (t.map fun r => ‖r‖).prod ≤ 1 := by
        refine hmultiset_prod_le _ ?_ ?_
        · intro x hx
          obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
          exact norm_nonneg r
        · intro x hx
          obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
          exact hroot_le r (ht ▸ Multiset.mem_cons_of_mem hr)
      calc ‖α‖ * (t.map fun r => ‖r‖).prod ≤ ‖α‖ * 1 :=
            mul_le_mul_of_nonneg_left ht_le (norm_nonneg α)
        _ = ‖α‖ := mul_one _
    linarith [hc0_norm_ge, hprod_eq, hprod_le]
  have hα_norm_le : ‖α‖ ≤ 1 := hconj_norm_le α (minpoly.aeval ℚ α)
  have hα_norm : ‖α‖ = 1 := le_antisymm hα_norm_le hα_norm_ge
  -- Equality in triangle inequality: all `ζ k` equal `α`
  have hζ_norm : ∀ k : Fin b, ‖ζ k‖ = 1 := fun k => by
    have hp : ‖ζ k‖ ^ m = 1 := by rw [← norm_pow, hζ k, norm_one]
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne').mp (by simpa using hp)
  let u : ℂ := star α
  have hu_norm : ‖u‖ = 1 := by simp [u, hα_norm]
  have hu_mul : u * α = 1 := by
    have h1 : Complex.normSq α = 1 := by rw [Complex.normSq_eq_norm_sq, hα_norm, one_pow]
    have h2 : u * α = (Complex.normSq α : ℂ) := by
      simpa [u, mul_comm] using Complex.mul_conj α
    rw [h2, h1, Complex.ofReal_one]
  have hsum_u : ∑ k : Fin b, (u * ζ k).re = (b : ℝ) := by
    have h1 : ∑ k : Fin b, u * ζ k = (b : ℂ) := by
      rw [← Finset.mul_sum]
      have hsum_eq : ∑ k : Fin b, ζ k = (b : ℂ) * α := by
        simp only [α]
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb.ne')]
      rw [hsum_eq, ← mul_assoc, mul_comm u (b : ℂ), mul_assoc, hu_mul, mul_one]
    have hre := congrArg Complex.re h1
    simpa [map_sum] using hre
  have hre_le : ∀ k : Fin b, (u * ζ k).re ≤ 1 := fun k => by
    calc (u * ζ k).re ≤ ‖u * ζ k‖ := Complex.re_le_norm _
      _ = ‖u‖ * ‖ζ k‖ := norm_mul _ _
      _ = 1 := by rw [hu_norm, hζ_norm k, mul_one]
  have hre_eq : ∀ k : Fin b, (u * ζ k).re = 1 := by
    have hsum0 : ∑ k : Fin b, (1 - (u * ζ k).re) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hsum_u, sub_self]
    intro k
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sub_nonneg.mpr (hre_le j))).mp
      hsum0 k (Finset.mem_univ k)
    linarith
  intro k
  have hnsq : Complex.normSq (u * ζ k) = 1 := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, hu_norm, hζ_norm k]
    norm_num
  have him : (u * ζ k).im = 0 := by
    have hdef : Complex.normSq (u * ζ k) = (u * ζ k).re ^ 2 + (u * ζ k).im ^ 2 := by
      rw [Complex.normSq_apply]; ring
    rw [hre_eq k] at hdef
    nlinarith [sq_nonneg (u * ζ k).im]
  have huζ1 : u * ζ k = 1 := Complex.ext (hre_eq k) him
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, zero_mul] at hu_mul
    exact zero_ne_one hu_mul
  calc ζ k = (u * α) * ζ k := by rw [hu_mul, one_mul]
    _ = α * (u * ζ k) := by ring
    _ = α := by rw [huζ1, mul_one]

/-- **Burnside's `p^a`-class-size theorem for nonabelian simple groups** (`SOLVABILITY.md` §1):
in a finite nonabelian simple group `G`, no nonidentity conjugacy class has prime-power size. -/
theorem not_prime_pow_conjClass_card_of_isSimpleGroup {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hnonab : ∃ a b : G, a * b ≠ b * a)
    {x : G} (hx : x ≠ 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Nat.card (ConjClasses.mk x).carrier ≠ p ^ k := by
  let _ : Fintype G := Fintype.ofFinite G
  classical
  intro hcard
  -- Center of a nonabelian simple group is trivial
  have hcenter_bot : Subgroup.center G = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G) with h | h
    · exact h
    · exfalso
      obtain ⟨a, b, hab⟩ := hnonab
      have ha : a ∈ Subgroup.center G := by rw [h]; trivial
      exact hab ((Subgroup.mem_center_iff.mp ha b).symm)
  -- Step 1: From the regular character at `x ≠ 1`, find a nontrivial irrep `j` with `¬ p ∣ d_j` and `χ_j(x) ≠ 0`
  obtain ⟨i₀, hi₀_triv, _⟩ := exists_unique_trivial_irrep G
  have hdi₀ : irrepDeg G i₀ = 1 := by
    have h1 : (irrepDeg G i₀ : ℂ) = (1 : ℕ) := by
      rw [Nat.cast_one, ← irrepChar_one G i₀, hi₀_triv 1]
    exact Nat.cast_injective h1
  have hreg : ∑ j : Fin (classNum G), (irrepDeg G j : ℂ) * irrepChar G j x = 0 := by
    have h := sum_irrepDeg_mul_irrepChar G x
    rwa [ite_eq_right_iff.mpr (fun h => absurd h hx)] at h
  have hex_j : ∃ j : Fin (classNum G), j ≠ i₀ ∧ ¬ p ∣ irrepDeg G j ∧ irrepChar G j x ≠ 0 := by
    by_contra hall
    push Not at hall
    have hterm : ∀ j ∈ Finset.univ.erase i₀,
        IsIntegral ℤ (((irrepDeg G j : ℂ) * irrepChar G j x) / (p : ℂ)) := by
      intro j hj
      have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      by_cases hpd : p ∣ irrepDeg G j
      · obtain ⟨q, hq⟩ := hpd
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have heq : ((irrepDeg G j : ℂ) * irrepChar G j x) / (p : ℂ) = (q : ℂ) * irrepChar G j x := by
          rw [hq, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _ hp0]
        rw [heq]
        have hq_int : IsIntegral ℤ (q : ℂ) := by
          simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (q : ℤ)))
        exact hq_int.mul (irrepChar_isIntegral G j x)
      · have h0 : irrepChar G j x = 0 := hall j hjne hpd
        simp [h0, isIntegral_zero]
    have hsum_erase : (1 : ℂ) + ∑ j ∈ Finset.univ.erase i₀, (irrepDeg G j : ℂ) * irrepChar G j x = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hreg
      simpa [hdi₀, hi₀_triv x] using hreg
    have hint_rat : IsIntegral ℤ (((-1 : ℚ) / (p : ℚ) : ℚ) : ℂ) := by
      have heq : (((-1 : ℚ) / (p : ℚ) : ℚ) : ℂ) =
          ∑ j ∈ Finset.univ.erase i₀, ((irrepDeg G j : ℂ) * irrepChar G j x) / (p : ℂ) := by
        push_cast
        have hsum_eq : ∑ j ∈ Finset.univ.erase i₀, (irrepDeg G j : ℂ) * irrepChar G j x = -1 := by
          linear_combination hsum_erase
        rw [← hsum_eq, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      exact IsIntegral.sum _ hterm
    obtain ⟨z, hz⟩ := exists_int_of_isIntegral_rat_cast hint_rat
    have hzmul : (z : ℚ) * (p : ℚ) = -1 := by
      rw [hz, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    have hzmul_int : z * (p : ℤ) = -1 := by exact_mod_cast hzmul
    have hp_dvd_one : (p : ℤ) ∣ 1 := ⟨-z, by linarith⟩
    have hp_le : p ≤ 1 := by
      have : p ∣ 1 := Int.ofNat_dvd.mp hp_dvd_one
      exact Nat.le_of_dvd one_pos this
    exact absurd hp.two_le (by omega)
  obtain ⟨j, hj_ne, hpd_not, hχx_ne⟩ := hex_j
  set b : ℕ := irrepDeg G j
  have hb_pos : 0 < b := irrepDeg_pos G j
  have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
  -- Step 2: By Bézout, `α = χ_j(x) / b` is a nonzero algebraic integer
  set α : ℂ := irrepChar G j x / (b : ℂ)
  have hα_ne : α ≠ 0 := div_ne_zero hχx_ne hb0
  have hcs_int : IsIntegral ℤ ((p ^ k : ℂ) * irrepChar G j x / (b : ℂ)) := by
    have h := isIntegral_classSum_scalar G j x
    rwa [hcard, Nat.cast_pow] at h
  have hcop : Nat.Coprime (p ^ k) b := (hp.coprime_iff_not_dvd.mpr hpd_not).pow_left k
  have hbez : ((Nat.gcdA (p ^ k) b : ℤ) : ℂ) * (p ^ k : ℂ) +
      ((Nat.gcdB (p ^ k) b : ℤ) : ℂ) * (b : ℂ) = 1 := by
    have hg := Nat.gcd_eq_gcd_ab (p ^ k) b
    rw [hcop.gcd_eq_one] at hg
    have hC := congrArg (Int.cast (R := ℂ)) hg
    simpa [mul_comm] using hC.symm
  have hα_int : IsIntegral ℤ α := by
    have hcomb : α = ((Nat.gcdA (p ^ k) b : ℤ) : ℂ) * ((p ^ k : ℂ) * irrepChar G j x / (b : ℂ)) +
        ((Nat.gcdB (p ^ k) b : ℤ) : ℂ) * irrepChar G j x := by
      have h1 : ((Nat.gcdA (p ^ k) b : ℤ) : ℂ) * ((p ^ k : ℂ) * irrepChar G j x / (b : ℂ)) +
          ((Nat.gcdB (p ^ k) b : ℤ) : ℂ) * irrepChar G j x =
          (((Nat.gcdA (p ^ k) b : ℤ) : ℂ) * (p ^ k : ℂ) +
            ((Nat.gcdB (p ^ k) b : ℤ) : ℂ) * (b : ℂ)) * (irrepChar G j x / (b : ℂ)) := by
        field_simp [hb0]
      rw [h1, hbez, one_mul]
    rw [hcomb]
    have hA_int : IsIntegral ℤ ((Nat.gcdA (p ^ k) b : ℤ) : ℂ) :=
      isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := Nat.gcdA (p ^ k) b)
    have hB_int : IsIntegral ℤ ((Nat.gcdB (p ^ k) b : ℤ) : ℂ) :=
      isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := Nat.gcdB (p ^ k) b)
    exact (hA_int.mul hcs_int).add (hB_int.mul (irrepChar_isIntegral G j x))
  -- Step 3: All eigenvalues of `f = irrepRep G j x` are `m`-th roots of unity and equal `α`
  set f : Module.End ℂ (Fin b → ℂ) := irrepRep G j x
  set m : ℕ := orderOf x
  have hm_pos : 0 < m := orderOf_pos x
  have hf_pow : f ^ m = 1 := by
    change (irrepRep G j x) ^ m = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hf_splits : f.charpoly.Splits := IsAlgClosed.splits f.charpoly
  have hroots_card : f.charpoly.roots.card = b := by
    rw [← hf_splits.natDegree_eq_card_roots, LinearMap.charpoly_natDegree,
      Module.finrank_fin_fun]
  have hroot_pow : ∀ r ∈ f.charpoly.roots, r ^ m = 1 := by
    intro r hr
    have heig : f.HasEigenvalue r :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly f r).mpr (Polynomial.isRoot_of_mem_roots hr)
    obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
    exact smul_left_injective ℂ hv.2 <| by
      have hpow := hv.pow_apply m
      rw [hf_pow] at hpow
      simpa using hpow.symm
  -- Index `f.charpoly.roots` by `Fin b`
  let L : List ℂ := f.charpoly.roots.toList
  have hL_len : L.length = b := by
    rw [Multiset.length_toList, hroots_card]
  let ζ : Fin b → ℂ := fun t => L.get (t.cast hL_len.symm)
  have hζ_mem : ∀ t : Fin b, ζ t ∈ f.charpoly.roots := fun t => by
    rw [← Multiset.mem_toList]
    exact List.get_mem L _
  have hζ_pow : ∀ t : Fin b, (ζ t) ^ m = 1 := fun t => hroot_pow _ (hζ_mem t)
  have hlist_sum : ∀ l : List ℂ, ∑ t : Fin l.length, l.get t = l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      simp
  have hsum_ζ : ∑ t : Fin b, ζ t = irrepChar G j x := by
    have htr : irrepChar G j x = f.charpoly.roots.sum := by
      change LinearMap.trace ℂ (Fin b → ℂ) f = f.charpoly.roots.sum
      exact Module.End.trace_eq_sum_roots_charpoly_of_splits hf_splits
    rw [htr, ← Multiset.sum_toList]
    change ∑ t : Fin b, L.get (t.cast hL_len.symm) = L.sum
    rw [← hlist_sum L]
    exact Fintype.sum_equiv (finCongr hL_len.symm) _ _ fun _ => rfl
  have hζ_eq : ∀ t : Fin b, ζ t = α := by
    have hα_eq : α = (∑ t : Fin b, ζ t) / (b : ℂ) := by rw [hsum_ζ]
    intro t
    rw [hα_eq]
    exact eq_of_average_roots_of_unity_isIntegral hb_pos hm_pos ζ hζ_pow
      (hα_eq ▸ hα_ne) (hα_eq ▸ hα_int) t
  have hall_roots_eq : ∀ r ∈ f.charpoly.roots, r = α := by
    intro r hr
    have hrL : r ∈ L := Multiset.mem_toList.mpr hr
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hrL
    rw [← hidx]
    exact hζ_eq (idx.cast hL_len)
  -- Step 4: `minpoly ℂ f` divides `X^m - 1` (separable!) and `f.charpoly`, so `minpoly ℂ f = X - C α`
  have hmin_dvd_pow : minpoly ℂ f ∣ Polynomial.X ^ m - 1 := by
    refine minpoly.dvd ℂ f ?_
    simp [hf_pow]
  have hmin_dvd_char : minpoly ℂ f ∣ f.charpoly :=
    minpoly.dvd ℂ f (LinearMap.aeval_self_charpoly f)
  have hsep_pow : (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr hm_pos.ne') one_ne_zero
  have hsep_min : (minpoly ℂ f).Separable :=
    Polynomial.Separable.of_dvd (by simpa using hsep_pow) hmin_dvd_pow
  have hnodup : (minpoly ℂ f).roots.Nodup := Polynomial.nodup_roots hsep_min
  have hmin_int : IsIntegral ℂ f := IsIntegral.of_finite ℂ f
  have hmin_monic : (minpoly ℂ f).Monic := minpoly.monic hmin_int
  have hmin_splits : (minpoly ℂ f).Splits := IsAlgClosed.splits (minpoly ℂ f)
  have hmin_roots_sub : ∀ r ∈ (minpoly ℂ f).roots, r = α := by
    intro r hr
    have hchar_ne : f.charpoly ≠ 0 := f.charpoly_monic.ne_zero
    exact hall_roots_eq r (Multiset.mem_of_le (Polynomial.roots.le_of_dvd hchar_ne hmin_dvd_char) hr)
  have hmin_deg_pos : 0 < (minpoly ℂ f).natDegree := minpoly.natDegree_pos hmin_int
  have hmin_roots_card_pos : 0 < (minpoly ℂ f).roots.card := by
    rw [← hmin_splits.natDegree_eq_card_roots]
    exact hmin_deg_pos
  have hmin_roots_eq : (minpoly ℂ f).roots = {α} := by
    obtain ⟨r, hr⟩ := Multiset.card_pos_iff_exists_mem.mp hmin_roots_card_pos
    have hrα : r = α := hmin_roots_sub r hr
    subst hrα
    ext s
    by_cases hs : s = α
    · subst hs
      have hle : Multiset.count α (minpoly ℂ f).roots ≤ 1 :=
        Multiset.nodup_iff_count_le_one.mp hnodup α
      have hge : 1 ≤ Multiset.count α (minpoly ℂ f).roots :=
        Multiset.count_pos.mpr hr
      simp [le_antisymm hle hge]
    · have h0 : s ∉ (minpoly ℂ f).roots := fun h => hs (hmin_roots_sub s h)
      simp [Multiset.count_eq_zero_of_notMem h0, hs]
  have hmin_eq : minpoly ℂ f = Polynomial.X - Polynomial.C α := by
    rw [hmin_splits.eq_prod_roots_of_monic hmin_monic, hmin_roots_eq]
    simp
  have hf_scalar : f = α • (1 : Module.End ℂ (Fin b → ℂ)) := by
    have h0 := minpoly.aeval ℂ f
    rw [hmin_eq, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one] at h0
    exact sub_eq_zero.mp h0
  have hmat_scalar : irrepMat G j x = Matrix.scalar (Fin b) α := by
    apply Matrix.toLin'.injective
    change f = Matrix.toLin' (Matrix.scalar (Fin b) α)
    rw [hf_scalar]
    ext v r
    simp [Matrix.scalar_apply, Pi.single_apply]
  -- Step 5: Simplicity forces `irrepMat G j` to be injective, so `x ∈ center G = ⊥`, contradiction!
  have hker_bot : MonoidHom.ker (irrepMat G j) = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (MonoidHom.ker (irrepMat G j)) with h | h
    · exact h
    · exfalso
      have htriv : ∀ g : G, irrepMat G j g = 1 := fun g => by
        have hg : g ∈ MonoidHom.ker (irrepMat G j) := by rw [h]; trivial
        exact MonoidHom.mem_ker.mp hg
      have hchar_const : ∀ g : G, irrepChar G j g = (b : ℂ) := fun g => by
        rw [irrepChar_eq_trace, htriv g]
        simp [Matrix.trace, b]
      have horth := irrepChar_orthonormal G j i₀
      rw [ite_eq_right_iff.mpr (fun h => absurd h hj_ne)] at horth
      simp_rw [hchar_const, hi₀_triv, mul_one] at horth
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card,
        ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul] at horth
      exact hb0 horth
  have hmat_inj : Function.Injective (irrepMat G j) :=
    (MonoidHom.ker_eq_bot_iff (irrepMat G j)).mp hker_bot
  have hx_center : x ∈ Subgroup.center G := by
    rw [Subgroup.mem_center_iff]
    intro g
    apply hmat_inj
    rw [map_mul, map_mul, hmat_scalar]
    exact (Matrix.scalar_comm α (Commute.all _) (irrepMat G j g)).symm
  rw [hcenter_bot, Subgroup.mem_bot] at hx_center
  exact hx hx_center

end BurnsidePrimePowerClass

/-!
## Section 4: Brauer's Permutation Lemma and Invariant Character Lower Bound
-/

section BrauerPermutation

/-- **Brauer's permutation lemma** for a group automorphism `φ : G ≃* G`: the number of
conjugacy classes fixed by `φ` equals the number of irreducible complex characters fixed by `φ`. -/
theorem card_fixed_conjClasses_eq_card_fixed_irreps {G : Type*} [Group G] [Finite G]
    (φ : G ≃* G) :
    Nat.card { c : ConjClasses G // c.map φ.toMonoidHom = c } =
      Nat.card { i : Fin (classNum G) // ∀ g : G, irrepChar G i (φ g) = irrepChar G i g } := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  classical
  -- Linear operator `T : ClassFn G →ₗ[ℂ] ClassFn G` given by `(T f) c = f (c.map φ)`
  let mapClass : ConjClasses G → ConjClasses G := ConjClasses.map φ.toMonoidHom
  let mapClassInv : ConjClasses G → ConjClasses G := ConjClasses.map φ.symm.toMonoidHom
  have hmap_inv : ∀ c : ConjClasses G, mapClass (mapClassInv c) = c := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    change ConjClasses.mk (φ (φ.symm g)) = ConjClasses.mk g
    simp
  have hinv_map : ∀ c : ConjClasses G, mapClassInv (mapClass c) = c := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    change ConjClasses.mk (φ.symm (φ g)) = ConjClasses.mk g
    simp
  let T : ClassFn G →ₗ[ℂ] ClassFn G :=
    { toFun := fun f c => f (mapClass c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Trace in the standard class-indicator basis
  have hT_std : ∀ c : ConjClasses G,
      T (Pi.basisFun ℂ (ConjClasses G) c) = Pi.basisFun ℂ (ConjClasses G) (mapClassInv c) := by
    intro c
    ext d
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Pi.basisFun_apply, Pi.single_apply]
    have : mapClass d = c ↔ d = mapClassInv c := by
      constructor
      · intro h; rw [← h, hinv_map]
      · intro h; rw [h, hmap_inv]
    simp [this]
  have htr1 : LinearMap.trace ℂ (ClassFn G) T =
      ((Finset.univ.filter fun c : ConjClasses G => mapClass c = c).card : ℂ) := by
    rw [trace_of_perm_basis (Pi.basisFun ℂ (ConjClasses G)) T mapClassInv hT_std]
    congr 2
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; conv_lhs => rw [← h]; exact hmap_inv c
    · intro h
      calc mapClassInv c = mapClassInv (mapClass c) := by rw [h]
        _ = c := hinv_map c
  -- For each `i`, the twisted representation `ρ_i ∘ φ` is irreducible, hence equals `ρ_{τ i}`
  have htwist : ∀ i : Fin (classNum G),
      ∃ j : Fin (classNum G), ∀ g : G, irrepChar G j g = irrepChar G i (φ g) := by
    intro i
    let ρ' : Representation ℂ G (Fin (irrepDeg G i) → ℂ) := (irrepRep G i).comp φ.toMonoidHom
    have hρ'_irr : ρ'.IsIrreducible := by
      have : Nontrivial (Subrepresentation ρ') := by
        refine ⟨⊥, ⊤, fun h => ?_⟩
        let e0 : Fin (irrepDeg G i) → ℂ := Pi.single 0 1
        have hmem : e0 ∈ (⊥ : Subrepresentation ρ').toSubmodule := by rw [h]; trivial
        have h0 := congr_fun ((Submodule.mem_bot ℂ).mp hmem) 0
        simp [e0] at h0
      refine ⟨fun W => ?_⟩
      let W0 : Subrepresentation (irrepRep G i) :=
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun g v hv => by
            have := W.apply_mem_toSubmodule (φ.symm g) hv
            simpa [ρ'] using this }
      rcases IsSimpleOrder.eq_bot_or_eq_top W0 with h | h
      · left
        apply Subrepresentation.toSubmodule_injective
        ext x
        exact Iff.of_eq (congrArg (fun S : Subrepresentation (irrepRep G i) => x ∈ S.toSubmodule) h)
      · right
        apply Subrepresentation.toSubmodule_injective
        ext x
        exact Iff.of_eq (congrArg (fun S : Subrepresentation (irrepRep G i) => x ∈ S.toSubmodule) h)
    obtain ⟨j, hj, _⟩ := exists_unique_irrepChar_eq_of_isIrreducible G ρ'
    exact ⟨j, fun g => congr_fun hj g⟩
  choose τ hτ using htwist
  have hT_char : ∀ i : Fin (classNum G), T (irrepCharBasis G i) = irrepCharBasis G (τ i) := by
    intro i
    ext c
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    change irrepCharBasis G i (mapClass (ConjClasses.mk g)) = irrepCharBasis G (τ i) (ConjClasses.mk g)
    rw [irrepCharBasis_apply, irrepCharBasis_apply]
    change irrepCharClassFn G i (ConjClasses.mk (φ g)) = irrepCharClassFn G (τ i) (ConjClasses.mk g)
    rw [irrepCharClassFn_mk, irrepCharClassFn_mk]
    exact (hτ i g).symm
  have htr2 : LinearMap.trace ℂ (ClassFn G) T =
      ((Finset.univ.filter fun i : Fin (classNum G) => τ i = i).card : ℂ) :=
    trace_of_perm_basis (irrepCharBasis G) T τ hT_char
  have hcard_eq : (Finset.univ.filter fun c : ConjClasses G => mapClass c = c).card =
      (Finset.univ.filter fun i : Fin (classNum G) => τ i = i).card :=
    Nat.cast_injective (R := ℂ) (htr1.symm.trans htr2)
  have hτ_fix_iff : ∀ i : Fin (classNum G),
      τ i = i ↔ ∀ g : G, irrepChar G i (φ g) = irrepChar G i g := by
    intro i
    constructor
    · intro h g
      have := hτ i g
      rw [h] at this
      exact this.symm
    · intro h
      have heq : irrepChar G (τ i) = irrepChar G i := by
        ext g
        rw [hτ i g, h g]
      obtain ⟨k, _, huniq⟩ := exists_unique_irrepChar_eq_of_isIrreducible G (irrepRep G i)
      rw [huniq (τ i) heq, huniq i rfl]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype]
  rw [hcard_eq]
  congr 1
  ext i
  simp [hτ_fix_iff]

/-- If `K ◁ A` with `A ⧸ K` abelian and `φ : A ≃* A` induces the identity on `A ⧸ K`, then
`φ` fixes at least `|A ⧸ K|` conjugacy classes of `A`. (Used in `PROOF.md` §5.1 for order 263169.) -/
theorem card_quotient_le_card_fixed_conjClasses {A : Type*} [Group A] [Finite A]
    (K : Subgroup A) [K.Normal]
    (hcomm : ∀ x y : A ⧸ K, x * y = y * x)
    (φ : A ≃* A)
    (hφ : ∀ a : A, QuotientGroup.mk (s := K) (φ a) = QuotientGroup.mk a) :
    Nat.card (A ⧸ K) ≤ Nat.card { c : ConjClasses A // c.map φ.toMonoidHom = c } := by
  let Q := A ⧸ K
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype Q := Fintype.ofFinite Q
  classical
  -- Since `Q` is abelian, `classNum Q = Nat.card Q` and every irrep of `Q` has degree `1`
  have hclass_Q : classNum Q = Nat.card Q := by
    have hbij : Function.Bijective (@ConjClasses.mk Q _) := by
      refine ⟨fun x y hxy => ?_, ConjClasses.mk_surjective⟩
      obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy)
      rw [← hc, hcomm c x, mul_assoc, mul_inv_cancel, mul_one]
    exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
  have hdeg_Q : ∀ i : Fin (classNum Q), irrepDeg Q i = 1 := by
    have hsum := sum_sq_irrepDeg Q
    rw [← hclass_Q] at hsum
    have hge : ∀ i : Fin (classNum Q), 1 ≤ irrepDeg Q i ^ 2 := fun i => by
      have := irrepDeg_pos Q i; nlinarith
    have hsum1 : ∑ i : Fin (classNum Q), (irrepDeg Q i ^ 2 - 1) = 0 := by
      have : ∑ i : Fin (classNum Q), (irrepDeg Q i ^ 2 - 1) + classNum Q = classNum Q := by
        calc ∑ i : Fin (classNum Q), (irrepDeg Q i ^ 2 - 1) + classNum Q
            = ∑ i : Fin (classNum Q), (irrepDeg Q i ^ 2 - 1) + ∑ _i : Fin (classNum Q), 1 := by
              simp
          _ = ∑ i : Fin (classNum Q), (irrepDeg Q i ^ 2 - 1 + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin (classNum Q), irrepDeg Q i ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_; have := hge i; omega
          _ = classNum Q := hsum
      omega
    intro i
    have hi0 := (Finset.sum_eq_zero_iff.mp hsum1) i (Finset.mem_univ i)
    have hpos := irrepDeg_pos Q i
    have hsq1 : irrepDeg Q i ^ 2 = 1 := by
      have := hge i
      omega
    nlinarith
  -- Inflate each 1-dimensional irrep of `Q` along `QuotientGroup.mk' K : A →* Q`
  have hinfl_irr : ∀ i : Fin (classNum Q),
      Representation.IsIrreducible
        (show Representation ℂ A (Fin (irrepDeg Q i) → ℂ) from
          (irrepRep Q i).comp (QuotientGroup.mk' K)) := by
    intro i
    let ρ_inf : Representation ℂ A (Fin (irrepDeg Q i) → ℂ) :=
      (irrepRep Q i).comp (QuotientGroup.mk' K)
    have : Nontrivial (Subrepresentation ρ_inf) := by
      refine ⟨⊥, ⊤, fun h => ?_⟩
      let e0 : Fin (irrepDeg Q i) → ℂ := Pi.single 0 1
      have hmem : e0 ∈ (⊥ : Subrepresentation ρ_inf).toSubmodule := by rw [h]; trivial
      have h0 := congr_fun ((Submodule.mem_bot ℂ).mp hmem) 0
      simp [e0] at h0
    refine ⟨fun W => ?_⟩
    let W0 : Subrepresentation (irrepRep Q i) :=
      { toSubmodule := W.toSubmodule
        apply_mem_toSubmodule := fun q v hv => by
          obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
          exact W.apply_mem_toSubmodule a hv }
    rcases IsSimpleOrder.eq_bot_or_eq_top W0 with h | h
    · left
      apply Subrepresentation.toSubmodule_injective
      ext x
      exact Iff.of_eq (congrArg (fun S : Subrepresentation (irrepRep Q i) => x ∈ S.toSubmodule) h)
    · right
      apply Subrepresentation.toSubmodule_injective
      ext x
      exact Iff.of_eq (congrArg (fun S : Subrepresentation (irrepRep Q i) => x ∈ S.toSubmodule) h)
  let infl : Fin (classNum Q) → { j : Fin (classNum A) // ∀ a : A, irrepChar A j (φ a) = irrepChar A j a } :=
    fun i =>
      let ρ_inf : Representation ℂ A (Fin (irrepDeg Q i) → ℂ) :=
        (irrepRep Q i).comp (QuotientGroup.mk' K)
      have : ρ_inf.IsIrreducible := hinfl_irr i
      let hex := exists_unique_irrepChar_eq_of_isIrreducible A ρ_inf
      ⟨hex.choose, fun a => by
        have hchar := hex.choose_spec.1
        rw [congr_fun hchar (φ a), congr_fun hchar a]
        change irrepChar Q i (QuotientGroup.mk (φ a)) = irrepChar Q i (QuotientGroup.mk a)
        rw [hφ a]⟩
  have hinfl_char : ∀ (i : Fin (classNum Q)) (a : A),
      irrepChar A (infl i).1 a = irrepChar Q i (QuotientGroup.mk a) := by
    intro i a
    let ρ_inf : Representation ℂ A (Fin (irrepDeg Q i) → ℂ) :=
      (irrepRep Q i).comp (QuotientGroup.mk' K)
    have : ρ_inf.IsIrreducible := hinfl_irr i
    exact congr_fun (exists_unique_irrepChar_eq_of_isIrreducible A ρ_inf).choose_spec.1 a
  have hinfl_inj : Function.Injective infl := by
    intro i₁ i₂ h
    have hval : (infl i₁).1 = (infl i₂).1 := congrArg Subtype.val h
    have hchar_eq : irrepChar Q i₁ = irrepChar Q i₂ := by
      ext q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      rw [← hinfl_char i₁ a, ← hinfl_char i₂ a, hval]
    obtain ⟨k, _, huniq⟩ := exists_unique_irrepChar_eq_of_isIrreducible Q (irrepRep Q i₂)
    rw [huniq i₁ hchar_eq, huniq i₂ rfl]
  rw [card_fixed_conjClasses_eq_card_fixed_irreps φ, ← hclass_Q]
  have hle : Nat.card (Fin (classNum Q)) ≤
      Nat.card { j : Fin (classNum A) // ∀ a : A, irrepChar A j (φ a) = irrepChar A j a } :=
    Nat.card_le_card_of_injective infl hinfl_inj
  simpa using hle

/-- Conjugation by `h : H` as an automorphism of a normal subgroup `A ◁ H`. -/
def conjAutNormal {H : Type*} [Group H] (A : Subgroup H) [A.Normal] (h : H) : A ≃* A where
  toFun a := ⟨h * a.1 * h⁻¹, ‹A.Normal›.conj_mem a.1 a.2 h⟩
  invFun a := ⟨h⁻¹ * a.1 * h, by simpa [inv_inv] using ‹A.Normal›.conj_mem a.1 a.2 h⁻¹⟩
  left_inv a := by ext; group
  right_inv a := by ext; group
  map_mul' a b := by ext; simp only [Subgroup.coe_mul]; group

/-- Subgroup conjugation form of `card_quotient_le_card_fixed_conjClasses` (for `PROOF.md` §5.1):
if `A ◁ H`, `C ≤ A`, `C ◁ H`, `A ⧸ C` is abelian and central in `H ⧸ C`, then conjugation by any
`h : H` on `A` fixes at least `Nat.card (A ⧸ C.subgroupOf A)` conjugacy classes of `A`. -/
theorem card_quotient_le_card_fixed_conjClasses_conj {H : Type*} [Group H] [Finite H]
    (A C : Subgroup H) [A.Normal] [C.Normal]
    (hcomm : ∀ x y : A ⧸ C.subgroupOf A, x * y = y * x)
    (hcent : ∀ (h : H) (a : A), h * a.1 * h⁻¹ * a.1⁻¹ ∈ C)
    (h : H) :
    Nat.card (A ⧸ C.subgroupOf A) ≤
      Nat.card { c : ConjClasses A // c.map (conjAutNormal A h).toMonoidHom = c } := by
  refine card_quotient_le_card_fixed_conjClasses (C.subgroupOf A) hcomm (conjAutNormal A h) fun a => ?_
  rw [QuotientGroup.eq]
  change (conjAutNormal A h a)⁻¹ * a ∈ C.subgroupOf A
  have hmem : h * a.1 * h⁻¹ * a.1⁻¹ ∈ C := hcent h a
  have hinv : (h * a.1 * h⁻¹ * a.1⁻¹)⁻¹ ∈ C := C.inv_mem hmem
  have hconj := ‹C.Normal›.conj_mem _ hinv a.1⁻¹
  have heq2 : a.1⁻¹ * (h * a.1 * h⁻¹ * a.1⁻¹)⁻¹ * a.1⁻¹⁻¹ = (h * a.1 * h⁻¹)⁻¹ * a.1 := by group
  rw [heq2] at hconj
  exact hconj

end BrauerPermutation

end Kourovka2052
