module

public import Kourovka2051.Basic

@[expose] public section

/-!
# Class-two groups from pencils of matrices over `ZMod 3`

A pencil `E : ι → κ → Γ → ZMod 3` assigns to each matrix position a linear form on
`Γ → ZMod 3` (given by its coefficient vector). It defines a bilinear map
`E.bil : (ι → ZMod 3) → (κ → ZMod 3) → (Γ → ZMod 3)` and a group `PG E` on triples
`(a, b, c)` with `(a, b, c) (a', b', c') = (a + a', b + b', c + c' + E.bil a b')`.

The main result is the commuting-pair count `pencil_count`: up to normalisation, the number of
commuting pairs is `∑ ξ, |left kernel of E(ξ)| * |right kernel of E(ξ)|`.
-/

set_option linter.unusedSectionVars false

namespace Kourovka2051

open Matrix Finset

/-- A pencil of `ι × κ` matrices of linear forms on `Γ → ZMod 3`. -/
abbrev Pencil (ι κ : Type) (Γ : Type) := ι → κ → Γ → ZMod 3

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {Γ : Type} [Fintype Γ] [DecidableEq Γ]

namespace Pencil

/-- Evaluation of a pencil at `ξ`. -/
def eval (E : Pencil ι κ Γ) (ξ : Γ → ZMod 3) : Matrix ι κ (ZMod 3) :=
  fun i j => E i j ⬝ᵥ ξ

/-- The bilinear map of a pencil. -/
def bil (E : Pencil ι κ Γ) (a : ι → ZMod 3) (b : κ → ZMod 3) : Γ → ZMod 3 :=
  fun k => ∑ i, ∑ j, a i * b j * E i j k

variable (E : Pencil ι κ Γ)

lemma bil_add_left (a a' : ι → ZMod 3) (b : κ → ZMod 3) :
    E.bil (a + a') b = E.bil a b + E.bil a' b := by
  funext k; simp [bil, add_mul, Finset.sum_add_distrib]

lemma bil_add_right (a : ι → ZMod 3) (b b' : κ → ZMod 3) :
    E.bil a (b + b') = E.bil a b + E.bil a b' := by
  funext k; simp [bil, mul_add, add_mul, Finset.sum_add_distrib]

lemma bil_smul_left (c : ZMod 3) (a : ι → ZMod 3) (b : κ → ZMod 3) :
    E.bil (c • a) b = c • E.bil a b := by
  funext k; simp [bil, Finset.mul_sum, mul_assoc]

lemma bil_smul_right (c : ZMod 3) (a : ι → ZMod 3) (b : κ → ZMod 3) :
    E.bil a (c • b) = c • E.bil a b := by
  funext k; simp only [bil, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

lemma bil_zero_left (b : κ → ZMod 3) : E.bil 0 b = 0 := by
  funext k; simp [bil]

lemma bil_neg_left (a : ι → ZMod 3) (b : κ → ZMod 3) : E.bil (-a) b = -E.bil a b := by
  funext k; simp [bil]

/-- Pairing the bilinear map with `ξ` gives the evaluated matrix. -/
lemma dot_bil (ξ : Γ → ZMod 3) (a : ι → ZMod 3) (b : κ → ZMod 3) :
    ξ ⬝ᵥ E.bil a b = a ⬝ᵥ (E.eval ξ *ᵥ b) := by
  simp only [dotProduct, bil, eval, mulVec, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

lemma dot_bil' (ξ : Γ → ZMod 3) (a : ι → ZMod 3) (b : κ → ZMod 3) :
    ξ ⬝ᵥ E.bil a b = (a ᵥ* E.eval ξ) ⬝ᵥ b := by
  rw [dot_bil, dotProduct_mulVec]

/-- Size of the left kernel times size of the right kernel of `E(ξ)`. -/
noncomputable def W (ξ : Γ → ZMod 3) : ℕ :=
  Nat.card {a : ι → ZMod 3 // a ᵥ* E.eval ξ = 0} * Nat.card {b : κ → ZMod 3 // E.eval ξ *ᵥ b = 0}

end Pencil

/-! ### Duality -/

/-- `|ker φ| * 3^|Γ| = |U| * |annihilator of range φ|` for a linear map into `Γ → ZMod 3`. -/
lemma card_ker_mul_pow {U : Type} [AddCommGroup U] [Module (ZMod 3) U] [Finite U]
    (φ : U →ₗ[ZMod 3] (Γ → ZMod 3)) :
    Nat.card (LinearMap.ker φ) * 3 ^ Fintype.card Γ =
      Nat.card U * Nat.card {ξ : Γ → ZMod 3 // ∀ x, ξ ⬝ᵥ φ x = 0} := by
  have : Module.Finite (ZMod 3) U := Module.Finite.of_finite
  have e : {ξ : Γ → ZMod 3 // ∀ x, ξ ⬝ᵥ φ x = 0} ≃ (LinearMap.range φ).dualAnnihilator :=
    { toFun := fun ξ => ⟨dotProductEquiv (ZMod 3) Γ ξ.1, by
        rw [Submodule.mem_dualAnnihilator]
        rintro _ ⟨x, rfl⟩
        simpa using ξ.2 x⟩
      invFun := fun f => ⟨(dotProductEquiv (ZMod 3) Γ).symm f.1, by
        intro x
        have h := (Submodule.mem_dualAnnihilator _).1 f.2 (φ x) ⟨x, rfl⟩
        have h3 : ((dotProductEquiv (ZMod 3) Γ).symm f.1) ⬝ᵥ φ x =
            (dotProductEquiv (ZMod 3) Γ ((dotProductEquiv (ZMod 3) Γ).symm f.1))
              (φ x) := rfl
        rw [h3, LinearEquiv.apply_symm_apply]
        exact h⟩
      left_inv := fun ξ => by simp
      right_inv := fun f => by simp }
  rw [Nat.card_congr e]
  rw [Module.natCard_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker φ),
    Module.natCard_eq_pow_finrank (K := ZMod 3) (V := U),
    Module.natCard_eq_pow_finrank (K := ZMod 3) (V := (LinearMap.range φ).dualAnnihilator)]
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range φ)
  simp only [Module.finrank_fintype_fun_eq_card] at h2
  rw [Nat.card_zmod, ← pow_add, ← pow_add]
  congr 1
  omega

/-! ### The count of solutions of `bil a b' = bil a' b` -/

namespace Pencil

variable (E : Pencil ι κ Γ)

/-- For fixed `(a, b)`, the linear map `(a', b') ↦ bil a b' - bil a' b`. -/
def comm (a : ι → ZMod 3) (b : κ → ZMod 3) :
    (ι → ZMod 3) × (κ → ZMod 3) →ₗ[ZMod 3] (Γ → ZMod 3) where
  toFun x := E.bil a x.2 - E.bil x.1 b
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, bil_add_right, bil_add_left]; abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, bil_smul_right, bil_smul_left, RingHom.id_apply,
      smul_sub]

lemma comm_ann_iff (a : ι → ZMod 3) (b : κ → ZMod 3) (ξ : Γ → ZMod 3) :
    (∀ x, ξ ⬝ᵥ E.comm a b x = 0) ↔ a ᵥ* E.eval ξ = 0 ∧ E.eval ξ *ᵥ b = 0 := by
  simp only [comm, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_sub]
  constructor
  · intro h
    constructor
    · funext j
      have := h (0, Pi.single j 1)
      simpa [dot_bil', bil_zero_left, dotProduct_single] using this
    · funext i
      have := h (Pi.single i 1, 0)
      have h0 : E.bil a 0 = 0 := by
        have := bil_smul_right E 0 a 0; simpa using this
      simpa [dot_bil, h0, single_dotProduct] using this
  · rintro ⟨h1, h2⟩ x
    rw [dot_bil', dot_bil, h1, h2]; simp

/-- **Pencil count.** -/
theorem pencil_count :
    Nat.card {q : (ι → ZMod 3) × (κ → ZMod 3) × (ι → ZMod 3) × (κ → ZMod 3) //
        E.bil q.1 q.2.2.2 = E.bil q.2.2.1 q.2.1} * 3 ^ Fintype.card Γ =
      3 ^ Fintype.card ι * 3 ^ Fintype.card κ * ∑ ξ : Γ → ZMod 3, E.W ξ := by
  classical
  -- decompose over `(a, b)`
  have e : {q : (ι → ZMod 3) × (κ → ZMod 3) × (ι → ZMod 3) × (κ → ZMod 3) //
        E.bil q.1 q.2.2.2 = E.bil q.2.2.1 q.2.1} ≃
      Σ x : (ι → ZMod 3) × (κ → ZMod 3), LinearMap.ker (E.comm x.1 x.2) :=
    { toFun := fun q => ⟨(q.1.1, q.1.2.1), ⟨(q.1.2.2.1, q.1.2.2.2), by
        rw [LinearMap.mem_ker]
        simp only [comm, LinearMap.coe_mk, AddHom.coe_mk]
        exact sub_eq_zero.mpr q.2⟩⟩
      invFun := fun p => ⟨(p.1.1, p.1.2, p.2.1.1, p.2.1.2), by
        have := p.2.2
        rw [LinearMap.mem_ker] at this
        simp only [comm, LinearMap.coe_mk, AddHom.coe_mk] at this
        exact sub_eq_zero.mp this⟩
      left_inv := fun q => rfl
      right_inv := fun p => rfl }
  rw [Nat.card_congr e, Nat.card_sigma, Finset.sum_mul]
  have hx : ∀ x : (ι → ZMod 3) × (κ → ZMod 3),
      Nat.card (LinearMap.ker (E.comm x.1 x.2)) * 3 ^ Fintype.card Γ =
        3 ^ Fintype.card ι * 3 ^ Fintype.card κ *
          ∑ ξ : Γ → ZMod 3, (if x.1 ᵥ* E.eval ξ = 0 then 1 else 0) *
            (if E.eval ξ *ᵥ x.2 = 0 then 1 else 0) := by
    intro x
    rw [card_ker_mul_pow]
    congr 1
    · rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card]
    · rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_eq_sum_ones,
        Finset.sum_filter]
      refine Finset.sum_congr rfl (fun ξ _ => ?_)
      simp only [comm_ann_iff]
      split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun x _ => hx x), ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ξ _ => ?_)
  rw [Fintype.sum_prod_type, W, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones,
    Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]

end Pencil

/-! ### The pencil group -/

/-- The class-two group of a pencil. -/
@[ext]
structure PG (E : Pencil ι κ Γ) where
  /-- left coordinate -/
  a : ι → ZMod 3
  /-- right coordinate -/
  b : κ → ZMod 3
  /-- central coordinate -/
  c : Γ → ZMod 3

namespace PG

variable {E : Pencil ι κ Γ}

instance : Mul (PG E) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + E.bil x.a y.b⟩⟩
instance : One (PG E) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (PG E) := ⟨fun x => ⟨-x.a, -x.b, -x.c + E.bil x.a x.b⟩⟩

@[simp] lemma mul_a (x y : PG E) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : PG E) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_c (x y : PG E) : (x * y).c = x.c + y.c + E.bil x.a y.b := rfl
@[simp] lemma one_a : (1 : PG E).a = 0 := rfl
@[simp] lemma one_b : (1 : PG E).b = 0 := rfl
@[simp] lemma one_c : (1 : PG E).c = 0 := rfl
@[simp] lemma inv_a (x : PG E) : x⁻¹.a = -x.a := rfl
@[simp] lemma inv_b (x : PG E) : x⁻¹.b = -x.b := rfl
@[simp] lemma inv_c (x : PG E) : x⁻¹.c = -x.c + E.bil x.a x.b := rfl

instance : Group (PG E) :=
  Group.ofLeftAxioms
    (fun x y z => by
      ext1 <;> simp only [mul_a, mul_b, mul_c, Pencil.bil_add_left, Pencil.bil_add_right] <;> abel)
    (fun x => by ext1 <;> simp [Pencil.bil_zero_left])
    (fun x => by ext1 <;> simp [Pencil.bil_neg_left])

/-- `PG E` as a product. -/
def equivProd : PG E ≃ (ι → ZMod 3) × (κ → ZMod 3) × (Γ → ZMod 3) where
  toFun x := (x.a, x.b, x.c)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Finite (PG E) := Finite.of_equiv _ equivProd.symm

lemma card_eq : Nat.card (PG E) = 3 ^ Fintype.card ι * 3 ^ Fintype.card κ * 3 ^ Fintype.card Γ := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Γ), Nat.card_eq_fintype_card (α := ι),
    Nat.card_eq_fintype_card (α := κ), mul_assoc]

lemma commute_iff (x y : PG E) : Commute x y ↔ E.bil x.a y.b = E.bil y.a x.b := by
  constructor
  · intro h
    have := congrArg PG.c h.eq
    simp only [mul_c] at this
    have h2 : x.c + y.c = y.c + x.c := add_comm _ _
    rw [h2] at this
    exact add_left_cancel this
  · intro h
    show x * y = y * x
    ext1
    · simp [add_comm]
    · simp [add_comm]
    · simp only [mul_c, h]; abel

end PG

end Kourovka2051
