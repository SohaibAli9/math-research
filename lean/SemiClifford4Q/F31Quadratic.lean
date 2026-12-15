module

public import SemiClifford4Q.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Step Q: every permutation of `F_2^3` is quadratic

For `f : F_2^3 → F_2` the algebraic normal form is
`f(x) = c_∅ + Σ c_i x_i + Σ c_{ij} x_i x_j + c_{012} x_0 x_1 x_2`, and the top coefficient
`c_{012}` is `Σ_v f(v)`, the parity of the weight of `f`. Every coordinate of a permutation `π` of
`F_2^3` is balanced, so `c_{012} = 0`, and the second derivative
`B_π(u, x) = π(u + x) + π(u) + π(x) + π(0)` is biadditive and alternating. Over `F_2^3` such a map
factors through the cross product: `B_π(u, x) = Φ_π(u ⨯₃ x)` for the linear map `Φ_π` with
`Φ_π(e_0) = B_π(e_1, e_2)`, `Φ_π(e_1) = B_π(e_0, e_2)`, `Φ_π(e_2) = B_π(e_0, e_1)`
(`bilin_eq_phi`). Consequently the derivative `D_a π(x) = π(x + a) - π(x)` is affine in `x`, with
linear part `x ↦ Φ_π(a ⨯₃ x)` (`deriv_eq`).
-/

namespace SemiClifford4Q

open Matrix

namespace F23

lemma eta (x : F23) : x = ![x 0, x 1, x 2] := by
  ext i; fin_cases i <;> rfl

lemma zmod2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by
  decide

instance : CharP F23 2 where
  cast_eq_zero_iff n := by
    rw [← CharP.cast_eq_zero_iff (ZMod 2) 2 n]
    constructor
    · intro h; simpa using congrFun h 0
    · intro h; ext i; simp [h]

lemma add_self (v : F23) : v + v = 0 := CharTwo.add_self_eq_zero v

lemma card : Fintype.card F23 = 8 := by
  simp [ZMod.card]

/-- A sum over `F_2^3`, written out. -/
lemma sum_eq {M : Type*} [AddCommMonoid M] (g : F23 → M) :
    ∑ v, g v = g ![0, 0, 0] + g ![1, 0, 0] + g ![0, 1, 0] + g ![1, 1, 0] + g ![0, 0, 1] +
      g ![1, 0, 1] + g ![0, 1, 1] + g ![1, 1, 1] := by
  let e : ZMod 2 × ZMod 2 × ZMod 2 ≃ F23 :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun v => (v 0, v 1, v 2)
      left_inv := fun _ => rfl
      right_inv := fun v => (eta v).symm }
  have h2 : ∀ h : ZMod 2 → M, ∑ z, h z = h 0 + h 1 := fun h => Fin.sum_univ_two h
  have he : ∀ p, e p = ![p.1, p.2.1, p.2.2] := fun _ => rfl
  rw [← e.sum_comp]
  simp only [Fintype.sum_prod_type, h2, he]
  abel

end F23

/-- The cubic coefficient of the algebraic normal form of `f : F_2^3 → F_2`. -/
def cubic (f : F23 → ZMod 2) : ZMod 2 :=
  f ![1, 1, 1] - f ![1, 1, 0] - f ![1, 0, 1] - f ![0, 1, 1] + f ![1, 0, 0] + f ![0, 1, 0] +
    f ![0, 0, 1] - f ![0, 0, 0]

/-- The algebraic normal form of a function `F_2^3 → F_2`. -/
lemma anf (f : F23 → ZMod 2) (x : F23) :
    f x = f ![0, 0, 0] + x 0 * (f ![1, 0, 0] - f ![0, 0, 0]) + x 1 * (f ![0, 1, 0] - f ![0, 0, 0]) +
      x 2 * (f ![0, 0, 1] - f ![0, 0, 0]) +
      x 0 * x 1 * (f ![1, 1, 0] - f ![1, 0, 0] - f ![0, 1, 0] + f ![0, 0, 0]) +
      x 0 * x 2 * (f ![1, 0, 1] - f ![1, 0, 0] - f ![0, 0, 1] + f ![0, 0, 0]) +
      x 1 * x 2 * (f ![0, 1, 1] - f ![0, 1, 0] - f ![0, 0, 1] + f ![0, 0, 0]) +
      x 0 * x 1 * x 2 * cubic f := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ZMod 2, x = ![a, b, c] := ⟨_, _, _, F23.eta x⟩
  unfold cubic
  rcases F23.zmod2_cases a with rfl | rfl <;> rcases F23.zmod2_cases b with rfl | rfl <;>
    rcases F23.zmod2_cases c with rfl | rfl <;>
    simp only [cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
      head_cons, tail_cons] <;>
    ring

/-- The top coefficient is the weight parity `Σ_v f(v)`. -/
lemma cubic_eq_sum (f : F23 → ZMod 2) : cubic f = ∑ v, f v := by
  rw [F23.sum_eq]
  unfold cubic
  simp only [CharTwo.sub_eq_add]
  ring

/-- The second derivative `B_π(u, x) = π(u + x) + π(u) + π(x) + π(0)`. -/
def bilin (π : F23 → F23) (u x : F23) : F23 :=
  π (u + x) + π u + π x + π 0

/-- The linear map `Φ_π` with `B_π(u, x) = Φ_π(u ⨯₃ x)` for every permutation `π`. -/
def phi (π : F23 → F23) : F23 →ₗ[ZMod 2] F23 where
  toFun w := w 0 • bilin π ![0, 1, 0] ![0, 0, 1] + w 1 • bilin π ![1, 0, 0] ![0, 0, 1] +
    w 2 • bilin π ![1, 0, 0] ![0, 1, 0]
  map_add' u v := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

/-- The sum of all vectors of `F_2^3` is `0`. -/
lemma sum_univ_F23 : ∑ v : F23, v = 0 := by
  rw [F23.sum_eq]
  ext i
  fin_cases i <;> decide

/-- **Step Q.** For a permutation `π` of `F_2^3`, `B_π(u, x) = Φ_π(u ⨯₃ x)`. -/
theorem bilin_eq_phi (π : Equiv.Perm F23) (u x : F23) : bilin π u x = phi π (u ⨯₃ x) := by
  have hsum : ∑ v, π v = 0 := by
    rw [Equiv.sum_comp π (fun v => v), sum_univ_F23]
  ext i
  have hc : cubic (fun v => π v i) = 0 := by
    rw [cubic_eq_sum]
    simpa [Finset.sum_apply] using congrFun hsum i
  have h1 := anf (fun v => π v i) (u + x)
  have h2 := anf (fun v => π v i) u
  have h3 := anf (fun v => π v i) x
  have h4 := anf (fun v => π v i) 0
  rw [hc] at h1 h2 h3 h4
  simp only [bilin, phi, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, cross_apply, Pi.zero_apply, cons_add_cons, empty_add_empty, add_zero, zero_add,
    cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd, head_cons,
    tail_cons] at h1 h2 h3 h4 ⊢
  grind

/-- **Step Q, derivative form.** `D_a π(x) = π(x + a) - π(x)` is affine in `x`:
`π(x + a) = π(x) + (π(a) + π(0)) + Φ_π(a ⨯₃ x)`. -/
theorem deriv_eq (π : Equiv.Perm F23) (a x : F23) :
    π (x + a) = π x + (π a + π 0) + phi π (a ⨯₃ x) := by
  have h := bilin_eq_phi π a x
  unfold bilin at h
  rw [add_comm x a]
  grind

end SemiClifford4Q
