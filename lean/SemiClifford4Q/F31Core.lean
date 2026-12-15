module

public import SemiClifford4Q.F31Quadratic
public import SemiClifford4Q.F31Dihedral
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-!
# Lemma F, part 1: Steps K and W, frames, and the four-point fact

For a permutation `π` of `F_2^3`, write `D_a π(x) = π(x + a) - π(x)`, `t_b` for the translations
and `τ_a = π t_a π⁻¹` for the shadows. The hand proof of the sprint report, step by step:

* **Step Q** (`F31Quadratic`): `D_a π(x) = Φ_π(a ⨯₃ x) + D_a π(0)` with `Φ_π` linear.
* **Step K** (`stepK`): if no `D_a π` (`a ≠ 0`) is constant, some `a ≠ 0` has
  `ker (x ↦ Φ_π(a ⨯₃ x)) = {0, a}`.
* **Step W** (`order_three_of_not_const`): for that `a` and `b = π(a) + π(0)`, the product
  `τ_a t_b` is a product of two fixed-point-free involutions with exactly the two fixed points
  `π(0), π(a)`, so it has order 3 by **Step D** (`F31Dihedral`).
* **Step R** (`isFlagType_iff_const`): `π` is of flag type iff some `D_a π` (`a ≠ 0`) is constant.
  The hard direction uses the four-point fact (`bilin_mem_of_const`): if `D_a π ≡ c`, then every
  second derivative `B_π(u, x)` lies in `{0, c}`; that is, the induced bijection
  `F_2^3/⟨a⟩ → F_2^3/⟨c⟩` of affine planes is affine.
* **Converse** (`isPGroup_of_const`): if `D_a π ≡ c`, every element `g` of
  `⟨t_b, τ_u : b, u ∈ F_2^3⟩` acts on `F_2^3/⟨c⟩` by a translation, and `g^4 = 1`.
-/

namespace SemiClifford4Q

open Matrix Equiv

/-! ### Step K -/

lemma cross_eq_zero {a x : F23} (ha : a ≠ 0) (h : a ⨯₃ x = 0) : x = 0 ∨ x = a := by
  have hli : ¬ LinearIndependent (ZMod 2) ![a, x] := fun hli =>
    (crossProduct_ne_zero_iff_linearIndependent.2 hli) h
  rw [LinearIndependent.pair_iff' ha] at hli
  push Not at hli
  obtain ⟨r, hr⟩ := hli
  rcases F23.zmod2_cases r with rfl | rfl
  · left; rw [← hr, zero_smul]
  · right; rw [← hr, one_smul]

lemma exists_dot_eq_one {κ : F23} (h : κ ≠ 0) : ∃ a : F23, a ⬝ᵥ κ = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine ⟨Pi.single i 1, ?_⟩
  rw [single_dotProduct, one_mul]
  rcases F23.zmod2_cases (κ i) with h' | h'
  · exact absurd h' hi
  · exact h'

lemma e0_ne_zero : (![1, 0, 0] : F23) ≠ 0 := fun h => by
  simpa using congrFun h 0

/-- **Step K.** If `x ↦ Φ(a ⨯₃ x)` vanishes for no `a ≠ 0`, then for some `a ≠ 0` its kernel is
exactly `{0, a}` (rank 2). -/
theorem stepK (Φ : F23 →ₗ[ZMod 2] F23) (h : ∀ a, a ≠ 0 → ∃ x, Φ (a ⨯₃ x) ≠ 0) :
    ∃ a, a ≠ 0 ∧ ∀ x, Φ (a ⨯₃ x) = 0 → x = 0 ∨ x = a := by
  by_cases hA : ∃ u v, Φ u = 0 ∧ Φ v = 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v
  · -- `ker Φ` contains a plane `span(u, v)`, which is `(u ⨯₃ v)^⊥`
    exfalso
    obtain ⟨u, v, hu, hv, hu0, hv0, huv⟩ := hA
    have hw : u ⨯₃ v ≠ 0 := fun h0 => by
      rcases cross_eq_zero hu0 h0 with h1 | h1
      · exact hv0 h1
      · exact huv h1.symm
    obtain ⟨x, hx⟩ := h _ hw
    apply hx
    rw [cross_cross_eq_smul_sub_smul, map_sub, map_smul, map_smul, hu, hv, smul_zero, smul_zero,
      sub_zero]
  · push Not at hA
    by_cases hB : ∃ κ, κ ≠ 0 ∧ Φ κ = 0
    · -- `ker Φ = {0, κ}`: take `a` with `a ⬝ κ = 1`
      obtain ⟨κ, hκ0, hκ⟩ := hB
      obtain ⟨a, ha⟩ := exists_dot_eq_one hκ0
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at ha
      refine ⟨a, ha0, fun x hx => cross_eq_zero ha0 ?_⟩
      by_contra hne
      have hax := hA _ _ hx hκ hne hκ0
      have h0 := dot_self_cross a x
      rw [hax, ha] at h0
      exact one_ne_zero h0
    · -- `ker Φ = 0`
      push Not at hB
      refine ⟨![1, 0, 0], e0_ne_zero, fun x hx => cross_eq_zero e0_ne_zero ?_⟩
      by_contra hne
      exact hB _ hne hx

/-! ### Translations and shadows -/

lemma perm_apply_inv (π : Perm F23) (y : F23) : π (π⁻¹ y) = y := by
  rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

lemma transl_apply (b y : F23) : transl b y = y + b := rfl

lemma shadow_apply (π : Perm F23) (a y : F23) : shadow π a y = π (π⁻¹ y + a) := rfl

lemma transl_mul_self (b : F23) : transl b * transl b = 1 := by
  ext x : 1
  rw [Perm.mul_apply, transl_apply, transl_apply, add_assoc, F23.add_self, add_zero,
    Perm.one_apply]

lemma shadow_mul_self (π : Perm F23) (a : F23) : shadow π a * shadow π a = 1 := by
  have h := transl_mul_self a
  calc shadow π a * shadow π a = π * (transl a * transl a) * π⁻¹ := by
        simp only [shadow]; group
    _ = 1 := by rw [h, mul_one, mul_inv_cancel]

/-! ### Step W: the order-three witness -/

/-- **Step W.** If no derivative `D_a π` (`a ≠ 0`) is constant, then some `τ_a t_b` has order
exactly 3. -/
theorem order_three_of_not_const (π : Perm F23)
    (h : ¬ ∃ a, a ≠ 0 ∧ ∃ c, ∀ x, π (x + a) = π x + c) :
    ∃ a b, orderOf (shadow π a * transl b) = 3 := by
  have hnon : ∀ a, a ≠ 0 → ∃ x, phi π (a ⨯₃ x) ≠ 0 := by
    intro a ha
    by_contra hc
    push Not at hc
    exact h ⟨a, ha, π a + π 0, fun x => by rw [deriv_eq, hc x, add_zero]⟩
  obtain ⟨a, ha0, hker⟩ := stepK (phi π) hnon
  have hπa : π a ≠ π 0 := fun h' => ha0 (π.injective h')
  refine ⟨a, π a + π 0, ?_⟩
  refine Dihedral.orderOf_eq_three F23.card (shadow_mul_self π a) (transl_mul_self _) ?_ ?_
    (p := π 0) (q := π a) hπa.symm ?_
  · intro y hy
    rw [shadow_apply] at hy
    have h1 : π (π⁻¹ y + a) = π (π⁻¹ y) := by rw [perm_apply_inv]; exact hy
    exact ha0 (by simpa using π.injective h1)
  · intro y hy
    rw [transl_apply] at hy
    apply hπa
    grind
  · intro y
    obtain ⟨x, hx⟩ : ∃ x, x = π⁻¹ (y + (π a + π 0)) := ⟨_, rfl⟩
    have hy : y = π x + (π a + π 0) := by
      rw [hx, perm_apply_inv]
      grind
    have hval : (shadow π a * transl (π a + π 0)) y = π (x + a) := by
      rw [Perm.mul_apply, transl_apply, shadow_apply, ← hx]
    rw [hval, deriv_eq, hy]
    constructor
    · intro h1
      have hz : phi π (a ⨯₃ x) = 0 := by grind
      rcases hker x hz with rfl | rfl
      · right; grind
      · left; grind
    · rintro (h1 | h1)
      · have : x = a := π.injective (by grind)
        subst this
        rw [cross_self, (phi π).map_zero, add_zero]
      · have : x = 0 := π.injective (by grind)
        subst this
        rw [(crossProduct a).map_zero, (phi π).map_zero, add_zero]

/-! ### Frames: three independent vectors give a linear bijection of `F_2^3` -/

/-- `x ↦ x₀ v₀ + x₁ v₁ + x₂ v₂`. -/
def frameMap (v₀ v₁ v₂ : F23) : F23 →ₗ[ZMod 2] F23 where
  toFun x := x 0 • v₀ + x 1 • v₁ + x 2 • v₂
  map_add' x y := by
    simp only [Pi.add_apply, add_smul]
    abel
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]

lemma frameMap_apply (v₀ v₁ v₂ x : F23) :
    frameMap v₀ v₁ v₂ x = x 0 • v₀ + x 1 • v₁ + x 2 • v₂ := rfl

/-- Frames: `v₀ ≠ 0`, `v₁ ∉ {0, v₀}`, `v₂ ∉ {0, v₀, v₁, v₀ + v₁}`. -/
structure IsFrame (v₀ v₁ v₂ : F23) : Prop where
  h0 : v₀ ≠ 0
  h1 : v₁ ≠ 0
  h10 : v₁ ≠ v₀
  h2 : v₂ ≠ 0
  h20 : v₂ ≠ v₀
  h21 : v₂ ≠ v₁
  h210 : v₂ ≠ v₀ + v₁

lemma frameMap_injective {v₀ v₁ v₂ : F23} (hv : IsFrame v₀ v₁ v₂) :
    Function.Injective (frameMap v₀ v₁ v₂) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ZMod 2, x = ![a, b, c] := ⟨_, _, _, F23.eta x⟩
  rw [frameMap_apply] at hx
  have := hv.h0; have := hv.h1; have := hv.h10; have := hv.h2; have := hv.h20; have := hv.h21
  have := hv.h210
  rcases F23.zmod2_cases a with rfl | rfl <;> rcases F23.zmod2_cases b with rfl | rfl <;>
    rcases F23.zmod2_cases c with rfl | rfl <;>
    simp only [cons_val_zero, cons_val_one, cons_val_two, Nat.succ_eq_add_one, Nat.reduceAdd,
      head_cons, tail_cons, zero_smul, one_smul, add_zero, zero_add] at hx ⊢ <;>
    first | (ext i; fin_cases i <;> rfl) | (exfalso; grind)

/-- The linear bijection of a frame. -/
noncomputable def frameEquiv {v₀ v₁ v₂ : F23} (hv : IsFrame v₀ v₁ v₂) : F23 ≃ₗ[ZMod 2] F23 :=
  LinearEquiv.ofBijective (frameMap v₀ v₁ v₂)
    ⟨frameMap_injective hv, Finite.surjective_of_injective (frameMap_injective hv)⟩

lemma frameEquiv_apply {v₀ v₁ v₂ : F23} (hv : IsFrame v₀ v₁ v₂) (x : F23) :
    frameEquiv hv x = x 0 • v₀ + x 1 • v₁ + x 2 • v₂ := rfl

lemma frameEquiv_e0 {v₀ v₁ v₂ : F23} (hv : IsFrame v₀ v₁ v₂) : frameEquiv hv ![1, 0, 0] = v₀ := by
  simp [frameEquiv_apply]

lemma frameEquiv_e1 {v₀ v₁ v₂ : F23} (hv : IsFrame v₀ v₁ v₂) : frameEquiv hv ![0, 1, 0] = v₁ := by
  simp [frameEquiv_apply]

/-- Every vector is a combination of a frame. -/
lemma frame_spans {v₀ v₁ v₂ : F23} (hv : IsFrame v₀ v₁ v₂) (w : F23) :
    ∃ r s t : ZMod 2, w = r • v₀ + s • v₁ + t • v₂ := by
  obtain ⟨x, hx⟩ := (frameEquiv hv).surjective w
  exact ⟨x 0, x 1, x 2, by rw [← hx, frameEquiv_apply]⟩

/-! ### Step R: the four-point fact -/

/-- **Four points.** Let `c ≠ 0` and let `q₁, q₂, q₃` be such that `0, q₁, q₂, q₃` are pairwise
distinct modulo `c`. Then `q₁ + q₂ + q₃ ∈ {0, c}`: the four classes are all of `F_2^3/⟨c⟩ ≅ F_2^2`,
whose elements sum to `0`. -/
lemma four_points {c q₁ q₂ q₃ : F23} (hc : c ≠ 0) (h1 : q₁ ≠ 0) (h1c : q₁ ≠ c) (h2 : q₂ ≠ 0)
    (h2c : q₂ ≠ c) (h3 : q₃ ≠ 0) (h3c : q₃ ≠ c) (h12 : q₁ + q₂ ≠ 0) (h12c : q₁ + q₂ ≠ c)
    (h13 : q₁ + q₃ ≠ 0) (h13c : q₁ + q₃ ≠ c) (h23 : q₂ + q₃ ≠ 0) (h23c : q₂ + q₃ ≠ c) :
    q₁ + q₂ + q₃ = 0 ∨ q₁ + q₂ + q₃ = c := by
  have hv : IsFrame c q₁ q₂ :=
    ⟨hc, h1, h1c, h2, h2c, fun h => h12 (by grind), fun h => h12c (by grind)⟩
  obtain ⟨r, s, t, hq⟩ := frame_spans hv q₃
  rcases F23.zmod2_cases r with rfl | rfl <;> rcases F23.zmod2_cases s with rfl | rfl <;>
    rcases F23.zmod2_cases t with rfl | rfl <;>
    simp only [zero_smul, one_smul, add_zero, zero_add] at hq <;> subst hq <;>
    first | (left; grind) | (right; grind)

/-- **Step R, four-point fact.** If `D_a π ≡ c` with `a ≠ 0`, every second derivative
`B_π(u, x)` lies in `{0, c}`. -/
theorem bilin_mem_of_const {π : Perm F23} {a c : F23} (ha : a ≠ 0)
    (hc : ∀ x, π (x + a) = π x + c) (u x : F23) : bilin π u x = 0 ∨ bilin π u x = c := by
  have hc0 : c ≠ 0 := by
    intro h
    have := hc 0
    rw [h, add_zero, zero_add] at this
    exact ha (π.injective this)
  have hπa : π a = π 0 + c := by simpa using hc 0
  have inj : ∀ v w, π v = π w → v = w := fun v w h => π.injective h
  have hshift : ∀ v w, π v = π w + c → v = w + a := fun v w h => inj _ _ (by rw [hc]; exact h)
  unfold bilin
  by_cases hu0 : u = 0
  · left; rw [hu0, zero_add]; grind
  by_cases hua : u = a
  · left; rw [hua]; have := hc x; rw [add_comm x a] at this; grind
  by_cases hx0 : x = 0
  · left; rw [hx0, add_zero]; grind
  by_cases hxa : x = a
  · left; rw [hxa]; have := hc u; grind
  by_cases hxu : x = u
  · left; rw [hxu, F23.add_self]; grind
  by_cases hxua : x = u + a
  · left
    rw [hxua, show u + (u + a) = a by grind]
    have := hc u
    grind
  have h1 : π u + π 0 ≠ 0 := fun h => hu0 (inj _ _ (by grind))
  have h1c : π u + π 0 ≠ c := fun h => hua (inj _ _ (by grind))
  have h2 : π x + π 0 ≠ 0 := fun h => hx0 (inj _ _ (by grind))
  have h2c : π x + π 0 ≠ c := fun h => hxa (inj _ _ (by grind))
  have h3 : π (u + x) + π 0 ≠ 0 := fun h => by
    have := inj (u + x) 0 (by grind)
    exact hxu (by grind)
  have h3c : π (u + x) + π 0 ≠ c := fun h => by
    have := inj (u + x) a (by grind)
    exact hxua (by grind)
  have h12 : (π u + π 0) + (π x + π 0) ≠ 0 := fun h => hxu (inj _ _ (by grind)).symm
  have h12c : (π u + π 0) + (π x + π 0) ≠ c := fun h => by
    have := hshift u x (by grind)
    exact hxua (by grind)
  have h13 : (π u + π 0) + (π (u + x) + π 0) ≠ 0 := fun h => by
    have := inj u (u + x) (by grind)
    exact hx0 (by grind)
  have h13c : (π u + π 0) + (π (u + x) + π 0) ≠ c := fun h => by
    have := hshift (u + x) u (by grind)
    exact hxa (by grind)
  have h23 : (π x + π 0) + (π (u + x) + π 0) ≠ 0 := fun h => by
    have := inj x (u + x) (by grind)
    exact hu0 (by grind)
  have h23c : (π x + π 0) + (π (u + x) + π 0) ≠ c := fun h => by
    have := hshift (u + x) x (by grind)
    exact hua (by grind)
  rcases four_points hc0 h1 h1c h2 h2c h3 h3c h12 h12c h13 h13c h23 h23c with h | h
  · left; grind
  · right; grind

end SemiClifford4Q
