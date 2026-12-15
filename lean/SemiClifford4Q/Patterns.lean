module

public import SemiClifford4Q.Hierarchy
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

/-!
# Pattern realizability

REPORT.md, Section 3.5. For non-Gaussian 2-power roots of unity `λ_1, λ_2, λ_3`, Lemma P sees the
angles only through the *pattern*: for each pair `(i, j)`, which of `λ_i λ̄_j` and `λ_i λ_j` lie in
`μ_2`, and which lie in `μ_4`. Every pattern that occurs at any level already occurs in `μ_32`,
that is, at level 6.

Writing `λ_i^2 = ω^{r_i}` with `ω` a primitive `2h`-th root of unity, the pattern is the set of
divisibilities `2h | r_i ∓ r_j` and `h | r_i ∓ r_j`. The Klein group `{x ↦ ±x, x ↦ ±x + h}` acts on
`ℤ/2h \ {0, h}`; each `x` has a canonical orbit representative `cls h x ∈ (0, h/2)` (or `0` on the
special orbit `{h/2, 3h/2}`) and a position `qt h x` inside its orbit. The pattern is a function of
the positions and of which representatives agree, and three orbits fit into `ℤ/16`, whose canonical
representatives are `1, 2, 3`.
-/

namespace SemiClifford4Q

/-! ### Orbit coordinates on `ℤ/2h \ {0, h}` -/

/-- Position of `x ∈ (0, 2h) \ {h}` in its orbit: quarters `0, 1, 2, 3`, or `4, 5` for the special
points `h/2, 3h/2`. -/
def qt (h x : ℤ) : ℕ :=
  if 2 * x < h then 0 else if 2 * x = h then 4 else if x < h then 1
  else if 2 * x < 3 * h then 2 else if 2 * x = 3 * h then 5 else 3

/-- Canonical orbit representative of `x ∈ (0, 2h) \ {h}`, in `(0, h/2)`; `0` on the special
orbit. -/
def cls (h x : ℤ) : ℤ :=
  if 2 * x < h then x else if 2 * x = h then 0 else if x < h then h - x
  else if 2 * x < 3 * h then x - h else if 2 * x = 3 * h then 0 else 2 * h - x

/-- The point of `ℤ/16` with orbit representative `c ∈ {1, 2, 3}` and position `q`. -/
def tgt (c : ℤ) (q : ℕ) : ℤ :=
  if q = 0 then c else if q = 1 then 8 - c else if q = 2 then 8 + c
  else if q = 3 then 16 - c else if q = 4 then 4 else 12

/-- Injective relabelling of three orbit representatives by `1, 2, 3` (first occurrence). -/
def relabel (c : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  if c i = c 0 then 1 else if c i = c 1 then 2 else 3

lemma dvd_iff_of_bound {d y : ℤ} (hd : 0 < d) (h1 : -4 * d < y) (h2 : y < 4 * d) :
    d ∣ y ↔ y = -3 * d ∨ y = -2 * d ∨ y = -d ∨ y = 0 ∨ y = d ∨ y = 2 * d ∨ y = 3 * d := by
  constructor
  · rintro ⟨c, rfl⟩
    have hc1 : -4 < c := by
      by_contra hc
      push Not at hc
      nlinarith
    have hc2 : c < 4 := by
      by_contra hc
      push Not at hc
      nlinarith
    interval_cases c <;> omega
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [⟨-3, by ring⟩, ⟨-2, by ring⟩, ⟨-1, by ring⟩, ⟨0, by ring⟩, ⟨1, by ring⟩,
      ⟨2, by ring⟩, ⟨3, by ring⟩]

lemma qt_le (h x : ℤ) : qt h x ≤ 5 := by
  unfold qt
  split_ifs <;> omega

lemma cls_spec {h x : ℤ} (hx0 : 0 < x) (hx1 : x < 2 * h) (hxh : x ≠ h) :
    0 ≤ cls h x ∧ (cls h x = 0 ↔ 4 ≤ qt h x) := by
  unfold qt cls
  split_ifs <;> omega

lemma pos_cases {h x : ℤ} (hx0 : 0 < x) (hx1 : x < 2 * h) (hxh : x ≠ h) :
    (2 * x < h ∧ qt h x = 0 ∧ cls h x = x) ∨ (2 * x = h ∧ qt h x = 4 ∧ cls h x = 0) ∨
    (h < 2 * x ∧ x < h ∧ qt h x = 1 ∧ cls h x = h - x) ∨
    (h < x ∧ 2 * x < 3 * h ∧ qt h x = 2 ∧ cls h x = x - h) ∨
    (2 * x = 3 * h ∧ qt h x = 5 ∧ cls h x = 0) ∨
    (3 * h < 2 * x ∧ qt h x = 3 ∧ cls h x = 2 * h - x) := by
  unfold qt cls
  split_ifs <;> omega

section Rel

variable {h x y : ℤ} (hh : 0 < h) (hx0 : 0 < x) (hx1 : x < 2 * h) (hxh : x ≠ h)
  (hy0 : 0 < y) (hy1 : y < 2 * h) (hyh : y ≠ h)
include hh hx0 hx1 hxh hy0 hy1 hyh

lemma rel_sub_two :
    (2 * h ∣ x - y) ↔ cls h x = cls h y ∧ qt h x = qt h y := by
  rw [dvd_iff_of_bound (d := 2 * h) (y := x - y) (by omega) (by omega) (by omega)]
  rcases pos_cases hx0 hx1 hxh with hx | hx | hx | hx | hx | hx <;>
    rcases pos_cases hy0 hy1 hyh with hy | hy | hy | hy | hy | hy <;> omega

lemma rel_sub_one :
    (h ∣ x - y) ↔ cls h x = cls h y ∧ (4 ≤ qt h x ∨ qt h x % 2 = qt h y % 2) := by
  rw [dvd_iff_of_bound (d := h) (y := x - y) hh (by omega) (by omega)]
  rcases pos_cases hx0 hx1 hxh with hx | hx | hx | hx | hx | hx <;>
    rcases pos_cases hy0 hy1 hyh with hy | hy | hy | hy | hy | hy <;> omega

lemma rel_add_two :
    (2 * h ∣ x + y) ↔ cls h x = cls h y ∧ (qt h x + qt h y = 3 ∨ qt h x + qt h y = 9) := by
  rw [dvd_iff_of_bound (d := 2 * h) (y := x + y) (by omega) (by omega) (by omega)]
  rcases pos_cases hx0 hx1 hxh with hx | hx | hx | hx | hx | hx <;>
    rcases pos_cases hy0 hy1 hyh with hy | hy | hy | hy | hy | hy <;> omega

lemma rel_add_one :
    (h ∣ x + y) ↔ cls h x = cls h y ∧ (4 ≤ qt h x ∨ (qt h x + qt h y) % 2 = 1) := by
  rw [dvd_iff_of_bound (d := h) (y := x + y) hh (by omega) (by omega)]
  rcases pos_cases hx0 hx1 hxh with hx | hx | hx | hx | hx | hx <;>
    rcases pos_cases hy0 hy1 hyh with hy | hy | hy | hy | hy | hy <;> omega

end Rel

lemma tgt_spec {c : ℤ} {q : ℕ} (hc1 : 1 ≤ c) (hc3 : c ≤ 3) (hq : q ≤ 5) :
    0 < tgt c q ∧ tgt c q < 2 * 8 ∧ tgt c q ≠ 8 ∧ qt 8 (tgt c q) = q ∧
      cls 8 (tgt c q) = if 4 ≤ q then 0 else c := by
  unfold tgt qt cls
  split_ifs <;> omega

lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

lemma relabel_bounds (c : Fin 3 → ℤ) (i : Fin 3) : 1 ≤ relabel c i ∧ relabel c i ≤ 3 := by
  unfold relabel
  split_ifs <;> omega

lemma relabel_iff (c : Fin 3 → ℤ) (i j : Fin 3) : relabel c i = relabel c j ↔ c i = c j := by
  constructor
  · intro hij
    unfold relabel at hij
    rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
      split_ifs at hij <;> omega
  · intro h
    unfold relabel
    rw [h]

/-- **Pattern realizability, arithmetic form.** Three points of `ℤ/2h \ {0, h}` have the same
pattern as three points of `ℤ/16 \ {0, 8}`. -/
theorem pattern_core {h : ℤ} (hh : 0 < h) (r : Fin 3 → ℤ) (hr0 : ∀ i, 0 ≤ r i)
    (hr1 : ∀ i, r i < 2 * h) (hrh : ∀ i, ¬ h ∣ r i) :
    ∃ b : Fin 3 → ℤ, (∀ i, 0 ≤ b i ∧ ¬ (8 : ℤ) ∣ b i) ∧ ∀ i j,
      ((2 * h ∣ r i - r j) ↔ (2 * 8 ∣ b i - b j)) ∧ ((h ∣ r i - r j) ↔ (8 ∣ b i - b j)) ∧
      ((2 * h ∣ r i + r j) ↔ (2 * 8 ∣ b i + b j)) ∧ ((h ∣ r i + r j) ↔ (8 ∣ b i + b j)) := by
  have hr : ∀ i, 0 < r i ∧ r i < 2 * h ∧ r i ≠ h := fun i => by
    refine ⟨lt_of_le_of_ne (hr0 i) fun h0 => hrh i ?_, hr1 i, fun h1 => hrh i ?_⟩
    · rw [← h0]
      exact dvd_zero h
    · rw [h1]
  let c : Fin 3 → ℤ := fun i => cls h (r i)
  have ht := fun i => tgt_spec (relabel_bounds c i).1 (relabel_bounds c i).2 (qt_le h (r i))
  refine ⟨fun i => tgt (relabel c i) (qt h (r i)), fun i => ⟨(ht i).1.le, ?_⟩, fun i j => ?_⟩
  · obtain ⟨h1, h2, h3, -, -⟩ := ht i
    show ¬ (8 : ℤ) ∣ tgt (relabel c i) (qt h (r i))
    omega
  · obtain ⟨hi0, hi1, hi2, hqi, hci⟩ := ht i
    obtain ⟨hj0, hj1, hj2, hqj, hcj⟩ := ht j
    have hs := fun {u v : ℤ} (hu : 0 < u ∧ u < 2 * h ∧ u ≠ h) (hv : 0 < v ∧ v < 2 * h ∧ v ≠ h) =>
      And.intro (rel_sub_two hh hu.1 hu.2.1 hu.2.2 hv.1 hv.2.1 hv.2.2)
        (And.intro (rel_sub_one hh hu.1 hu.2.1 hu.2.2 hv.1 hv.2.1 hv.2.2)
        (And.intro (rel_add_two hh hu.1 hu.2.1 hu.2.2 hv.1 hv.2.1 hv.2.2)
          (rel_add_one hh hu.1 hu.2.1 hu.2.2 hv.1 hv.2.1 hv.2.2)))
    obtain ⟨s1, s2, s3, s4⟩ := hs (hr i) (hr j)
    have h8 : (0 : ℤ) < 8 := by norm_num
    obtain ⟨t1, t2, t3, t4⟩ := And.intro (rel_sub_two h8 hi0 hi1 hi2 hj0 hj1 hj2)
      (And.intro (rel_sub_one h8 hi0 hi1 hi2 hj0 hj1 hj2)
      (And.intro (rel_add_two h8 hi0 hi1 hi2 hj0 hj1 hj2) (rel_add_one h8 hi0 hi1 hi2 hj0 hj1 hj2)))
    have key : cls h (r i) = cls h (r j) ↔
        cls 8 (tgt (relabel c i) (qt h (r i))) = cls 8 (tgt (relabel c j) (qt h (r j))) := by
      rw [hci, hcj]
      have hrel : relabel c i = relabel c j ↔ cls h (r i) = cls h (r j) := relabel_iff c i j
      have bi := relabel_bounds c i
      have bj := relabel_bounds c j
      obtain ⟨ci0, ci1⟩ := cls_spec (hr i).1 (hr i).2.1 (hr i).2.2
      obtain ⟨cj0, cj1⟩ := cls_spec (hr j).1 (hr j).2.1 (hr j).2.2
      split_ifs <;> omega
    rw [s1, s2, s3, s4, t1, t2, t3, t4, hqi, hqj, key]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-! ### From roots of unity to exponents -/

section Complex

variable {h : ℕ} {ω : ℂ}

lemma sq_zpow_eq_one_iff (hω : IsPrimitiveRoot ω (2 * h)) (m : ℤ) :
    (ω ^ m) ^ 2 = 1 ↔ (h : ℤ) ∣ m := by
  rw [← zpow_natCast, ← zpow_mul, hω.zpow_eq_one_iff_dvd]
  push_cast
  rw [mul_comm m 2]
  exact mul_dvd_mul_iff_left two_ne_zero

/-- The pattern relations of `x, y` in terms of exponents of `x^2 = ω^r`, `y^2 = ω^s`. -/
lemma rel_complex (hh : 0 < h) (hω : IsPrimitiveRoot ω (2 * h)) {x y : ℂ} {r s : ℤ}
    (hx : x ^ 2 = ω ^ r) (hy : y ^ 2 = ω ^ s) (hyu : y * star y = 1) :
    ((x * star y) ^ 2 = 1 ↔ 2 * (h : ℤ) ∣ r - s) ∧ ((x * star y) ^ 4 = 1 ↔ (h : ℤ) ∣ r - s) ∧
    ((x * y) ^ 2 = 1 ↔ 2 * (h : ℤ) ∣ r + s) ∧ ((x * y) ^ 4 = 1 ↔ (h : ℤ) ∣ r + s) := by
  have hω0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hsy : star y = y⁻¹ := eq_inv_of_mul_eq_one_right hyu
  have e1 : (x * star y) ^ 2 = ω ^ (r - s) := by
    rw [hsy, mul_pow, inv_pow, hx, hy, zpow_sub₀ hω0, div_eq_mul_inv]
  have e2 : (x * y) ^ 2 = ω ^ (r + s) := by
    rw [mul_pow, hx, hy, zpow_add₀ hω0]
  have f1 : (x * star y) ^ 4 = (ω ^ (r - s)) ^ 2 := by rw [← e1]; ring
  have f2 : (x * y) ^ 4 = (ω ^ (r + s)) ^ 2 := by rw [← e2]; ring
  have z2 : ∀ m : ℤ, ω ^ m = 1 ↔ 2 * (h : ℤ) ∣ m := fun m => by
    exact_mod_cast hω.zpow_eq_one_iff_dvd m
  rw [e1, e2, f1, f2, z2, z2, sq_zpow_eq_one_iff hω, sq_zpow_eq_one_iff hω]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

end Complex

/-- **Pattern realizability.** Let `λ_1, λ_2, λ_3` be non-Gaussian `2^K`-th roots of unity, for any
`K`. Then there are non-Gaussian `32`-nd roots of unity `μ_1, μ_2, μ_3` with the same pattern: for all
`i, j`, `λ_i λ̄_j` lies in `μ_2` (resp. `μ_4`) iff `μ_i μ̄_j` does, and `λ_i λ_j` lies in `μ_2`
(resp. `μ_4`) iff `μ_i μ_j` does. -/
theorem pattern_realizability' (K : ℕ) (lam : Fin 3 → ℂ) (hlam : ∀ i, lam i ^ (2 ^ K) = 1)
    (hng : ∀ i, lam i ^ 4 ≠ 1) :
    ∃ mu : Fin 3 → ℂ, (∀ i, mu i ^ 32 = 1) ∧ (∀ i, mu i ^ 4 ≠ 1) ∧ ∀ i j,
      (((lam i * star (lam j)) ^ 2 = 1 ↔ (mu i * star (mu j)) ^ 2 = 1) ∧
        ((lam i * star (lam j)) ^ 4 = 1 ↔ (mu i * star (mu j)) ^ 4 = 1) ∧
        ((lam i * lam j) ^ 2 = 1 ↔ (mu i * mu j) ^ 2 = 1) ∧
        ((lam i * lam j) ^ 4 = 1 ↔ (mu i * mu j) ^ 4 = 1)) := by
  obtain _ | _ | k := K
  · exfalso
    apply hng 0
    have h1 : lam 0 = 1 := by simpa using hlam 0
    rw [h1, one_pow]
  · exfalso
    apply hng 0
    have h1 : lam 0 ^ 2 = 1 := by simpa using hlam 0
    rw [show lam 0 ^ 4 = (lam 0 ^ 2) ^ 2 by ring, h1, one_pow]
  have hH0 : 0 < 2 ^ k := by positivity
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω (2 * 2 ^ k) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by omega)⟩
  have hsq : ∀ i, (lam i ^ 2) ^ (2 * 2 ^ k) = 1 := fun i => by
    rw [← pow_mul, show 2 * (2 * 2 ^ k) = 2 ^ (k + 1 + 1) by ring]
    exact hlam i
  have : NeZero (2 * 2 ^ k) := ⟨by omega⟩
  have hex : ∀ i, ∃ m < 2 * 2 ^ k, ω ^ m = lam i ^ 2 := fun i =>
    hω.eq_pow_of_pow_eq_one (hsq i)
  choose r hr hr' using hex
  have hlu : ∀ i, lam i * star (lam i) = 1 := fun i =>
    unit_of_pow_eq_one (hlam i) (pow_pos two_pos _).ne'
  have hlz : ∀ i, lam i ^ 2 = ω ^ ((r i : ℕ) : ℤ) := fun i => by rw [zpow_natCast, hr']
  have hnd : ∀ i, ¬ ((2 ^ k : ℕ) : ℤ) ∣ (r i : ℤ) := fun i hd => by
    apply hng i
    rw [show lam i ^ 4 = (lam i ^ 2) ^ 2 by ring, hlz, (sq_zpow_eq_one_iff hω _).2 hd]
  obtain ⟨b, hb, hbr⟩ := pattern_core (h := ((2 ^ k : ℕ) : ℤ)) (by exact_mod_cast hH0)
    (fun i => (r i : ℤ)) (fun i => by positivity) (fun i => by show (r i : ℤ) < 2 * ((2 ^ k : ℕ) : ℤ); exact_mod_cast hr i) hnd
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ 32 :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by norm_num)⟩
  have hζ2 : IsPrimitiveRoot (ζ ^ 2) (2 * 8) := hζ.pow (by norm_num) (by norm_num)
  have hm32 : ∀ i, (ζ ^ (b i).toNat) ^ 32 = 1 := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hmz : ∀ i, (ζ ^ (b i).toNat) ^ 2 = (ζ ^ 2) ^ (b i) := fun i => by
    rw [← pow_mul, mul_comm, pow_mul, ← zpow_natCast, Int.toNat_of_nonneg (hb i).1]
  have hmu : ∀ i, ζ ^ (b i).toNat * star (ζ ^ (b i).toNat) = 1 := fun i =>
    unit_of_pow_eq_one (hm32 i) (by norm_num)
  refine ⟨fun i => ζ ^ (b i).toNat, hm32, fun i hd => (hb i).2 ?_, fun i j => ?_⟩
  · have h4 := (sq_zpow_eq_one_iff hζ2 (b i)).1 (by
      rw [← hmz, ← pow_mul]
      exact hd)
    exact_mod_cast h4
  · obtain ⟨l1, l2, l3, l4⟩ := rel_complex hH0 hω (hlz i) (hlz j) (hlu j)
    obtain ⟨m1, m2, m3, m4⟩ := rel_complex (h := 8) (by norm_num) hζ2 (hmz i) (hmz j) (hmu j)
    obtain ⟨c1, c2, c3, c4⟩ := hbr i j
    push_cast at l1 l2 l3 l4 m1 m2 m3 m4 c1 c2 c3 c4
    exact ⟨l1.trans (c1.trans m1.symm), l2.trans (c2.trans m2.symm), l3.trans (c3.trans m3.symm),
      l4.trans (c4.trans m4.symm)⟩

end SemiClifford4Q
