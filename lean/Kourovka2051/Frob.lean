module

public import Kourovka2051.Basic

@[expose] public section

/-!
# Frobenius groups `ZMod q ⋊ C_d` and a kernel-checkable certificate

For `q = 1 + d (t - d)` and a unit `ρ` of `ZMod q` with `ρ ^ d = 1` such that `ρ ^ e - 1` is a
unit for `0 < e < d`, the group `ZMod q ⋊ C_d` (the generator acting by `ρ`) is nonabelian of odd
order `q d` and has `d + (q - 1) / d = t` conjugacy classes (`exists_group_of_frob`).

`certOK t d r` is a Boolean check of these hypotheses for `ρ = r`, written with `Nat.rec` so
that the kernel evaluates it quickly; `packOK n t p` checks `n` consecutive odd targets from `t`
whose certificates `(d, r)` are packed in `p`, 40 bits per entry.
-/

namespace Kourovka2051

open Finset

/-- The character `ZMod d → (ZMod q)ˣ`, `x ↦ u ^ x.val`. -/
def powChar {q d : ℕ} [NeZero d] (u : (ZMod q)ˣ) (hu : u ^ d = 1) :
    Multiplicative (ZMod d) →* (ZMod q)ˣ where
  toFun x := u ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul]
    rw [ZMod.val_add, ← pow_add]
    exact (pow_eq_pow_mod _ hu).symm

/-- **Frobenius groups.** -/
theorem exists_group_of_frob {t d q : ℕ} (hq : q = 1 + d * (t - d)) (ρ : ZMod q)
    (hd3 : 3 ≤ d) (hdt : d < t) (hdodd : Odd d) (htodd : Odd t)
    (hpow : ρ ^ d = 1) (hfree : ∀ e : ℕ, 0 < e → e < d → IsUnit (ρ ^ e - 1)) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t := by
  have hdpos : 0 < d * (t - d) := Nat.mul_pos (by omega) (by omega)
  have hq1 : 1 < q := by omega
  have : NeZero q := ⟨by omega⟩
  have : NeZero d := ⟨by omega⟩
  have : Fact (1 < q) := ⟨hq1⟩
  let u : (ZMod q)ˣ := Units.ofPowEqOne ρ d hpow (by omega)
  have hu : (u : ZMod q) = ρ := Units.val_ofPowEqOne _ _ _ _
  have hud : u ^ d = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, hpow, Units.val_one])
  set χ := powChar u hud with hχdef
  have hχ_apply : ∀ x, ((χ x : (ZMod q)ˣ) : ZMod q) = ρ ^ (Multiplicative.toAdd x).val := by
    intro x
    show ((u ^ (Multiplicative.toAdd x).val : (ZMod q)ˣ) : ZMod q) = _
    rw [Units.val_pow_eq_pow_val, hu]
  have hval : ∀ x : Multiplicative (ZMod d), x ≠ 1 →
      0 < (Multiplicative.toAdd x).val ∧ (Multiplicative.toAdd x).val < d := by
    intro x hx
    refine ⟨ZMod.val_pos.2 ?_, ZMod.val_lt _⟩
    intro h
    exact hx (by rw [← ofAdd_toAdd x, h, ofAdd_zero])
  have hunit : ∀ x : Multiplicative (ZMod d), x ≠ 1 → IsUnit ((χ x : ZMod q) - 1) := by
    intro x hx
    rw [hχ_apply]
    exact hfree _ (hval x hx).1 (hval x hx).2
  have hfp : ∀ x, χ x = 1 ↔ x = 1 := by
    intro x
    refine ⟨fun h => ?_, fun h => by rw [h, map_one]⟩
    by_contra hx
    have := hunit x hx
    rw [h, Units.val_one, sub_self] at this
    exact not_isUnit_zero this
  have hχ : ∀ x, χ x = 1 ∨ IsUnit ((χ x : ZMod q) - 1) := by
    intro x
    by_cases hx : x = 1
    · left; rw [hx, map_one]
    · right; exact hunit x hx
  have hk := classNum_sd_mul χ hχ
  have hQ : Nat.card (Multiplicative (ZMod d)) = d := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcomm : Nat.card {p : Multiplicative (ZMod d) × Multiplicative (ZMod d) //
      Commute p.1 p.2} = d * d := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv
      (fun p : Multiplicative (ZMod d) × Multiplicative (ZMod d) => Commute.all p.1 p.2)),
      Nat.card_prod, hQ]
  have hker : Nat.card {p : Multiplicative (ZMod d) × Multiplicative (ZMod d) //
      Commute p.1 p.2 ∧ χ p.1 = 1 ∧ χ p.2 = 1} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨(1, 1), Commute.one_left 1, map_one χ, map_one χ⟩, fun y => ?_⟩
    obtain ⟨⟨a, b⟩, -, ha, hb⟩ := y
    have ha' : a = 1 := (hfp a).1 ha
    have hb' : b = 1 := (hfp b).1 hb
    subst ha' hb'
    rfl
  rw [hcomm, hker, hQ, mul_one] at hk
  have hcard : Nat.card (ConjClasses (SD q χ)) = t := by
    have e1 : q ^ 2 - q = q * (d * (t - d)) := by
      rw [sq, ← Nat.mul_sub_one]; congr 1; omega
    rw [e1] at hk
    have e2 : q * (d * d) + q * (d * (t - d)) = t * (q * d) := by
      rw [← mul_add, ← mul_add, show d + (t - d) = t by omega]; ring
    rw [e2] at hk
    exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega) (by omega)) hk
  refine ⟨SD q χ, inferInstance, Finite.of_equiv _ SemidirectProduct.equivProd.symm,
    sd_nonabelian hq1 χ (Multiplicative.ofAdd 1) (hunit _ ?_), ?_, hcard⟩
  · intro h
    have h1 := congrArg Multiplicative.toAdd h
    simp only [toAdd_ofAdd, toAdd_one] at h1
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_one'' (by omega), ZMod.val_zero] at h2
    exact one_ne_zero h2
  · refine sd_odd_card χ ?_ (by rw [hQ]; exact hdodd)
    have hev : Even (t - d) := Nat.Odd.sub_odd htodd hdodd
    rw [hq]
    exact (hev.mul_left d).one_add

/-! ### The certificate check -/

/-- For `x = r ^ e % q`, `loopFP q r n x` checks that `r ^ e' - 1` is coprime to `q` for
`e ≤ e' < e + n`, and that `r ^ (e + n) ≡ 1 (mod q)`. -/
def loopFP (q r : ℕ) (n : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun x => x % q == 1)
    (fun _ ih x => Nat.gcd ((x + q - 1) % q) q == 1 && ih (x * r % q)) n

lemma loopFP_sound (q r : ℕ) (hq : 1 ≤ q) (n : ℕ) : ∀ (x e : ℕ),
    ((x : ℕ) : ZMod q) = (r : ZMod q) ^ e → loopFP q r n x = true →
      (∀ i < n, IsUnit ((r : ZMod q) ^ (e + i) - 1)) ∧ (r : ZMod q) ^ (e + n) = 1 := by
  induction n with
  | zero =>
    intro x e hx h
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), ?_⟩
    have h' : x % q = 1 := by simpa [loopFP] using h
    rw [Nat.add_zero, ← hx, ← ZMod.natCast_mod, h', Nat.cast_one]
  | succ n ih =>
    intro x e hx h
    have h' : Nat.gcd ((x + q - 1) % q) q = 1 ∧ loopFP q r n (x * r % q) = true := by
      simpa [loopFP] using h
    have hx' : (((x * r % q : ℕ)) : ZMod q) = (r : ZMod q) ^ (e + 1) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hx, pow_succ]
    obtain ⟨h1, h2⟩ := ih (x * r % q) (e + 1) hx' h'.2
    have h0 : IsUnit ((r : ZMod q) ^ e - 1) := by
      have hu := (ZMod.isUnit_iff_coprime _ q).2 h'.1
      rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, hx,
        Nat.cast_one, add_zero] at hu
      exact hu
    refine ⟨fun i hi => ?_, by rw [← h2]; ring_nf⟩
    rcases i with _ | i
    · simpa using h0
    · have := h1 i (by omega)
      rw [show e + 1 + i = e + (i + 1) by ring] at this
      exact this

/-- The Boolean certificate check for the target `t`: `d` and `r` as in `exists_group_of_frob`. -/
def certOK (t d r : ℕ) : Bool :=
  3 ≤ d && d < t && d % 2 == 1 && loopFP (1 + d * (t - d)) r (d - 1) (r % (1 + d * (t - d)))

theorem certOK_sound (t d r : ℕ) (h : certOK t d r = true) (ht : Odd t) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hd3, hdt⟩, hdodd⟩, hloop⟩ := h
  set q := 1 + d * (t - d) with hq
  have hl := loopFP_sound q r (by omega) (d - 1) (r % q) 1
    (by rw [ZMod.natCast_mod, pow_one]) hloop
  refine exists_group_of_frob hq (r : ZMod q) hd3 hdt (Nat.odd_iff.2 hdodd) ht ?_ ?_
  · rw [← hl.2]; congr 1; omega
  · intro e he hed
    have := hl.1 (e - 1) (by omega)
    rwa [show 1 + (e - 1) = e by omega] at this

/-- `packOK n t p` checks `n` consecutive odd targets `t, t + 2, ...` with certificates packed in
`p`: entry `i` is `p / 2 ^ (40 i) % 2 ^ 40`, with `d` its low 10 bits and `r` the next 30. -/
def packOK (n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih t p => certOK t (p % 1024) (p / 1024 % 1073741824) && ih (t + 2) (p / 1099511627776))
    n

theorem packOK_sound (n : ℕ) : ∀ (t p : ℕ), packOK n t p = true → Odd t → ∀ i < n,
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t + 2 * i := by
  induction n with
  | zero => intro t p _ _ i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    intro t p h ht i hi
    have h' : certOK t (p % 1024) (p / 1024 % 1073741824) = true ∧
        packOK n (t + 2) (p / 1099511627776) = true := by
      simpa [packOK] using h
    rcases i with _ | i
    · simpa using certOK_sound _ _ _ h'.1 ht
    · have := ih (t + 2) _ h'.2 (by obtain ⟨k, rfl⟩ := ht; exact ⟨k + 1, by ring⟩) i (by omega)
      rwa [show t + 2 + 2 * i = t + 2 * (i + 1) by ring] at this

end Kourovka2051
