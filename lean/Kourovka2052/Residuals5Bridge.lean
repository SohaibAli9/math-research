module

public import Kourovka2052.Spec
public import Kourovka2052.Section1
public import Kourovka2052.CharTheory
public import Kourovka2052.ClassFormulas
public import Kourovka2052.SieveArith
public import Kourovka2052.SieveBridge
public import Kourovka2052.Residuals5

@[expose] public section

/-!
# Unconditional Exclusions for All Six Section 5 Residual Orders

Combines `SieveArith` (`single_263169_false`, `rows_263169`, `rows_263655`, `rows_269325`,
`rows_266625`), `SieveBridge` (`solvableSieveModel`), `ClassFormulas`, and `Residuals5` to
prove unconditional exclusions of all six Section 5 orders:
- `263169 = 3^6 * 19^2` (`k = 1025`)
- `263655 = 3^5 * 5 * 7 * 31` (`k = 1511`)
- `269325 = 3^4 * 5^2 * 7 * 19` (`k = 7181`)
- `266625 = 3^3 * 5^3 * 79` (`k = 4481`)
- `268119 = 3^2 * 31^3` (`k = 5975`) [already unconditional in `Residuals5`]
- `299475 = 3^2 * 5^2 * 11^3` (`k = 37331`) [already unconditional in `Residuals5`]
-/

namespace Kourovka2052

/-- Helper: any non-trivial automorphism of a group of prime order `p` fixes only `1`. -/
lemma fixed_eq_one_of_prime_card {P : Type*} [Group P] [Finite P] {p : ℕ} (hp : p.Prime)
    (hP : Nat.card P = p) (φ : MulAut P) (hne : φ ≠ 1) {z : P} (hfix : φ z = z) : z = 1 := by
  have hlt : Nat.card (fixedByAut φ) < p := hP ▸ card_fixedByAut_lt_of_ne_one φ hne
  have hdvd : Nat.card (fixedByAut φ) ∣ p := hP ▸ card_fixedByAut_dvd φ
  have h1 : Nat.card (fixedByAut φ) = 1 :=
    ((Nat.dvd_prime hp).mp hdvd).resolve_right (by omega)
  have hbot : fixedByAut φ = ⊥ := Subgroup.card_eq_one.mp h1
  have hz : z ∈ fixedByAut φ := hfix
  rwa [hbot, Subgroup.mem_bot] at hz

/-- Helper: `H ⧸ (conjAction P H).ker` is cyclic whenever `P` has prime order `p`. -/
lemma isCyclic_quotient_ker_conjAction_of_prime_card {X : Type*} [Group X] [Finite X]
    (P H : Subgroup X) [P.Normal] {p : ℕ} (hp : p.Prime) (hP : Nat.card P = p) :
    IsCyclic (H ⧸ (conjAction P H).ker) := by
  have : Fact p.Prime := ⟨hp⟩
  have hPcyc : IsCyclic P := isCyclic_of_prime_card hP
  obtain ⟨g, hg⟩ := hPcyc.exists_generator
  have hg_ord : orderOf g = p := by
    rw [← Nat.card_zpowers, show Subgroup.zpowers g = ⊤ from eq_top_iff.mpr fun x _ => hg x,
      Subgroup.card_top, hP]
  have hpow : ∀ h : H, ∃ k : ℕ, (conjAction P H h) g = g ^ k := by
    intro h
    obtain ⟨m, hm⟩ := hg ((conjAction P H h) g)
    refine ⟨(m % (p : ℤ)).toNat, ?_⟩
    have hm' : g ^ m = (conjAction P H h) g := hm
    rw [← hm', ← zpow_mod_orderOf, hg_ord]
    have hnn : 0 ≤ m % (p : ℤ) := Int.emod_nonneg m (Nat.cast_ne_zero.mpr hp.ne_zero)
    conv_lhs => rw [← Int.toNat_of_nonneg hnn]
    rw [zpow_natCast]
  let k : H → ℕ := fun h => (hpow h).choose
  have hk_spec : ∀ h : H, (conjAction P H h) g = g ^ k h := fun h => (hpow h).choose_spec
  have hne0 : ∀ h : H, (k h : ZMod p) ≠ 0 := by
    intro h h0
    have hdvd : p ∣ k h := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hdvd_ord : orderOf g ∣ k h := hg_ord.symm ▸ hdvd
    have h1 : (conjAction P H h) g = 1 := by
      rw [hk_spec h]
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd_ord
    have hg1 : g = 1 := (conjAction P H h).injective (by rw [h1, map_one])
    rw [hg1, orderOf_one] at hg_ord
    exact hp.ne_one hg_ord.symm
  let ρ : H →* (ZMod p)ˣ :=
    { toFun := fun h => Units.mk0 (k h : ZMod p) (hne0 h)
      map_one' := by
        apply Units.ext
        change (k 1 : ZMod p) = 1
        have hspec := hk_spec 1
        rw [map_one, MulAut.one_apply] at hspec
        have h1 : g ^ k 1 = g ^ 1 := by rw [pow_one]; exact hspec.symm
        have hmod : k 1 ≡ 1 [MOD p] := hg_ord ▸ pow_eq_pow_iff_modEq.mp h1
        simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
      map_mul' := fun h₁ h₂ => by
        apply Units.ext
        change (k (h₁ * h₂) : ZMod p) = (k h₁ : ZMod p) * (k h₂ : ZMod p)
        have h12 : g ^ k (h₁ * h₂) = g ^ (k h₂ * k h₁) := by
          calc g ^ k (h₁ * h₂)
              = (conjAction P H (h₁ * h₂)) g := (hk_spec (h₁ * h₂)).symm
            _ = (conjAction P H h₁) ((conjAction P H h₂) g) := by rw [map_mul]; rfl
            _ = (conjAction P H h₁) (g ^ k h₂) := by rw [hk_spec h₂]
            _ = ((conjAction P H h₁) g) ^ k h₂ := map_pow _ _ _
            _ = (g ^ k h₁) ^ k h₂ := by rw [hk_spec h₁]
            _ = g ^ (k h₂ * k h₁) := by rw [← pow_mul, mul_comm]
        have hmod : k (h₁ * h₂) ≡ k h₂ * k h₁ [MOD p] :=
          hg_ord ▸ pow_eq_pow_iff_modEq.mp h12
        rw [← Nat.cast_mul, mul_comm (k h₁)]
        exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod }
  have hker : ρ.ker = (conjAction P H).ker := by
    ext h
    simp only [MonoidHom.mem_ker]
    constructor
    · intro hρ
      have h1 : (k h : ZMod p) = ((1 : ℕ) : ZMod p) := by
        have hv : ((ρ h : (ZMod p)ˣ) : ZMod p) = 1 := congrArg Units.val hρ
        simpa [ρ] using hv
      have hmod : k h ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
      have hmod_ord : k h ≡ 1 [MOD orderOf g] := hg_ord.symm ▸ hmod
      have hfixg : (conjAction P H h) g = g := by
        rw [hk_spec h]
        simpa using pow_eq_pow_iff_modEq.mpr hmod_ord
      ext x
      obtain ⟨m, rfl⟩ := hg x
      change ((conjAction P H h) (g ^ m) : X) = (g ^ m : P)
      rw [map_zpow, hfixg]
    · intro hh
      apply Units.ext
      change (k h : ZMod p) = 1
      have hspec := hk_spec h
      rw [hh, MulAut.one_apply] at hspec
      have h1 : g ^ k h = g ^ 1 := by rw [pow_one]; exact hspec.symm
      have hmod : k h ≡ 1 [MOD p] := hg_ord ▸ pow_eq_pow_iff_modEq.mp h1
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  let e : (H ⧸ (conjAction P H).ker) ≃* ρ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans (QuotientGroup.quotientKerEquivRange ρ)
  have : IsCyclic ρ.range := inferInstance
  exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective

/-- Helper for two normal Sylow subgroups of distinct prime orders `p₁, p₂` in a finite solvable group. -/
lemma double_prime_sylow_setup {G : Type} [Group G] [Finite G] [Group.IsSolvable G]
    (p₁ p₂ h : ℕ) (hp1 : p₁.Prime) (hp2 : p₂.Prime) (hne : p₁ ≠ p₂)
    (hcard : Nat.card G = p₁ * p₂ * h)
    (hcop1 : Nat.Coprime p₁ h) (hcop2 : Nat.Coprime p₂ h)
    (hno1 : ∀ q, ¬ HasArrow (Nat.card G) (classNum G) p₁ q)
    (hno2 : ∀ q, ¬ HasArrow (Nat.card G) (classNum G) p₂ q) :
    ∃ (H : Subgroup G) (A B : Subgroup H) (_ : A.Normal) (_ : B.Normal),
      Nat.card H = h ∧
      let d := Nat.card (H ⧸ A)
      let e := Nat.card (H ⧸ B)
      let C := A ⊓ B
      let z := Nat.card (H ⧸ C)
      d ∣ Nat.gcd h (p₁ - 1) ∧
      e ∣ Nat.gcd h (p₂ - 1) ∧
      d ∣ z ∧ e ∣ z ∧ z ∣ Nat.gcd h (d * e) ∧
      IsCyclic (H ⧸ A) ∧ IsCyclic (H ⧸ B) ∧
      IsCyclic (A ⧸ C.subgroupOf A) ∧ Nat.card (A ⧸ C.subgroupOf A) = z / d ∧
      IsCyclic (B ⧸ C.subgroupOf B) ∧ Nat.card (B ⧸ C.subgroupOf B) = z / e ∧
      SolvableValid (h / z) (classNum C) ∧
      SolvableValidLift (h / d) (z / d) (classNum C) (classNum A) ∧
      SolvableValidLift (h / e) (z / e) (classNum C) (classNum B) ∧
      SolvableValidLift h d (classNum A) (classNum H) ∧
      SolvableValidLift h e (classNum B) (classNum H) ∧
      classNum G = classNum H + (p₁ - 1) / d * classNum A + (p₂ - 1) / e * classNum B +
        (p₁ - 1) * (p₂ - 1) / z * classNum C := by
  have : Fact p₁.Prime := ⟨hp1⟩
  have : Fact p₂.Prime := ⟨hp2⟩
  obtain P₁ : Sylow p₁ G := Classical.arbitrary ..
  obtain P₂ : Sylow p₂ G := Classical.arbitrary ..
  have hP1_norm : (P₁ : Subgroup G).Normal := by
    by_contra hnn
    obtain ⟨q, hq⟩ := arrow_of_not_normal_sylow hp1 P₁ hnn (le_refl (classNum G))
    exact hno1 q hq
  have hP2_norm : (P₂ : Subgroup G).Normal := by
    by_contra hnn
    obtain ⟨q, hq⟩ := arrow_of_not_normal_sylow hp2 P₂ hnn (le_refl (classNum G))
    exact hno2 q hq
  have hcop12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp1 hp2).mpr hne
  have hP1_card : Nat.card (P₁ : Subgroup G) = p₁ := by
    rw [P₁.card_eq_multiplicity, hcard]
    have hnd : ¬ p₁ ∣ p₂ * h := by
      have hc : Nat.Coprime p₁ (p₂ * h) := hcop12.mul_right hcop1
      intro hd
      have h1 : p₁ ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl p₁) hd
        rwa [hc.gcd_eq_one] at this
      exact hp1.not_dvd_one h1
    have hfact : (p₁ * p₂ * h).factorization p₁ = 1 := by
      rw [mul_assoc, Nat.factorization_mul hp1.ne_zero (by
        intro h0; rw [mul_assoc, h0, mul_zero] at hcard
        exact absurd hcard (Nat.pos_iff_ne_zero.mp Nat.card_pos))]
      simp only [Finsupp.add_apply, hp1.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    rw [hfact, pow_one]
  have hP2_card : Nat.card (P₂ : Subgroup G) = p₂ := by
    rw [P₂.card_eq_multiplicity, hcard]
    have hnd : ¬ p₂ ∣ p₁ * h := by
      have hc : Nat.Coprime p₂ (p₁ * h) := hcop12.symm.mul_right hcop2
      intro hd
      have h1 : p₂ ∣ 1 := by
        have := Nat.dvd_gcd (dvd_refl p₂) hd
        rwa [hc.gcd_eq_one] at this
      exact hp2.not_dvd_one h1
    have hfact : (p₁ * p₂ * h).factorization p₂ = 1 := by
      have heq : p₁ * p₂ * h = p₂ * (p₁ * h) := by ring
      rw [heq, Nat.factorization_mul hp2.ne_zero (by
        intro h0; rw [h0, mul_zero] at heq; rw [heq] at hcard
        exact absurd hcard (Nat.pos_iff_ne_zero.mp Nat.card_pos))]
      simp only [Finsupp.add_apply, hp2.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    rw [hfact, pow_one]
  let P : Subgroup G := (P₁ : Subgroup G) ⊔ (P₂ : Subgroup G)
  have hP_norm : P.Normal := Subgroup.sup_normal (P₁ : Subgroup G) (P₂ : Subgroup G)
  have hinf : (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x ⟨hx1, hx2⟩
    have hd1 : orderOf x ∣ p₁ := by
      have : orderOf (⟨x, hx1⟩ : (P₁ : Subgroup G)) ∣ Nat.card (P₁ : Subgroup G) := orderOf_dvd_natCard _
      simpa [Subgroup.orderOf_mk, hP1_card] using this
    have hd2 : orderOf x ∣ p₂ := by
      have : orderOf (⟨x, hx2⟩ : (P₂ : Subgroup G)) ∣ Nat.card (P₂ : Subgroup G) := orderOf_dvd_natCard _
      simpa [Subgroup.orderOf_mk, hP2_card] using this
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop12 hd1 hd2)
  have h12 : ∀ a ∈ (P₁ : Subgroup G), ∀ b ∈ (P₂ : Subgroup G), a * b = b * a := by
    intro a ha b hb
    have hc1 : a * b * a⁻¹ * b⁻¹ ∈ (P₁ : Subgroup G) := by
      have hba : b * a⁻¹ * b⁻¹ ∈ (P₁ : Subgroup G) :=
        hP1_norm.conj_mem a⁻¹ ((P₁ : Subgroup G).inv_mem ha) b
      simpa [mul_assoc] using (P₁ : Subgroup G).mul_mem ha hba
    have hc2 : a * b * a⁻¹ * b⁻¹ ∈ (P₂ : Subgroup G) := by
      have hab : a * b * a⁻¹ ∈ (P₂ : Subgroup G) := hP2_norm.conj_mem b hb a
      exact (P₂ : Subgroup G).mul_mem hab ((P₂ : Subgroup G).inv_mem hb)
    have h1 : a * b * a⁻¹ * b⁻¹ = 1 := by
      have : a * b * a⁻¹ * b⁻¹ ∈ (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) := ⟨hc1, hc2⟩
      rwa [hinf, Subgroup.mem_bot] at this
    calc a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
      _ = 1 * (b * a) := by rw [h1]
      _ = b * a := one_mul _
  -- Explicit isomorphism `P₁ × P₂ ≃* P` giving both `|P| = p₁ * p₂` and `IsMulCommutative P`!
  let φP : ↥(P₁ : Subgroup G) × ↥(P₂ : Subgroup G) →* P :=
    { toFun := fun q => ⟨(q.1 : G) * (q.2 : G),
        P.mul_mem ((le_sup_left : (P₁ : Subgroup G) ≤ P) q.1.2)
          ((le_sup_right : (P₂ : Subgroup G) ≤ P) q.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun q₁ q₂ => by
        ext
        change (q₁.1 : G) * q₂.1 * (q₁.2 * q₂.2) = (q₁.1 : G) * q₁.2 * (q₂.1 * q₂.2)
        calc (q₁.1 : G) * q₂.1 * (q₁.2 * q₂.2)
            = (q₁.1 : G) * (q₂.1 * q₁.2) * q₂.2 := by group
          _ = (q₁.1 : G) * (q₁.2 * q₂.1) * q₂.2 := by rw [h12 _ q₂.1.2 _ q₁.2.2]
          _ = (q₁.1 : G) * q₁.2 * (q₂.1 * q₂.2) := by group }
  have hφP_inj : Function.Injective φP := by
    rw [injective_iff_map_eq_one]
    intro ⟨a, b⟩ h
    have hab : (a : G) * (b : G) = 1 := congrArg Subtype.val h
    have ha_eq : (a : G) = (b : G)⁻¹ := eq_inv_of_mul_eq_one_left hab
    have ha2 : (a : G) ∈ (P₂ : Subgroup G) := ha_eq ▸ (P₂ : Subgroup G).inv_mem b.2
    have ha1 : (a : G) = 1 := by
      have : (a : G) ∈ (P₁ : Subgroup G) ⊓ (P₂ : Subgroup G) := ⟨a.2, ha2⟩
      rwa [hinf, Subgroup.mem_bot] at this
    have hb1 : (b : G) = 1 := by simpa [ha1] using hab
    ext <;> simp [ha1, hb1]
  have hφP_surj : Function.Surjective φP := by
    intro x
    have htop : P ≤ (φP.range).map P.subtype := by
      apply sup_le
      · intro a ha
        exact ⟨⟨a, (le_sup_left : (P₁ : Subgroup G) ≤ P) ha⟩, ⟨(⟨a, ha⟩, 1), by ext; simp [φP]⟩, rfl⟩
      · intro b hb
        exact ⟨⟨b, (le_sup_right : (P₂ : Subgroup G) ≤ P) hb⟩, ⟨(1, ⟨b, hb⟩), by ext; simp [φP]⟩, rfl⟩
    obtain ⟨y, ⟨q, hq⟩, hyx⟩ := htop x.2
    exact ⟨q, hq.trans (Subtype.ext hyx)⟩
  let eP : (↥(P₁ : Subgroup G) × ↥(P₂ : Subgroup G)) ≃* P :=
    MulEquiv.ofBijective φP ⟨hφP_inj, hφP_surj⟩
  have hP_card : Nat.card P = p₁ * p₂ := by
    rw [← Nat.card_congr eP.toEquiv, Nat.card_prod, hP1_card, hP2_card]
  have hP1c : IsMulCommutative (P₁ : Subgroup G) :=
    isMulCommutative_of_card_le_prime_sq hp1 (Or.inl hP1_card)
  have hP2c : IsMulCommutative (P₂ : Subgroup G) :=
    isMulCommutative_of_card_le_prime_sq hp2 (Or.inl hP2_card)
  have hP_comm : IsMulCommutative P := by
    refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨qx, rfl⟩ := eP.surjective x
    obtain ⟨qy, rfl⟩ := eP.surjective y
    rw [← map_mul, ← map_mul]
    congr 1
    ext
    · exact congrArg Subtype.val (hP1c.is_comm.comm qx.1 qy.1)
    · exact congrArg Subtype.val (hP2c.is_comm.comm qx.2 qy.2)
  have hP_idx : P.index = h := by
    have hm := Subgroup.card_mul_index P
    rw [hP_card, hcard] at hm
    exact Nat.eq_of_mul_eq_mul_left (mul_pos hp1.pos hp2.pos) hm
  have hcop_P : Nat.Coprime (Nat.card P) P.index := by
    rw [hP_card, hP_idx]; exact hcop1.mul_left hcop2
  obtain ⟨H, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_P
  have hH_card : Nat.card H = h := by
    have hm : Nat.card P * Nat.card H = Nat.card G := by
      let e : P × H ≃ G := Equiv.ofBijective (fun q => (q.1 : G) * (q.2 : G)) ⟨hcomp.1, hcomp.2⟩
      rw [← Nat.card_prod, Nat.card_congr e]
    rw [hP_card, hcard] at hm
    exact Nat.eq_of_mul_eq_mul_left (mul_pos hp1.pos hp2.pos) hm
  have hcop_PH : Nat.Coprime (Nat.card P) (Nat.card H) := by rw [hH_card, ← hP_idx]; exact hcop_P
  have hfree1 : ∀ x : H, x ∉ (conjAction (P₁ : Subgroup G) H).ker →
      ∀ z : (P₁ : Subgroup G), x.1 * z.1 * x.1⁻¹ = z.1 → z = 1 := by
    intro x hx z hfix
    have hne : conjAction (P₁ : Subgroup G) H x ≠ 1 := hx
    exact fixed_eq_one_of_prime_card hp1 hP1_card (conjAction (P₁ : Subgroup G) H x) hne
      (Subtype.ext hfix)
  have hfree2 : ∀ x : H, x ∉ (conjAction (P₂ : Subgroup G) H).ker →
      ∀ z : (P₂ : Subgroup G), x.1 * z.1 * x.1⁻¹ = z.1 → z = 1 := by
    intro x hx z hfix
    have hne : conjAction (P₂ : Subgroup G) H x ≠ 1 := hx
    exact fixed_eq_one_of_prime_card hp2 hP2_card (conjAction (P₂ : Subgroup G) H x) hne
      (Subtype.ext hfix)
  have h8 := coprime_semidirect_double_free P (P₁ : Subgroup G) (P₂ : Subgroup G) H
    hcomp hcop_PH hinf rfl hfree1 hfree2
  dsimp only at h8
  set A := (conjAction (P₁ : Subgroup G) H).ker
  set B := (conjAction (P₂ : Subgroup G) H).ker
  set C := A ⊓ B
  have hcycA : IsCyclic (H ⧸ A) := isCyclic_quotient_ker_conjAction_of_prime_card (P₁ : Subgroup G) H hp1 hP1_card
  have hcycB : IsCyclic (H ⧸ B) := isCyclic_quotient_ker_conjAction_of_prime_card (P₂ : Subgroup G) H hp2 hP2_card
  rcases h8 with ⟨hd_dvd, he_dvd, hdz, hez, hz_dvd, hAC_fn, hBC_fn, hkeq⟩
  obtain ⟨hcycAC, hAC_card⟩ := hAC_fn hcycB
  obtain ⟨hcycBC, hBC_card⟩ := hBC_fn hcycA
  simp only [hH_card, hP1_card, hP2_card, Subgroup.index_eq_card] at hd_dvd he_dvd hdz hez hz_dvd hAC_card hBC_card hkeq
  set d := Nat.card (H ⧸ A)
  set e := Nat.card (H ⧸ B)
  set z := Nat.card (H ⧸ C)
  have hd_pos : 0 < d := Nat.card_pos
  have he_pos : 0 < e := Nat.card_pos
  have hz_pos : 0 < z := Nat.card_pos
  have hA_card : Nat.card A = h / d := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup A
    rw [hH_card] at hm
    have hd_h : d ∣ h := dvd_trans hd_dvd (Nat.gcd_dvd_left _ _)
    exact Nat.eq_of_mul_eq_mul_left hd_pos (hm.symm.trans (Nat.mul_div_cancel' hd_h).symm)
  have hB_card : Nat.card B = h / e := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup B
    rw [hH_card] at hm
    have he_h : e ∣ h := dvd_trans he_dvd (Nat.gcd_dvd_left _ _)
    exact Nat.eq_of_mul_eq_mul_left he_pos (hm.symm.trans (Nat.mul_div_cancel' he_h).symm)
  have hC_card : Nat.card C = h / z := by
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup C
    rw [hH_card] at hm
    have hz_h : z ∣ h := dvd_trans hz_dvd (Nat.gcd_dvd_left _ _)
    exact Nat.eq_of_mul_eq_mul_left hz_pos (hm.symm.trans (Nat.mul_div_cancel' hz_h).symm)
  have hC_eq_A : (C.subgroupOf A : Type _) ≃* C :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_mul' := fun _ _ => rfl }
  have hC_eq_B : (C.subgroupOf B : Type _) ≃* C :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_mul' := fun _ _ => rfl }
  refine ⟨H, A, B, inferInstance, inferInstance, hH_card, hd_dvd, he_dvd, hdz, hez, hz_dvd,
    hcycA, hcycB, hcycAC, hAC_card, hcycBC, hBC_card, ?_, ?_, ?_, ?_, ?_, hkeq⟩
  · rw [← hC_card]; exact solvableValid_of_group (G := C)
  · have hl := solvableValidLift_of_group (H := A) (C.subgroupOf A)
    rwa [hA_card, hAC_card, classNum_congr hC_eq_A] at hl
  · have hl := solvableValidLift_of_group (H := B) (C.subgroupOf B)
    rwa [hB_card, hBC_card, classNum_congr hC_eq_B] at hl
  · have hl := solvableValidLift_of_group (H := H) A
    rwa [hH_card] at hl
  · have hl := solvableValidLift_of_group (H := H) B
    rwa [hH_card] at hl

/-- Helper: check `¬ HasArrow n k p q` via `hasArrowBool`. -/
lemma not_hasArrow_of_bool_false {n k p q : ℕ} (h : hasArrowBool n k p q = false) :
    ¬ HasArrow n k p q := by
  intro ha
  have := (hasArrowBool_iff n k p q).mpr ha
  rw [h] at this
  cases this

/-- §5.1 Unconditional exclusion of order `263169 = 3^6 * 19^2` (`k = 1025`). -/
theorem exclude_order_263169 (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hcard : Nat.card G = 263169) (hk : classNum G = 1025) : False := by
  have hp19 : Nat.Prime 19 := by decide
  have : Fact (Nat.Prime 19) := ⟨hp19⟩
  obtain P : Sylow 19 G := Classical.arbitrary ..
  have hPnorm : (P : Subgroup G).Normal := by
    by_contra hnn
    obtain ⟨q, hq⟩ := arrow_of_not_normal_sylow hp19 P hnn (le_refl (classNum G))
    rw [hcard, hk] at hq
    have hq3 : q = 3 := by
      have ⟨_, hq_prime, _, hq_dvd, hne, _⟩ := hq
      have h319 : q ∣ 3 ^ 6 * 19 ^ 2 := by simpa using hq_dvd
      rcases hq_prime.dvd_mul.mp h319 with h3 | h19
      · have h3' : q ∣ 3 := hq_prime.dvd_of_dvd_pow h3
        exact ((Nat.dvd_prime (by decide)).mp h3').resolve_left hq_prime.ne_one
      · have h19' : q ∣ 19 := hq_prime.dvd_of_dvd_pow h19
        exact absurd (((Nat.dvd_prime hp19).mp h19').resolve_left hq_prime.ne_one) hne.symm
    subst hq3
    exact not_hasArrow_of_bool_false (by decide) hq
  have hPcard : Nat.card (P : Subgroup G) = 19 ^ 2 := by
    rw [P.card_eq_multiplicity, hcard]
    have : (263169 : ℕ).factorization 19 = 2 := by
      have heq : (263169 : ℕ) = 19 ^ 2 * 3 ^ 6 := by norm_num
      rw [heq, Nat.factorization_mul (by positivity) (by positivity)]
      simp only [Finsupp.add_apply, Nat.Prime.factorization_pow hp19,
        Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (19 : ℕ) ≠ 3), add_zero]
    rw [this]
  have hPidx : (P : Subgroup G).index = 729 := by
    have hm := Subgroup.card_mul_index (P : Subgroup G)
    rw [hPcard, hcard] at hm; omega
  have hcop : Nat.Coprime (Nat.card (P : Subgroup G)) (P : Subgroup G).index := by
    rw [hPcard, hPidx]; decide
  obtain ⟨H, _, hHcard, hcases⟩ :=
    normal_sylow_p_or_p2_dichotomy (by rw [hcard]; exact ⟨131584, rfl⟩) hp19 (P : Subgroup G) hcop
      (Or.inr hPcard)
  rw [hPidx, hPcard, hk] at hcases
  rw [hPidx] at hHcard
  rcases hcases with ⟨d, A, _, _, hAq, hd_dvd, hkeq⟩ |
    ⟨_, d, e, z, A, B, _, _, hde, hd_dvd, he_dvd, hdz, hez, hz_dvd,
     _, hAq, hBcyc, hBq, _, hACq, _, hBCq, hkeq⟩
  · have hAcard : Nat.card A = 729 / d := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup A
      rw [hHcard, hAq] at hm
      have hd_pos : 0 < d := by rw [← hAq]; exact Nat.card_pos
      have hd_h : d ∣ 729 := dvd_trans hd_dvd (Nat.gcd_dvd_left _ _)
      exact Nat.eq_of_mul_eq_mul_left hd_pos (hm.symm.trans (Nat.mul_div_cancel' hd_h).symm)
    have hV : solvableSieveModel.Valid (729 / d) (classNum A) := by
      change SolvableValid (729 / d) (classNum A)
      rw [← hAcard]; exact solvableValid_of_group (G := A)
    have hL : solvableSieveModel.ValidLift 729 d (classNum A) (classNum H) := by
      change SolvableValidLift 729 d (classNum A) (classNum H)
      have hl := solvableValidLift_of_group (H := H) A
      rwa [hHcard, hAq] at hl
    exact single_263169_false solvableSieveModel d (classNum H) (classNum A) hd_dvd hV hL hkeq
  · have hAcard : Nat.card A = 729 / d := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup A
      rw [hHcard, hAq] at hm
      have hd_pos : 0 < d := by rw [← hAq]; exact Nat.card_pos
      have hd_h : d ∣ 729 := dvd_trans hd_dvd (Nat.gcd_dvd_left _ _)
      exact Nat.eq_of_mul_eq_mul_left hd_pos (hm.symm.trans (Nat.mul_div_cancel' hd_h).symm)
    have hBcard : Nat.card B = 729 / e := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup B
      rw [hHcard, hBq] at hm
      have he_pos : 0 < e := by rw [← hBq]; exact Nat.card_pos
      have he_h : e ∣ 729 := dvd_trans he_dvd (Nat.gcd_dvd_left _ _)
      exact Nat.eq_of_mul_eq_mul_left he_pos (hm.symm.trans (Nat.mul_div_cancel' he_h).symm)
    have hC_eq_A : ((A ⊓ B).subgroupOf A : Type _) ≃* (A ⊓ B : Subgroup H) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun _ _ => rfl }
    have hC_eq_B : ((A ⊓ B).subgroupOf B : Type _) ≃* (A ⊓ B : Subgroup H) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun _ _ => rfl }
    have hCcard : Nat.card (A ⊓ B : Subgroup H) = 729 / z := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup ((A ⊓ B).subgroupOf A)
      rw [hACq, Nat.card_congr hC_eq_A.toEquiv, hAcard] at hm
      have hpos_q : 0 < Nat.card (A ⧸ (A ⊓ B).subgroupOf A) := Nat.card_pos
      have hz_pos : 0 < z := by
        by_contra hz0; have h0 : z = 0 := by omega
        rw [h0, Nat.zero_div] at hACq; omega
      have hzd_pos : 0 < z / d :=
        Nat.div_pos (Nat.le_of_dvd hz_pos hdz) (by rw [← hAq]; exact Nat.card_pos)
      have hz_h : z ∣ 729 := dvd_trans hz_dvd (Nat.gcd_dvd_left _ _)
      have hhd : 729 / d = (z / d) * (729 / z) := by
        have h1 : d * (729 / d) = 729 := Nat.mul_div_cancel' (dvd_trans hd_dvd (Nat.gcd_dvd_left _ _))
        have h2 : z * (729 / z) = 729 := Nat.mul_div_cancel' hz_h
        have h3 : d * (z / d) = z := Nat.mul_div_cancel' hdz
        have hd_pos : 0 < d := by rw [← hAq]; exact Nat.card_pos
        exact Nat.eq_of_mul_eq_mul_left hd_pos (by rw [h1, ← mul_assoc, h3, h2])
      exact Nat.eq_of_mul_eq_mul_left hzd_pos (hm.symm.trans hhd)
    have hHC : Nat.card (H ⧸ (A ⊓ B : Subgroup H)) = z := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (A ⊓ B : Subgroup H)
      rw [hHcard, hCcard] at hm
      have hz_h : z ∣ 729 := dvd_trans hz_dvd (Nat.gcd_dvd_left _ _)
      have hcz_pos : 0 < 729 / z := Nat.div_pos (Nat.le_of_dvd (by omega) hz_h) (by
        by_contra hz0; have h0 : z = 0 := by omega
        rw [h0] at hz_h; exact absurd hz_h (by decide))
      exact Nat.eq_of_mul_eq_mul_right hcz_pos (hm.symm.trans (Nat.mul_div_cancel' hz_h).symm)
    have hrows := rows_263169 solvableSieveModel d e z (classNum H) (classNum A) (classNum B)
      (classNum (A ⊓ B : Subgroup H)) hde hd_dvd he_dvd hdz hez hz_dvd
      (by change SolvableValid (729 / z) _; rw [← hCcard]; exact solvableValid_of_group)
      (by change SolvableValidLift (729 / d) (z / d) _ _
          have hl := solvableValidLift_of_group (H := A) ((A ⊓ B).subgroupOf A)
          rwa [hAcard, hACq, classNum_congr hC_eq_A] at hl)
      (by change SolvableValidLift (729 / e) (z / e) _ _
          have hl := solvableValidLift_of_group (H := B) ((A ⊓ B).subgroupOf B)
          rwa [hBcard, hBCq, classNum_congr hC_eq_B] at hl)
      (by change SolvableValidLift 729 d _ _
          have hl := solvableValidLift_of_group (H := H) A; rwa [hHcard, hAq] at hl)
      (by change SolvableValidLift 729 e _ _
          have hl := solvableValidLift_of_group (H := H) B; rwa [hHcard, hBq] at hl)
      hkeq
    have hd3 : d = 3 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrows
      rcases hrows with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
    have he9 : e = 9 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrows
      rcases hrows with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> rfl
    have hrow5 : (z, classNum H, classNum A, classNum B, classNum (A ⊓ B : Subgroup H)) ∈
        [(9, 73, 51, 17, 17), (27, 73, 99, 17, 27), (27, 233, 99, 33, 11),
         (27, 41, 83, 81, 27), (27, 41, 99, 33, 27),
         (27, 137, 67, 81, 27), (27, 137, 83, 33, 27)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hrows ⊢
      rcases hrows with ⟨_, _, h1, h2, h3, h4, h5⟩ | ⟨_, _, h1, h2, h3, h4, h5⟩ |
        ⟨_, _, h1, h2, h3, h4, h5⟩ | ⟨_, _, h1, h2, h3, h4, h5⟩ |
        ⟨_, _, h1, h2, h3, h4, h5⟩ | ⟨_, _, h1, h2, h3, h4, h5⟩ |
        ⟨_, _, h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, h2, h3, h4, h5⟩
      · exact Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4, h5⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, h4, h5⟩)))))
    exact exclude_order_263169_of_rows A B hHcard (hAq.trans hd3) hBcyc (hBq.trans he9) hHC hrow5

/-- §5.2 Unconditional exclusion of order `263655 = 3^5 * 5 * 7 * 31` (`k = 1511`). -/
theorem exclude_order_263655 (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hcard : Nat.card G = 263655) (hk : classNum G = 1511) : False := by
  have hp7 : Nat.Prime 7 := by decide
  have hp31 : Nat.Prime 31 := by decide
  have hno7 : ∀ q, ¬ HasArrow (Nat.card G) (classNum G) 7 q := by
    intro q hq
    rw [hcard, hk] at hq
    have ⟨_, hqp, _, hqd, hne, _⟩ := hq
    have hq_cases : q = 3 ∨ q = 5 ∨ q = 31 := by
      have hfac : q ∣ 3 ^ 5 * (5 * (7 * 31)) := by simpa using hqd
      rcases hqp.dvd_mul.mp hfac with h3 | hrest
      · left; exact ((Nat.dvd_prime (by decide)).mp (hqp.dvd_of_dvd_pow h3)).resolve_left hqp.ne_one
      · rcases hqp.dvd_mul.mp hrest with h5 | hrest2
        · right; left; exact ((Nat.dvd_prime (by decide)).mp h5).resolve_left hqp.ne_one
        · rcases hqp.dvd_mul.mp hrest2 with h7 | h31
          · exact absurd (((Nat.dvd_prime hp7).mp h7).resolve_left hqp.ne_one) hne.symm
          · right; right; exact ((Nat.dvd_prime hp31).mp h31).resolve_left hqp.ne_one
    rcases hq_cases with rfl | rfl | rfl
    · exact not_hasArrow_of_bool_false (by decide) hq
    · exact not_hasArrow_of_bool_false (by decide) hq
    · exact not_hasArrow_of_bool_false (by decide) hq
  have hno31 : ∀ q, ¬ HasArrow (Nat.card G) (classNum G) 31 q := by
    intro q hq
    rw [hcard, hk] at hq
    have ⟨_, hqp, _, hqd, hne, _⟩ := hq
    have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 := by
      have hfac : q ∣ 3 ^ 5 * (5 * (7 * 31)) := by simpa using hqd
      rcases hqp.dvd_mul.mp hfac with h3 | hrest
      · left; exact ((Nat.dvd_prime (by decide)).mp (hqp.dvd_of_dvd_pow h3)).resolve_left hqp.ne_one
      · rcases hqp.dvd_mul.mp hrest with h5 | hrest2
        · right; left; exact ((Nat.dvd_prime (by decide)).mp h5).resolve_left hqp.ne_one
        · rcases hqp.dvd_mul.mp hrest2 with h7 | h31
          · right; right; exact ((Nat.dvd_prime hp7).mp h7).resolve_left hqp.ne_one
          · exact absurd (((Nat.dvd_prime hp31).mp h31).resolve_left hqp.ne_one) hne.symm
    rcases hq_cases with rfl | rfl | rfl
    · exact not_hasArrow_of_bool_false (by decide) hq
    · exact not_hasArrow_of_bool_false (by decide) hq
    · exact not_hasArrow_of_bool_false (by decide) hq
  obtain ⟨H, A, B, _, _, hHcard, hd_dvd, he_dvd, hdz, hez, hz_dvd,
    _, _, _, _, _, hBCq, hVc, hLa, hLb, hLwa, hLwb, hkeq⟩ :=
    double_prime_sylow_setup (G := G) 7 31 1215 hp7 hp31 (by decide) (by rw [hcard]) (by decide) (by decide)
      hno7 hno31
  rw [hk] at hkeq
  have hrow := rows_263655 solvableSieveModel _ _ _ (classNum H) (classNum A) (classNum B)
    (classNum (A ⊓ B : Subgroup H)) hd_dvd he_dvd hdz hez hz_dvd hVc hLa hLb hLwa hLwb hkeq
  simp only [Prod.mk.injEq] at hrow
  rcases hrow with ⟨_, he3, hz9, _, _, hkB, hkC⟩
  have hBC3 : Nat.card (B ⧸ (A ⊓ B).subgroupOf B) = 3 := by rw [hBCq, hz9, he3]
  exact exclude_order_263655_of_row B (A ⊓ B) inf_le_right hHcard hz9 hBC3 hkB hkC

/-- §5.2 Unconditional exclusion of order `269325 = 3^4 * 5^2 * 7 * 19` (`k = 7181`). -/
theorem exclude_order_269325 (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hcard : Nat.card G = 269325) (hk : classNum G = 7181) : False := by
  have hp7 : Nat.Prime 7 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hno7 : ∀ q, ¬ HasArrow (Nat.card G) (classNum G) 7 q := by
    intro q hq
    rw [hcard, hk] at hq
    have ⟨_, hqp, _, hqd, hne, _⟩ := hq
    have hq_cases : q = 3 ∨ q = 5 ∨ q = 19 := by
      have hfac : q ∣ 3 ^ 4 * (5 ^ 2 * (7 * 19)) := by simpa using hqd
      rcases hqp.dvd_mul.mp hfac with h3 | hrest
      · left; exact ((Nat.dvd_prime (by decide)).mp (hqp.dvd_of_dvd_pow h3)).resolve_left hqp.ne_one
      · rcases hqp.dvd_mul.mp hrest with h5 | hrest2
        · right; left; exact ((Nat.dvd_prime (by decide)).mp (hqp.dvd_of_dvd_pow h5)).resolve_left hqp.ne_one
        · rcases hqp.dvd_mul.mp hrest2 with h7 | h19
          · exact absurd (((Nat.dvd_prime hp7).mp h7).resolve_left hqp.ne_one) hne.symm
          · right; right; exact ((Nat.dvd_prime hp19).mp h19).resolve_left hqp.ne_one
    rcases hq_cases with rfl | rfl | rfl
    · exact not_hasArrow_of_bool_false (by decide) hq
    · exact not_hasArrow_of_bool_false (by decide) hq
    · exact not_hasArrow_of_bool_false (by decide) hq
  have hno19 : ∀ q, ¬ HasArrow (Nat.card G) (classNum G) 19 q := by
    intro q hq
    rw [hcard, hk] at hq
    have ⟨_, hqp, _, hqd, hne, _⟩ := hq
    have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 := by
      have hfac : q ∣ 3 ^ 4 * (5 ^ 2 * (7 * 19)) := by simpa using hqd
      rcases hqp.dvd_mul.mp hfac with h3 | hrest
      · left; exact ((Nat.dvd_prime (by decide)).mp (hqp.dvd_of_dvd_pow h3)).resolve_left hqp.ne_one
      · rcases hqp.dvd_mul.mp hrest with h5 | hrest2
        · right; left; exact ((Nat.dvd_prime (by decide)).mp (hqp.dvd_of_dvd_pow h5)).resolve_left hqp.ne_one
        · rcases hqp.dvd_mul.mp hrest2 with h7 | h19
          · right; right; exact ((Nat.dvd_prime hp7).mp h7).resolve_left hqp.ne_one
          · exact absurd (((Nat.dvd_prime hp19).mp h19).resolve_left hqp.ne_one) hne.symm
    rcases hq_cases with rfl | rfl | rfl
    · exact not_hasArrow_of_bool_false (by decide) hq
    · exact not_hasArrow_of_bool_false (by decide) hq
    · exact not_hasArrow_of_bool_false (by decide) hq
  obtain ⟨H, A, B, _, _, hHcard, hd_dvd, he_dvd, hdz, hez, hz_dvd,
    _, _, _, _, _, _, hVc, hLa, hLb, hLwa, hLwb, hkeq⟩ :=
    double_prime_sylow_setup (G := G) 7 19 2025 hp7 hp19 (by decide) (by rw [hcard]) (by decide) (by decide)
      hno7 hno19
  rw [hk] at hkeq
  have hrow := rows_269325 solvableSieveModel _ _ _ (classNum H) (classNum A) (classNum B)
    (classNum (A ⊓ B : Subgroup H)) hd_dvd he_dvd hdz hez hz_dvd hVc hLa hLb hLwa hLwb hkeq
  simp only [Prod.mk.injEq] at hrow
  rcases hrow with ⟨hd3, he3, hz9, hkH, hkA, hkB, hkC⟩
  exact exclude_order_269325_of_row A B hHcard hd3 he3 hz9 hkH hkA hkB hkC

/-- §5.3 Unconditional exclusion of order `266625 = 3^3 * 5^3 * 79` (`k = 4481`). -/
theorem exclude_order_266625 (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hcard : Nat.card G = 266625) (hk : classNum G = 4481) : False := by
  have hp79 : Nat.Prime 79 := by decide
  have : Fact (Nat.Prime 79) := ⟨hp79⟩
  obtain P : Sylow 79 G := Classical.arbitrary ..
  have hPnorm : (P : Subgroup G).Normal := by
    by_contra hnn
    obtain ⟨q, hq⟩ := arrow_of_not_normal_sylow hp79 P hnn (le_refl (classNum G))
    rw [hcard, hk] at hq
    have ⟨_, hqp, _, hqd, hne, _⟩ := hq
    have hq_cases : q = 3 ∨ q = 5 := by
      have hfac : q ∣ 3 ^ 3 * (5 ^ 3 * 79) := by simpa using hqd
      rcases hqp.dvd_mul.mp hfac with h3 | hrest
      · left; exact ((Nat.dvd_prime (by decide)).mp (hqp.dvd_of_dvd_pow h3)).resolve_left hqp.ne_one
      · rcases hqp.dvd_mul.mp hrest with h5 | h79
        · right; exact ((Nat.dvd_prime (by decide)).mp (hqp.dvd_of_dvd_pow h5)).resolve_left hqp.ne_one
        · exact absurd (((Nat.dvd_prime hp79).mp h79).resolve_left hqp.ne_one) hne.symm
    rcases hq_cases with rfl | rfl
    · exact not_hasArrow_of_bool_false (by decide) hq
    · exact not_hasArrow_of_bool_false (by decide) hq
  have hPcard : Nat.card (P : Subgroup G) = 79 := by
    rw [P.card_eq_multiplicity, hcard]
    have : (266625 : ℕ).factorization 79 = 1 := by
      have heq : (266625 : ℕ) = 79 * (3 ^ 3 * 5 ^ 3) := by norm_num
      rw [heq, Nat.factorization_mul (by positivity) (by positivity)]
      have hnd : ¬ 79 ∣ 3 ^ 3 * 5 ^ 3 := by decide
      simp only [Finsupp.add_apply, hp79.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    rw [this, pow_one]
  have hPidx : (P : Subgroup G).index = 3375 := by
    have hm := Subgroup.card_mul_index (P : Subgroup G)
    rw [hPcard, hcard] at hm; omega
  have hcop : Nat.Coprime (Nat.card (P : Subgroup G)) (P : Subgroup G).index := by
    rw [hPcard, hPidx]; decide
  obtain ⟨H, _, hHcard, hcases⟩ :=
    normal_sylow_p_or_p2_dichotomy (by rw [hcard]; exact ⟨133312, rfl⟩) hp79 (P : Subgroup G) hcop
      (Or.inl hPcard)
  rw [hPidx, hPcard, hk] at hcases
  rw [hPidx] at hHcard
  rcases hcases with ⟨d, A, _, _, hAq, hd_dvd, hkeq⟩ | ⟨h79sq, _⟩
  · have hAcard : Nat.card A = 3375 / d := by
      have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup A
      rw [hHcard, hAq] at hm
      have hd_pos : 0 < d := by rw [← hAq]; exact Nat.card_pos
      have hd_h : d ∣ 3375 := dvd_trans hd_dvd (Nat.gcd_dvd_left _ _)
      exact Nat.eq_of_mul_eq_mul_left hd_pos (hm.symm.trans (Nat.mul_div_cancel' hd_h).symm)
    have hV : solvableSieveModel.Valid (3375 / d) (classNum A) := by
      change SolvableValid (3375 / d) (classNum A)
      rw [← hAcard]; exact solvableValid_of_group (G := A)
    have hL : solvableSieveModel.ValidLift 3375 d (classNum A) (classNum H) := by
      change SolvableValidLift 3375 d (classNum A) (classNum H)
      have hl := solvableValidLift_of_group (H := H) A
      rwa [hHcard, hAq] at hl
    have hrow := rows_266625 solvableSieveModel d (classNum H) (classNum A) hd_dvd hV hL hkeq
    simp only [Prod.mk.injEq] at hrow
    exact exclude_order_266625_of_row hHcard hrow.2.1
  · omega

end Kourovka2052
