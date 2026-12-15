module

public import Kourovka2052.Spec
public import Kourovka2052.Section1
public import Kourovka2052.CharTheory
public import Kourovka2052.ClassFormulas
public import Kourovka2052.SieveArith
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SchurZassenhaus

@[expose] public section

/-!
# Bridge from Group Theory to `SieveModel` (`Kourovka2052.SieveBridge`)

Constructs the concrete `solvableSieveModel : SieveModel` from `Section1`, `CharTheory`, and
`ClassFormulas`, and applies `SieveArith.sieve_262144` to show that any finite solvable group of
odd order satisfying `|G| - k(G) = 262144` has order in the 8 residual orders
`[263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475]`.
-/

namespace Kourovka2052

/-- Predicate `Valid t k`: there exists a finite solvable group of order `t` with `k` classes. -/
def SolvableValid (t k : ℕ) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G),
    Group.IsSolvable G ∧ Nat.card G = t ∧ classNum G = k

/-- Predicate `ValidLift h d c w`: there exists a finite solvable group `H` of order `h` with
a normal subgroup `A` such that `H ⧸ A` is cyclic of order `d`, `k(A) = c`, and `k(H) = w`. -/
def SolvableValidLift (h d c w : ℕ) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : Finite H) (A : Subgroup H) (_ : A.Normal),
    Group.IsSolvable H ∧ IsCyclic (H ⧸ A) ∧ Nat.card H = h ∧
    Nat.card (H ⧸ A) = d ∧ classNum A = c ∧ classNum H = w

/-- Wrapper around `Fin n` in `Type 0` with no pre-existing `Mul` instance. -/
structure FinWrap (n : ℕ) where
  val : Fin n

/-- Equivalence between `FinWrap n` and `Fin n`. -/
def finWrapEquiv (n : ℕ) : FinWrap n ≃ Fin n where
  toFun := FinWrap.val
  invFun := FinWrap.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

instance (n : ℕ) : Finite (FinWrap n) := Finite.of_equiv (Fin n) (finWrapEquiv n).symm

/-- Transfer `SolvableValid` across universe-polymorphic finite solvable groups. -/
lemma solvableValid_of_group {G : Type*} [Group G] [Finite G] [Group.IsSolvable G] :
    SolvableValid (Nat.card G) (classNum G) := by
  let _ : Fintype G := Fintype.ofFinite G
  let e : FinWrap (Fintype.card G) ≃ G := (finWrapEquiv _).trans (Fintype.equivFin G).symm
  let _ : Group (FinWrap (Fintype.card G)) := e.group
  let hmul : FinWrap (Fintype.card G) ≃* G :=
    { toEquiv := e
      map_mul' := fun x y => by change e (e.symm (e x * e y)) = e x * e y; simp }
  have hsolv : Group.IsSolvable (FinWrap (Fintype.card G)) :=
    Group.isSolvable_of_surjective (f := hmul.symm.toMonoidHom) hmul.symm.surjective
  refine ⟨FinWrap (Fintype.card G), inferInstance, inferInstance, hsolv, ?_, ?_⟩
  · exact Nat.card_congr hmul.toEquiv
  · exact classNum_congr hmul

/-- Transfer `SolvableValidLift` across universe-polymorphic finite solvable groups. -/
lemma solvableValidLift_of_group {H : Type*} [Group H] [Finite H] [Group.IsSolvable H]
    (A : Subgroup H) [A.Normal] [IsCyclic (H ⧸ A)] :
    SolvableValidLift (Nat.card H) (Nat.card (H ⧸ A)) (classNum A) (classNum H) := by
  let _ : Fintype H := Fintype.ofFinite H
  let e : FinWrap (Fintype.card H) ≃ H := (finWrapEquiv _).trans (Fintype.equivFin H).symm
  let _ : Group (FinWrap (Fintype.card H)) := e.group
  let hmul : FinWrap (Fintype.card H) ≃* H :=
    { toEquiv := e
      map_mul' := fun x y => by change e (e.symm (e x * e y)) = e x * e y; simp }
  have hsolv : Group.IsSolvable (FinWrap (Fintype.card H)) :=
    Group.isSolvable_of_surjective (f := hmul.symm.toMonoidHom) hmul.symm.surjective
  let A' : Subgroup (FinWrap (Fintype.card H)) := A.map hmul.symm.toMonoidHom
  have hA'norm : A'.Normal := Subgroup.Normal.map ‹A.Normal› hmul.symm.toMonoidHom hmul.symm.surjective
  let qEquiv : (H ⧸ A) ≃* (FinWrap (Fintype.card H) ⧸ A') :=
    QuotientGroup.congr A A' hmul.symm rfl
  have hcyc : IsCyclic (FinWrap (Fintype.card H) ⧸ A') :=
    isCyclic_of_surjective qEquiv.toMonoidHom qEquiv.surjective
  let aEquiv : A ≃* A' := hmul.symm.subgroupMap A
  refine ⟨FinWrap (Fintype.card H), inferInstance, inferInstance, A', hA'norm, hsolv, hcyc, ?_, ?_, ?_, ?_⟩
  · exact Nat.card_congr hmul.toEquiv
  · exact (Nat.card_congr qEquiv.toEquiv).symm
  · exact (classNum_congr aEquiv).symm
  · exact classNum_congr hmul

/-- Any finite group of order `p` or `p^2` is commutative. -/
lemma isMulCommutative_of_card_le_prime_sq {P : Type*} [Group P] [Finite P] {p : ℕ}
    (hp : p.Prime) (hP : Nat.card P = p ∨ Nat.card P = p ^ 2) :
    IsMulCommutative P := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hP with h1 | h2
  · have : IsCyclic P := isCyclic_of_prime_card h1
    infer_instance
  · have hpg : IsPGroup p P := IsPGroup.of_card h2
    have : Group.IsNilpotent P := hpg.isNilpotent
    have hZ_ne : Subgroup.center P ≠ ⊥ := by
      have : Nontrivial P := by
        rw [← Finite.one_lt_card_iff_nontrivial, h2]
        nlinarith [hp.two_le]
      exact Group.IsNilpotent.center_ne_bot P
    have hZ_dvd : Nat.card (Subgroup.center P) ∣ p ^ 2 := by
      rw [← h2]; exact Subgroup.card_subgroup_dvd_card _
    have hZ_gt1 : 1 < Nat.card (Subgroup.center P) := by
      by_contra hle
      have h1 : Nat.card (Subgroup.center P) = 1 := by
        have hpos : 0 < Nat.card (Subgroup.center P) := Nat.card_pos
        omega
      exact hZ_ne ((Subgroup.card_eq_one).mp h1)
    have hZ_cases : Nat.card (Subgroup.center P) = p ∨ Nat.card (Subgroup.center P) = p ^ 2 := by
      rw [Nat.dvd_prime_pow hp] at hZ_dvd
      rcases hZ_dvd with ⟨k, hk, hkeq⟩
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · rw [pow_zero] at hkeq; omega
      · left; simpa using hkeq
      · right; exact hkeq
    rcases hZ_cases with hZp | hZp2
    · have hqcard : Nat.card (P ⧸ Subgroup.center P) = p := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center P)
        rw [h2, hZp] at hmul
        have hppos : 0 < p := hp.pos
        nlinarith
      have hcyc : IsCyclic (P ⧸ Subgroup.center P) := isCyclic_of_prime_card hqcard
      have hcomm : ∀ a b : P, a * b = b * a := by
        obtain ⟨g, hg⟩ := hcyc.exists_generator
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
        intro a b
        obtain ⟨m, hm⟩ := hg (QuotientGroup.mk a)
        obtain ⟨n, hn⟩ := hg (QuotientGroup.mk b)
        have ha : (x ^ m)⁻¹ * a ∈ Subgroup.center P := by
          rw [← QuotientGroup.eq, QuotientGroup.mk_zpow]
          exact hm
        have hb : (x ^ n)⁻¹ * b ∈ Subgroup.center P := by
          rw [← QuotientGroup.eq, QuotientGroup.mk_zpow]
          exact hn
        set za := (x ^ m)⁻¹ * a
        set zb := (x ^ n)⁻¹ * b
        have hza : ∀ y : P, y * za = za * y := fun y => (Subgroup.mem_center_iff.mp ha) y
        have hzb : ∀ y : P, y * zb = zb * y := fun y => (Subgroup.mem_center_iff.mp hb) y
        have ha_eq : a = x ^ m * za := by simp [za]
        have hb_eq : b = x ^ n * zb := by simp [zb]
        rw [ha_eq, hb_eq]
        calc x ^ m * za * (x ^ n * zb)
            = x ^ m * (za * x ^ n) * zb := by group
          _ = x ^ m * (x ^ n * za) * zb := by rw [← hza (x ^ n)]
          _ = (x ^ m * x ^ n) * (za * zb) := by group
          _ = (x ^ n * x ^ m) * (zb * za) := by
              rw [← zpow_add, add_comm m n, zpow_add, hzb za]
          _ = x ^ n * (x ^ m * zb) * za := by group
          _ = x ^ n * (zb * x ^ m) * za := by rw [hzb (x ^ m)]
          _ = x ^ n * zb * (x ^ m * za) := by group
      exact ⟨⟨hcomm⟩⟩
    · have htop : Subgroup.center P = ⊤ :=
        Subgroup.eq_top_of_card_eq _ (by rw [hZp2, h2])
      refine ⟨⟨fun a b => ?_⟩⟩
      have hb : b ∈ Subgroup.center P := htop ▸ Subgroup.mem_top b
      exact Subgroup.mem_center_iff.mp hb a

/-- Direct product splitting of two normal subgroups of coprime orders whose orders multiply to `|G|`. -/
lemma mulEquiv_prod_of_normal_coprime {G : Type*} [Group G] [Finite G]
    (N₁ N₂ : Subgroup G) [hN₁ : N₁.Normal] [hN₂ : N₂.Normal]
    (hcop : Nat.Coprime (Nat.card N₁) (Nat.card N₂))
    (hmul : Nat.card N₁ * Nat.card N₂ = Nat.card G) :
    Nonempty ((N₁ × N₂) ≃* G) := by
  have hinf : N₁ ⊓ N₂ = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    intro x ⟨hx1, hx2⟩
    have hd1 : orderOf x ∣ Nat.card N₁ := by
      have : orderOf (⟨x, hx1⟩ : N₁) ∣ Nat.card N₁ := orderOf_dvd_natCard _
      simpa [Subgroup.orderOf_mk] using this
    have hd2 : orderOf x ∣ Nat.card N₂ := by
      have : orderOf (⟨x, hx2⟩ : N₂) ∣ Nat.card N₂ := orderOf_dvd_natCard _
      simpa [Subgroup.orderOf_mk] using this
    have h1 : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop hd1 hd2
    exact orderOf_eq_one_iff.mp h1
  have hcomm : ∀ (a : N₁) (b : N₂), (a : G) * b = (b : G) * a := by
    intro a b
    have h1 : (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ N₁ := by
      have hb : (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ N₁ :=
        hN₁.conj_mem (a : G)⁻¹ (N₁.inv_mem a.2) (b : G)
      simpa [mul_assoc] using N₁.mul_mem a.2 hb
    have h2 : (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ N₂ := by
      have ha : (a : G) * (b : G) * (a : G)⁻¹ ∈ N₂ :=
        hN₂.conj_mem (b : G) b.2 (a : G)
      exact N₂.mul_mem ha (N₂.inv_mem b.2)
    have hbot : (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹ = 1 := by
      have hmem : (a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹ ∈ N₁ ⊓ N₂ := ⟨h1, h2⟩
      rwa [hinf, Subgroup.mem_bot] at hmem
    calc (a : G) * (b : G) = ((a : G) * (b : G) * (a : G)⁻¹ * (b : G)⁻¹) * ((b : G) * (a : G)) := by group
      _ = 1 * ((b : G) * (a : G)) := by rw [hbot]
      _ = (b : G) * (a : G) := one_mul _
  let φ : N₁ × N₂ →* G :=
    { toFun := fun p => (p.1 : G) * (p.2 : G)
      map_one' := by simp
      map_mul' := fun p q => by
        change (p.1 : G) * q.1 * (p.2 * q.2) = (p.1 : G) * p.2 * (q.1 * q.2)
        calc (p.1 : G) * q.1 * (p.2 * q.2)
            = (p.1 : G) * (q.1 * p.2) * q.2 := by group
          _ = (p.1 : G) * (p.2 * q.1) * q.2 := by rw [hcomm q.1 p.2]
          _ = (p.1 : G) * p.2 * (q.1 * q.2) := by group }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro ⟨a, b⟩ h
    change (a : G) * b = 1 at h
    have ha_eq : (a : G) = (b : G)⁻¹ := eq_inv_of_mul_eq_one_left h
    have ha2 : (a : G) ∈ N₂ := ha_eq ▸ N₂.inv_mem b.2
    have habot : (a : G) = 1 := by
      have : (a : G) ∈ N₁ ⊓ N₂ := ⟨a.2, ha2⟩
      rwa [hinf, Subgroup.mem_bot] at this
    have hbbot : (b : G) = 1 := by simpa [habot] using h
    ext <;> simp [habot, hbbot]
  let _ : Fintype (N₁ × N₂) := Fintype.ofFinite _
  let _ : Fintype G := Fintype.ofFinite _
  have hcard : Fintype.card (N₁ × N₂) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_prod, hmul]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, hcard⟩
  exact ⟨MulEquiv.ofBijective φ hbij⟩

/-- Concrete `SieveModel` instantiated by finite solvable groups. -/
def solvableSieveModel : SieveModel where
  Valid := SolvableValid
  ValidLift := SolvableValidLift
  valid_one := by
    rintro k ⟨G, _, _, _, hcard, rfl⟩
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    have hcomm : ∀ a b : G, a * b = b * a := fun a b => Subsingleton.elim _ _
    rw [classNum_eq_card_of_comm hcomm, hcard]
  valid_pos_le := by
    rintro t k hodd ⟨G, _, _, _, hcard, rfl⟩
    have hoddG : Odd (Nat.card G) := hcard ▸ hodd
    have h16 := sixteen_dvd_card_sub_classNum hoddG
    have hle := classNum_le_card G
    refine ⟨classNum_pos G, hcard ▸ hle, odd_classNum_of_odd_card hoddG, ?_⟩
    rw [← hcard]
    rcases h16 with ⟨m, hm⟩
    omega
  valid_nonabelian := by
    rintro t k _ ⟨G, _, _, _, hcard, rfl⟩ hne
    have hnc : ¬ ∀ a b : G, a * b = b * a := by
      intro hc
      exact hne (by rw [classNum_eq_card_of_comm hc, hcard])
    have hb := classNum_le_nonabelian_bound_minFac hnc
    simpa [hcard, nonabelianBound, nonabelianBoundArith] using hb
  valid_nilpotent_mul := by
    rintro a b k hodd hcop ⟨G, _, _, hsolv, hcard, rfl⟩ hno
    have : Group.IsSolvable G := hsolv
    have hallNorm : ∀ (p : ℕ) (_hp : Fact p.Prime) (P : Sylow p G), (↑P : Subgroup G).Normal := by
      intro p hp P
      by_contra hnn
      obtain ⟨q, hq⟩ := arrow_of_not_normal_sylow hp.out P hnn (le_refl (classNum G))
      rw [hcard] at hq
      exact hno p q hq
    have : Group.IsNilpotent G :=
      (Group.isNilpotent_of_finite_tfae (G := G)).out 1 4 rfl rfl |>.mpr hallNorm
    have ha_dvd : a ∣ Nat.card G := hcard ▸ dvd_mul_right a b
    have hb_dvd : b ∣ Nat.card G := hcard ▸ dvd_mul_left b a
    obtain ⟨N₁, hN₁_idx, hN₁_norm⟩ :=
      Group.IsNilpotent.exists_normal_index_eq_of_dvd_card (G := G) hb_dvd
    obtain ⟨N₂, hN₂_idx, hN₂_norm⟩ :=
      Group.IsNilpotent.exists_normal_index_eq_of_dvd_card (G := G) ha_dvd
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => by
      simp [h] at hodd
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => by
      simp [h] at hodd
    have hN₁_card : Nat.card N₁ = a := by
      have hm := Subgroup.card_mul_index N₁
      rw [hN₁_idx, hcard] at hm
      exact Nat.eq_of_mul_eq_mul_right hb_pos hm
    have hN₂_card : Nat.card N₂ = b := by
      have hm := Subgroup.card_mul_index N₂
      rw [hN₂_idx, hcard] at hm
      exact Nat.eq_of_mul_eq_mul_left ha_pos (by linarith)
    obtain ⟨e⟩ := mulEquiv_prod_of_normal_coprime N₁ N₂
      (by rwa [hN₁_card, hN₂_card]) (by rw [hN₁_card, hN₂_card, hcard])
    refine ⟨classNum N₁, classNum N₂, ?_, ?_, ?_⟩
    · rw [← hN₁_card]; exact solvableValid_of_group (G := N₁)
    · rw [← hN₂_card]; exact solvableValid_of_group (G := N₂)
    · rw [← classNum_congr e, classNum_prod]
  valid_lift_one := by
    rintro h c w ⟨H, _, _, A, hAnorm, _, _, _, hq1, rfl, rfl⟩
    have hidx : A.index = 1 := by simpa [Subgroup.index_eq_card] using hq1
    have htop : A = ⊤ := Subgroup.index_eq_one.mp hidx
    let e : A ≃* H := (MulEquiv.subgroupCongr htop).trans Subgroup.topEquiv
    exact (classNum_congr e).symm
  valid_lift_valid := by
    rintro h d c w _ ⟨H, _, _, _, _, hsolv, _, hH, _, _, rfl⟩
    exact ⟨H, inferInstance, inferInstance, hsolv, hH, rfl⟩
  valid_lift_step := by
    rintro h d c w r hodd hr hrd hdh ⟨H, _, _, A, hAnorm, hsolv, hcyc, hH, hq, rfl, rfl⟩
    have : Group.IsSolvable H := hsolv
    have : A.Normal := hAnorm
    have : IsCyclic (H ⧸ A) := hcyc
    have hd_pos : 0 < d := by rw [← hq]; exact Nat.card_pos
    have hr_pos : 0 < r := hr.pos
    have hr_dvd_q : r ∣ Nat.card (H ⧸ A) := hq.symm ▸ hrd
    obtain ⟨Q₀, hQ₀_idx, hQ₀_norm⟩ :=
      Group.IsNilpotent.exists_normal_index_eq_of_dvd_card (G := H ⧸ A) hr_dvd_q
    have hQ₀_card : Nat.card Q₀ = d / r := by
      have hm := Subgroup.card_mul_index Q₀
      rw [hQ₀_idx, hq] at hm
      exact Nat.eq_of_mul_eq_mul_right hr_pos (hm.trans (Nat.div_mul_cancel hrd).symm)
    let Y : Subgroup H := Q₀.comap (QuotientGroup.mk' A)
    have hY_norm : Y.Normal := Subgroup.Normal.comap hQ₀_norm (QuotientGroup.mk' A)
    have hAY : A ≤ Y := by
      intro x hx
      show QuotientGroup.mk' A x ∈ Q₀
      have : QuotientGroup.mk' A x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [this]; exact Q₀.one_mem
    have hY_idx : Nat.card (H ⧸ Y) = r := by
      let ψ : H →* (H ⧸ A) ⧸ Q₀ := (QuotientGroup.mk' Q₀).comp (QuotientGroup.mk' A)
      have hψ_surj : Function.Surjective ψ :=
        (QuotientGroup.mk'_surjective Q₀).comp (QuotientGroup.mk'_surjective A)
      have hψ_ker : ψ.ker = Y := by
        ext x
        simp [ψ, Y, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
      let eQ : (H ⧸ Y) ≃* ((H ⧸ A) ⧸ Q₀) :=
        (QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj)
      rw [Nat.card_congr eQ.toEquiv, ← Subgroup.index_eq_card, hQ₀_idx]
    have hY_card : Nat.card Y = h / r := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup Y
      rw [hH, hY_idx] at hmul
      have hr_dvd_h : r ∣ h := dvd_trans hrd hdh
      have hh_eq : r * (h / r) = h := Nat.mul_div_cancel' hr_dvd_h
      exact Nat.eq_of_mul_eq_mul_left hr_pos (hmul.symm.trans hh_eq.symm)
    have hYA_equiv : (Y ⧸ A.subgroupOf Y) ≃* Q₀ := by
      let φ : Y →* Q₀ :=
        { toFun := fun y => ⟨QuotientGroup.mk' A y.1, y.2⟩
          map_one' := by ext; simp
          map_mul' := fun x y => by ext; simp }
      have hsurj : Function.Surjective φ := by
        rintro ⟨q, hqQ⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨⟨x, hqQ⟩, rfl⟩
      have hker : φ.ker = A.subgroupOf Y := by
        ext ⟨x, hx⟩
        simp [φ, MonoidHom.mem_ker, Subtype.ext_iff, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
    have hYA_cyc : IsCyclic (Y ⧸ A.subgroupOf Y) :=
      isCyclic_of_surjective hYA_equiv.symm.toMonoidHom hYA_equiv.symm.surjective
    have hYA_card : Nat.card (Y ⧸ A.subgroupOf Y) = d / r := by
      rw [Nat.card_congr hYA_equiv.toEquiv, hQ₀_card]
    have hAsg_equiv : (A.subgroupOf Y : Type _) ≃* A :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun x => ⟨⟨x.1, hAY x.2⟩, x.2⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl
        map_mul' := fun _ _ => rfl }
    have hAsg_class : classNum (A.subgroupOf Y) = classNum A := classNum_congr hAsg_equiv
    have hlift_Y : SolvableValidLift (h / r) (d / r) (classNum A) (classNum Y) := by
      have h := solvableValidLift_of_group (H := Y) (A.subgroupOf Y)
      rwa [hY_card, hYA_card, hAsg_class] at h
    obtain ⟨f, _, hfeq, hf1, hfle, hfmod, hfodd, hfcop⟩ := prime_index_classNum Y hr hY_idx
    refine ⟨classNum Y, f, hlift_Y, hfeq, hf1, hfle, hfodd (hH ▸ hodd), hfmod, ?_⟩
    intro hndvd
    rw [← hY_card] at hndvd
    obtain ⟨U, rfl, hUmod, hUdvd⟩ := hfcop hndvd
    refine ⟨Nat.card U, ?_, ?_, ?_⟩
    · rwa [← hY_card]
    · rwa [← hY_card]
    · exact solvableValid_of_group (G := U)
  valid_sylow := by
    rintro t k p hodd ⟨G, _, _, hsolv, hcard, rfl⟩ hp hpt hfact hno
    have : Group.IsSolvable G := hsolv
    have : Fact p.Prime := ⟨hp⟩
    obtain P : Sylow p G := Classical.arbitrary ..
    have hPnorm : (P : Subgroup G).Normal := by
      by_contra hnn
      obtain ⟨q, hq⟩ := arrow_of_not_normal_sylow hp P hnn (le_refl (classNum G))
      rw [hcard] at hq
      exact hno q hq
    have hPcard_fact : Nat.card (P : Subgroup G) = p ^ t.factorization p := by
      rw [P.card_eq_multiplicity, hcard, Nat.factorization_def _ hp]
    have hfact_pos : 1 ≤ t.factorization p := by
      have ht0 : t ≠ 0 := fun h => by simp [h] at hodd
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by
        rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpt, ht0⟩))
    have hPcard_cases : Nat.card (P : Subgroup G) = p ∨ Nat.card (P : Subgroup G) = p ^ 2 := by
      have h12 : t.factorization p = 1 ∨ t.factorization p = 2 := by omega
      rcases h12 with h1 | h2
      · left; simpa [h1] using hPcard_fact
      · right; simpa [h2] using hPcard_fact
    have hPidx : (P : Subgroup G).index = t / p ^ t.factorization p := by
      have hm := Subgroup.card_mul_index (P : Subgroup G)
      rw [hPcard_fact, hcard] at hm
      have hxpos : 0 < p ^ t.factorization p := pow_pos hp.pos _
      have hdvd : p ^ t.factorization p ∣ t := Nat.ordProj_dvd t p
      exact Nat.eq_of_mul_eq_mul_left hxpos (hm.trans (Nat.mul_div_cancel' hdvd).symm)
    have hcop_P : Nat.Coprime (Nat.card (P : Subgroup G)) (P : Subgroup G).index := by
      rw [hPcard_fact, hPidx]
      have ht0 : t ≠ 0 := by rintro rfl; simp at hodd
      exact (Nat.coprime_ordCompl hp ht0).pow_left _
    obtain ⟨H, _, hHcard, hcases⟩ :=
      normal_sylow_p_or_p2_dichotomy (hcard ▸ hodd) hp (P : Subgroup G) hcop_P hPcard_cases
    rw [hPidx] at hHcard hcases
    rw [hPcard_fact] at hcases
    rcases hcases with ⟨d, A, hAnorm, hAcyc, hAq, hd_dvd, hkeq⟩ |
      ⟨hP2, d, e, z, A, B, hAnorm, hBnorm, hde, hd_dvd, he_dvd, hdz, hez, hz_dvd,
       hAcyc, hAq, hBcyc, hBq, hACcyc, hACq, hBCcyc, hBCq, hkeq⟩
    · left
      have : A.Normal := hAnorm
      have : IsCyclic (H ⧸ A) := hAcyc
      have hAcard : Nat.card A = t / p ^ t.factorization p / d := by
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup A
        rw [hHcard, hAq] at hm
        have hd_pos : 0 < d := by rw [← hAq]; exact Nat.card_pos
        have hd_h : d ∣ t / p ^ t.factorization p := dvd_trans hd_dvd (Nat.gcd_dvd_left _ _)
        exact Nat.eq_of_mul_eq_mul_left hd_pos (hm.symm.trans (Nat.mul_div_cancel' hd_h).symm)
      refine ⟨d, classNum H, classNum A, hd_dvd, ?_, ?_, hkeq⟩
      · rw [← hAcard]; exact solvableValid_of_group (G := A)
      · have hl := solvableValidLift_of_group (H := H) A
        rwa [hHcard, hAq] at hl
    · right
      have : A.Normal := hAnorm
      have : B.Normal := hBnorm
      have : IsCyclic (H ⧸ A) := hAcyc
      have : IsCyclic (H ⧸ B) := hBcyc
      have : IsCyclic (A ⧸ (A ⊓ B).subgroupOf A) := hACcyc
      have : IsCyclic (B ⧸ (A ⊓ B).subgroupOf B) := hBCcyc
      have hfact2 : t.factorization p = 2 := by
        exact Nat.pow_right_injective hp.two_le hP2
      have hAcard : Nat.card A = t / p ^ t.factorization p / d := by
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup A
        rw [hHcard, hAq] at hm
        have hd_pos : 0 < d := by rw [← hAq]; exact Nat.card_pos
        have hd_h : d ∣ t / p ^ t.factorization p := dvd_trans hd_dvd (Nat.gcd_dvd_left _ _)
        exact Nat.eq_of_mul_eq_mul_left hd_pos (hm.symm.trans (Nat.mul_div_cancel' hd_h).symm)
      have hBcard : Nat.card B = t / p ^ t.factorization p / e := by
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup B
        rw [hHcard, hBq] at hm
        have he_pos : 0 < e := by rw [← hBq]; exact Nat.card_pos
        have he_h : e ∣ t / p ^ t.factorization p := dvd_trans he_dvd (Nat.gcd_dvd_left _ _)
        exact Nat.eq_of_mul_eq_mul_left he_pos (hm.symm.trans (Nat.mul_div_cancel' he_h).symm)
      have hC_equiv_A : ((A ⊓ B).subgroupOf A : Type _) ≃* (A ⊓ B : Subgroup H) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl
          map_mul' := fun _ _ => rfl }
      have hC_equiv_B : ((A ⊓ B).subgroupOf B : Type _) ≃* (A ⊓ B : Subgroup H) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl
          map_mul' := fun _ _ => rfl }
      have hCcard : Nat.card (A ⊓ B : Subgroup H) = t / p ^ t.factorization p / z := by
        have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup ((A ⊓ B).subgroupOf A)
        rw [hACq, Nat.card_congr hC_equiv_A.toEquiv, hAcard] at hm
        have hpos_q : 0 < Nat.card (A ⧸ (A ⊓ B).subgroupOf A) := Nat.card_pos
        have hz_pos : 0 < z := by
          by_contra hz0
          have hz_eq : z = 0 := by omega
          rw [hz_eq, Nat.zero_div] at hACq
          omega
        have hzd_pos : 0 < z / d :=
          Nat.div_pos (Nat.le_of_dvd hz_pos hdz) (by rw [← hAq]; exact Nat.card_pos)
        have hz_h : z ∣ t / p ^ t.factorization p := dvd_trans hz_dvd (Nat.gcd_dvd_left _ _)
        have hhd : t / p ^ t.factorization p / d = (z / d) * (t / p ^ t.factorization p / z) := by
          have h1 : d * (t / p ^ t.factorization p / d) = t / p ^ t.factorization p :=
            Nat.mul_div_cancel' (dvd_trans hd_dvd (Nat.gcd_dvd_left _ _))
          have h2 : z * (t / p ^ t.factorization p / z) = t / p ^ t.factorization p :=
            Nat.mul_div_cancel' hz_h
          have h3 : d * (z / d) = z := Nat.mul_div_cancel' hdz
          have hd_pos : 0 < d := by rw [← hAq]; exact Nat.card_pos
          exact Nat.eq_of_mul_eq_mul_left hd_pos (by rw [h1, ← mul_assoc, h3, h2])
        exact Nat.eq_of_mul_eq_mul_left hzd_pos (hm.symm.trans hhd)
      refine ⟨hfact2, d, e, z, classNum H, classNum A, classNum B, classNum (A ⊓ B : Subgroup H),
        hde, hd_dvd, he_dvd, hdz, hez, hz_dvd, ?_, ?_, ?_, ?_, ?_, hkeq⟩
      · rw [← hCcard]; exact solvableValid_of_group (G := (A ⊓ B : Subgroup H))
      · have hl := solvableValidLift_of_group (H := A) ((A ⊓ B).subgroupOf A)
        rwa [hAcard, hACq, classNum_congr hC_equiv_A] at hl
      · have hl := solvableValidLift_of_group (H := B) ((A ⊓ B).subgroupOf B)
        rwa [hBcard, hBCq, classNum_congr hC_equiv_B] at hl
      · have hl := solvableValidLift_of_group (H := H) A
        rwa [hHcard, hAq] at hl
      · have hl := solvableValidLift_of_group (H := H) B
        rwa [hHcard, hBq] at hl
  valid_isolated := by
    rintro n k p hodd ⟨G, _, _, hsolv, hcard, rfl⟩ hcop hp hpn hno_out hno_in
    have : Group.IsSolvable G := hsolv
    have : Fact p.Prime := ⟨hp⟩
    obtain P : Sylow p G := Classical.arbitrary ..
    have hPnorm : (P : Subgroup G).Normal := by
      by_contra hnn
      obtain ⟨q, hq⟩ := arrow_of_not_normal_sylow hp P hnn (le_refl (classNum G))
      rw [hcard] at hq
      exact hno_out q hq
    have hPcard : Nat.card (P : Subgroup G) = p ^ n.factorization p := by
      rw [P.card_eq_multiplicity, hcard, Nat.factorization_def _ hp]
    have hP_nonab : ¬ ∀ a b : (P : Subgroup G), a * b = b * a := by
      intro hcomm
      have : IsMulCommutative P := ⟨⟨hcomm⟩⟩
      have hPcent : (P : Subgroup G) ≤ Subgroup.center G := by
        by_contra hnc
        obtain ⟨q, hq⟩ := arrow_of_noncentral_abelian_normal_sylow hp P hnc (le_refl (classNum G))
        rw [hcard] at hq
        exact hno_in q hq
      have hPidx : (P : Subgroup G).index = n / p ^ n.factorization p := by
        have hm := Subgroup.card_mul_index (P : Subgroup G)
        rw [hPcard, hcard] at hm
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _)
          (hm.trans (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm)
      have hcop_P : Nat.Coprime (Nat.card (P : Subgroup G)) (P : Subgroup G).index := by
        rw [hPcard, hPidx]
        have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
        exact (Nat.coprime_ordCompl hp hn0).pow_left _
      obtain ⟨H, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop_P
      have hHnorm : H.Normal := by
        constructor
        intro h hh g
        obtain ⟨⟨⟨x, hxP⟩, ⟨y, hyH⟩⟩, rfl⟩ := hcomp.2 g
        change x * y * h * (x * y)⁻¹ ∈ H
        have hxZ : x ∈ Subgroup.center G := hPcent hxP
        have hconj : x * y * h * (x * y)⁻¹ = y * h * y⁻¹ := by
          have h1 : x * (y * h * y⁻¹) = (y * h * y⁻¹) * x :=
            (Subgroup.mem_center_iff.mp hxZ _).symm
          calc x * y * h * (x * y)⁻¹
              = x * (y * h * y⁻¹) * x⁻¹ := by group
            _ = (y * h * y⁻¹) * x * x⁻¹ := by rw [h1]
            _ = y * h * y⁻¹ := by group
        rw [hconj]
        exact H.mul_mem (H.mul_mem hyH hh) (H.inv_mem hyH)
      have hcomm_le : commutator G ≤ H := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨g₁, g₂, rfl⟩
        obtain ⟨⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩, rfl⟩ := hcomp.2 g₁
        obtain ⟨⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩, rfl⟩ := hcomp.2 g₂
        have hq : QuotientGroup.mk (s := H) ((x₁ * y₁) * (x₂ * y₂) * (x₁ * y₁)⁻¹ * (x₂ * y₂)⁻¹) = 1 := by
          simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
          have hy1 : QuotientGroup.mk (s := H) y₁ = 1 := (QuotientGroup.eq_one_iff y₁).mpr hy₁
          have hy2 : QuotientGroup.mk (s := H) y₂ = 1 := (QuotientGroup.eq_one_iff y₂).mpr hy₂
          rw [hy1, hy2, mul_one, mul_one]
          have hx12 : x₁ * x₂ = x₂ * x₁ := (Subgroup.mem_center_iff.mp (hPcent hx₁) x₂).symm
          rw [← QuotientGroup.mk_mul, hx12, QuotientGroup.mk_mul]
          group
        exact (QuotientGroup.eq_one_iff _).mp (by simpa [commutatorElement_def] using hq)
      have hinf_bot : (P : Subgroup G) ⊓ H = ⊥ := by
        rw [Subgroup.eq_bot_iff_forall]
        intro x ⟨hxP, hxH⟩
        have heq : ((⟨x, hxP⟩ : (P : Subgroup G)), (1 : H)) = ((1 : (P : Subgroup G)), (⟨x, hxH⟩ : H)) :=
          hcomp.1 (by change x * 1 = 1 * x; simp)
        exact congrArg (fun p => (p.1 : G)) heq
      have hdisj : (P : Subgroup G) ⊓ commutator G = ⊥ := by
        rw [eq_bot_iff]
        calc (P : Subgroup G) ⊓ commutator G ≤ (P : Subgroup G) ⊓ H := inf_le_inf_left _ hcomm_le
          _ = ⊥ := hinf_bot
      have hPbot := eq_bot_of_central_disjoint_commutator_of_coprime (P : Subgroup G) hPcent hdisj
        (hcard.symm ▸ hcop)
      have hP1 : Nat.card (P : Subgroup G) = 1 := by rw [hPbot]; exact Nat.card_unique
      rw [hPcard] at hP1
      have hfact_pos : 1 ≤ n.factorization p := by
        have hn0 : n ≠ 0 := fun h => by simp [h] at hodd
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by
          rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩))
      have : 2 ≤ p ^ n.factorization p := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      omega
    have hge3 : 3 ≤ n.factorization p := by
      by_contra hlt
      have hfact_pos : 1 ≤ n.factorization p := by
        have hn0 : n ≠ 0 := fun h => by simp [h] at hodd
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by
          rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩))
      have h12 : n.factorization p = 1 ∨ n.factorization p = 2 := by omega
      have hP12 : Nat.card (P : Subgroup G) = p ∨ Nat.card (P : Subgroup G) = p ^ 2 := by
        rcases h12 with h1 | h2
        · left; simpa [h1] using hPcard
        · right; simpa [h2] using hPcard
      have hPcomm : IsMulCommutative (P : Subgroup G) :=
        isMulCommutative_of_card_le_prime_sq hp hP12
      exact hP_nonab hPcomm.is_comm.comm
    refine ⟨hge3, ?_⟩
    have hP_bound : p ^ 3 * classNum (P : Subgroup G) ≤
        Nat.card (P : Subgroup G) * (p ^ 2 + p - 1) := by
      refine pow_three_mul_classNum_le_of_not_comm hP_nonab hp ?_
      intro q hq hqP
      rw [hPcard] at hqP
      have hqp : q ∣ p := hq.dvd_of_dvd_pow hqP
      have hqe : q = p := (hp.eq_one_or_self_of_dvd _ hqp).resolve_left hq.ne_one
      omega
    have hsec : classNum G * Nat.card (P : Subgroup G) ≤
        classNum (P : Subgroup G) * Nat.card G :=
      classNum_mul_le_of_subgroup (P : Subgroup G)
    have hPpos : 0 < Nat.card (P : Subgroup G) := Nat.card_pos
    have hmul_ineq : p ^ 3 * classNum G * Nat.card (P : Subgroup G) ≤
        n * (p * p + p - 1) * Nat.card (P : Subgroup G) := by
      calc p ^ 3 * classNum G * Nat.card (P : Subgroup G)
          = p ^ 3 * (classNum G * Nat.card (P : Subgroup G)) := by ring
        _ ≤ p ^ 3 * (classNum (P : Subgroup G) * Nat.card G) := Nat.mul_le_mul_left _ hsec
        _ = (p ^ 3 * classNum (P : Subgroup G)) * n := by rw [hcard]; ring
        _ ≤ (Nat.card (P : Subgroup G) * (p ^ 2 + p - 1)) * n := Nat.mul_le_mul_right _ hP_bound
        _ = n * (p * p + p - 1) * Nat.card (P : Subgroup G) := by
            have : p ^ 2 = p * p := sq p
            rw [this]; ring
    have hfinal : p ^ 3 * classNum G ≤ n * (p * p + p - 1) :=
      Nat.le_of_mul_le_mul_right hmul_ineq hPpos
    unfold nonabelianBoundArith
    exact (Nat.le_div_iff_mul_le (pow_pos hp.pos 3)).mpr (by rw [mul_comm]; exact hfinal)

/-- Main sieve corollary for concrete finite solvable groups: any finite solvable group of odd
order with `|G| = k(G) + 262144` has order in the 8 residual orders. -/
theorem order_mem_eight_residuals_of_solvable
    (G : Type) [Group G] [Finite G] [Group.IsSolvable G]
    (hodd : Odd (Nat.card G)) (hdiff : Nat.card G = classNum G + 262144) :
    Nat.card G ∈ ([263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475] : List ℕ) := by
  have h48 : ¬ (3 ∣ Nat.card G) → 48 ∣ Nat.card G - classNum G :=
    fortyeight_dvd_card_sub_classNum hodd
  obtain ⟨_, hgt, hle, _, hmod6, hcop⟩ := diff_262144_bounds hodd hdiff h48
  have hk : classNum G = Nat.card G - 262144 := by omega
  have hcop' : Nat.Coprime (Nat.card G) (Nat.card G - 262144) := hk ▸ hcop
  have hv : solvableSieveModel.Valid (Nat.card G) (Nat.card G - 262144) := by
    change SolvableValid (Nat.card G) (Nat.card G - 262144)
    exact ⟨G, inferInstance, inferInstance, inferInstance, rfl, hk⟩
  exact sieve_262144 solvableSieveModel (Nat.card G) hgt hle hmod6 hcop' hv

end Kourovka2052
