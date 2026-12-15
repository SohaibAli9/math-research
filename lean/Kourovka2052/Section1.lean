module

public import Kourovka2052.Spec
public import Mathlib.GroupTheory.CommutingProbability
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

@[expose] public section

/-!
# Section 1: General restrictions on conjugacy class numbers

Formalizes Section 1 and the `p^3` class-number observation from Section 5.3 of the disproof
of Kourovka Notebook Problem 20.52:

1. Burnside / commuting pairs identity `commPairs G = |G| * k(G)`
2. Basic bounds `0 < k(G) ≤ |G|` and characterization of `k(G) = |G|`
3. Product multiplicativity `k(G × H) = k(G) * k(H)`
4. Commuting probability monotonicity under quotients, subgroups, and sections
5. Non-abelian upper bound `k(G) ≤ nonabelianBound |G| p`
6. Central subgroups disjoint from the commutator subgroup divide `k(G)`
7. Oddness of `k(G)` for odd-order groups
8. Class number of groups of order `p^3`
9. Bounds for odd-order groups with `|G| = k(G) + 262144`
-/

namespace Kourovka2052

/-! ### 1. Commuting pairs and basic properties of `classNum` -/

/-- Burnside's lemma on the conjugation action: the number of ordered commuting pairs
equals `|G| * k(G)`. -/
theorem commPairs_eq_mul_classNum (G : Type*) [Group G] :
    commPairs G = Nat.card G * classNum G := by
  unfold commPairs classNum
  rw [mul_comm]
  exact card_comm_eq_card_conjClasses_mul_card G

/-- Every finite group has at least one conjugacy class. -/
theorem classNum_pos (G : Type*) [Group G] [Finite G] :
    0 < classNum G := by
  unfold classNum
  exact Nat.card_pos

/-- The number of conjugacy classes of a finite group is at most its order. -/
theorem classNum_le_card (G : Type*) [Group G] [Finite G] :
    classNum G ≤ Nat.card G := by
  unfold classNum
  exact Nat.card_le_card_of_surjective ConjClasses.mk ConjClasses.mk_surjective

/-- A commutative group has as many conjugacy classes as elements. -/
theorem classNum_eq_card_of_comm {G : Type*} [Group G]
    (hcomm : ∀ a b : G, a * b = b * a) :
    classNum G = Nat.card G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  exact Nat.card_congr (ConjClasses.mkEquiv (α := G)).symm

/-- `CommGroup` variant of `classNum_eq_card_of_comm`. -/
theorem classNum_eq_card_of_commGroup (G : Type*) [CommGroup G] :
    classNum G = Nat.card G :=
  classNum_eq_card_of_comm mul_comm

/-- A finite group has `k(G) = |G|` if and only if it is abelian. -/
theorem classNum_eq_card_iff (G : Type*) [Group G] [Finite G] :
    classNum G = Nat.card G ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h
    have hprob : commProb G = 1 := by
      rw [commProb_def', show Nat.card (ConjClasses G) = Nat.card G from h]
      exact div_self (Nat.cast_ne_zero.mpr Finite.card_pos.ne')
    have hcomm : IsMulCommutative G := commProb_eq_one_iff.mp hprob
    exact fun a b => hcomm.is_comm.comm a b
  · exact classNum_eq_card_of_comm

/-! ### 2. Multiplicativity on direct products -/

/-- Equivalence between conjugacy classes of a product and products of conjugacy classes. -/
def conjClassesProdEquiv (G H : Type*) [Group G] [Group H] :
    ConjClasses (G × H) ≃ ConjClasses G × ConjClasses H where
  toFun c := (ConjClasses.map (MonoidHom.fst G H) c, ConjClasses.map (MonoidHom.snd G H) c)
  invFun p :=
    Quotient.liftOn₂ p.1 p.2 (fun g h => ConjClasses.mk (g, h)) fun g₁ h₁ g₂ h₂ hg hh => by
      apply ConjClasses.mk_eq_mk_iff_isConj.mpr
      have hg' : IsConj g₁ g₂ := hg
      have hh' : IsConj h₁ h₂ := hh
      rw [isConj_iff] at hg' hh' ⊢
      obtain ⟨u, rfl⟩ := hg'
      obtain ⟨v, rfl⟩ := hh'
      exact ⟨(u, v), by simp⟩
  left_inv c := by
    refine Quotient.inductionOn c fun ⟨g, h⟩ => ?_
    rfl
  right_inv := by
    rintro ⟨c₁, c₂⟩
    refine Quotient.inductionOn₂ c₁ c₂ fun g h => ?_
    rfl

/-- The class number is multiplicative on direct products. -/
theorem classNum_prod (G H : Type*) [Group G] [Group H] :
    classNum (G × H) = classNum G * classNum H := by
  unfold classNum
  rw [Nat.card_congr (conjClassesProdEquiv G H), Nat.card_prod]

/-! ### 3. Commuting probability monotonicity for quotients, subgroups, and sections -/

/-- Passing to a quotient cannot decrease the commuting probability:
for surjective `f : G →* Q`, `k(G) * |Q| ≤ k(Q) * |G|`. -/
theorem classNum_mul_le_of_surjective {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]
    (f : G →* Q) (hf : Function.Surjective f) :
    classNum G * Nat.card Q ≤ classNum Q * Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite Q
  have hcard_G : Nat.card G = Nat.card Q * Nat.card f.ker := by
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
    rw [← heq, mul_comm]
    exact (f.ker.card_mul_index).symm
  let φ : { p : G × G // p.1 * p.2 = p.2 * p.1 } → { q : Q × Q // q.1 * q.2 = q.2 * q.1 } :=
    fun p => ⟨(f p.1.1, f p.1.2), by rw [← map_mul, p.2, map_mul]⟩
  have hfiber_single : ∀ q : Q, Nat.card { x : G // f x = q } = Nat.card f.ker := by
    intro q
    obtain ⟨x₀, rfl⟩ := hf q
    refine Nat.card_congr
      ⟨fun x => ⟨x₀⁻¹ * x.1, by simp [MonoidHom.mem_ker, x.2]⟩,
       fun k => ⟨x₀ * k.1, by simp [MonoidHom.mem_ker.mp k.2]⟩,
       fun x => by ext; simp,
       fun k => by ext; simp⟩
  have hcomm_le : commPairs G ≤ commPairs Q * (Nat.card f.ker) ^ 2 := by
    unfold commPairs
    simp only [Nat.card_eq_fintype_card]
    have hfib : Fintype.card { p : G × G // p.1 * p.2 = p.2 * p.1 } =
        ∑ q : { q : Q × Q // q.1 * q.2 = q.2 * q.1 },
          (Finset.univ.filter (fun p => φ p = q)).card := by
      simpa only [Finset.card_univ] using
        Finset.card_eq_sum_card_fiberwise (f := φ) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    calc
      ∑ q : { q : Q × Q // q.1 * q.2 = q.2 * q.1 },
          (Finset.univ.filter (fun p => φ p = q)).card
        ≤ ∑ _q : { q : Q × Q // q.1 * q.2 = q.2 * q.1 }, (Fintype.card f.ker) ^ 2 := by
          refine Finset.sum_le_sum fun q _ => ?_
          let ι : { p : { p : G × G // p.1 * p.2 = p.2 * p.1 } // φ p = q } →
              { x : G // f x = q.1.1 } × { y : G // f y = q.1.2 } :=
            fun p =>
              (⟨p.1.1.1, congrArg (fun r => r.1.1) p.2⟩,
               ⟨p.1.1.2, congrArg (fun r => r.1.2) p.2⟩)
          have hι : Function.Injective ι := by
            intro a b hab
            apply Subtype.ext
            apply Subtype.ext
            apply Prod.ext
            · exact congrArg (fun r => r.1.1) hab
            · exact congrArg (fun r => r.2.1) hab
          have hcard_le : Fintype.card { p // φ p = q } ≤
              Fintype.card ({ x : G // f x = q.1.1 } × { y : G // f y = q.1.2 }) :=
            Fintype.card_le_of_injective ι hι
          rw [Fintype.card_subtype] at hcard_le
          rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
            hfiber_single q.1.1, hfiber_single q.1.2, Nat.card_eq_fintype_card, ← sq] at hcard_le
          exact hcard_le
      _ = Fintype.card { q : Q × Q // q.1 * q.2 = q.2 * q.1 } * (Fintype.card f.ker) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hmul :
      Nat.card G * Nat.card Q * (classNum G * Nat.card Q) ≤
      Nat.card G * Nat.card Q * (classNum Q * Nat.card G) := by
    calc
      Nat.card G * Nat.card Q * (classNum G * Nat.card Q)
        = (Nat.card G * classNum G) * (Nat.card Q) ^ 2 := by ring
      _ = commPairs G * (Nat.card Q) ^ 2 := by rw [commPairs_eq_mul_classNum]
      _ ≤ commPairs Q * (Nat.card f.ker) ^ 2 * (Nat.card Q) ^ 2 :=
          Nat.mul_le_mul_right _ hcomm_le
      _ = (Nat.card Q * classNum Q) * (Nat.card Q * Nat.card f.ker) ^ 2 := by
          rw [commPairs_eq_mul_classNum]; ring
      _ = (Nat.card Q * classNum Q) * (Nat.card G) ^ 2 := by rw [← hcard_G]
      _ = Nat.card G * Nat.card Q * (classNum Q * Nat.card G) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos Nat.card_pos Nat.card_pos)

/-- Helper: for any subgroup `H ≤ G` and any `x : G`, the centralizer of `x` in `G` has size at
most `[G : H]` times the number of elements of `H` commuting with `x`. -/
lemma card_commute_le_index_mul_card_commute_subgroup {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (x : G) :
    Nat.card { g : G // x * g = g * x } ≤
      H.index * Nat.card { y : H // x * (y : G) = (y : G) * x } := by
  let K : Subgroup G := Subgroup.centralizer {x}
  have heqK : Nat.card { g : G // x * g = g * x } = Nat.card K := by
    refine Nat.card_congr
      ⟨fun g => ⟨g.1, Subgroup.mem_centralizer_iff.mpr (by rintro y rfl; exact g.2)⟩,
       fun g => ⟨g.1, Subgroup.mem_centralizer_iff.mp g.2 x rfl⟩,
       fun _ => rfl, fun _ => rfl⟩
  have heqHK : Nat.card { y : H // x * (y : G) = (y : G) * x } = Nat.card (H.subgroupOf K) := by
    refine Nat.card_congr
      ⟨fun y => ⟨⟨y.1.1, Subgroup.mem_centralizer_iff.mpr (by rintro z rfl; exact y.2)⟩, y.1.2⟩,
       fun y => ⟨⟨y.1.1, y.2⟩, Subgroup.mem_centralizer_iff.mp y.1.2 x rfl⟩,
       fun _ => rfl, fun _ => rfl⟩
  rw [heqK, heqHK]
  have hlag : Nat.card (H.subgroupOf K) * (H.subgroupOf K).index = Nat.card K :=
    (H.subgroupOf K).card_mul_index
  have hidx : (H.subgroupOf K).index ≤ H.index := by
    change H.relIndex K ≤ H.index
    have hne : H.relIndex ⊤ ≠ 0 := by
      rw [H.relIndex_top_right]
      exact H.index_ne_zero_of_finite
    exact H.relIndex_top_right ▸ H.relIndex_le_of_le_right le_top hne
  rw [← hlag, mul_comm]
  exact Nat.mul_le_mul_right _ hidx

/-- Passing to a subgroup cannot decrease the commuting probability:
for `H : Subgroup G`, `k(G) * |H| ≤ k(H) * |G|`. -/
theorem classNum_mul_le_of_subgroup {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    classNum G * Nat.card H ≤ classNum H * Nat.card G := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite H
  have hsumG : commPairs G = ∑ x : G, Nat.card { g : G // x * g = g * x } := by
    unfold commPairs
    simp only [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b : G => a * b = b * a))
  have hsumH : commPairs H = ∑ y : H, Nat.card { z : H // (y : G) * (z : G) = (z : G) * (y : G) } := by
    unfold commPairs
    simp only [Nat.card_eq_fintype_card]
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr ?_
    refine (Equiv.subtypeProdEquivSigmaSubtype (fun a b : H => a * b = b * a)).trans ?_
    refine Equiv.sigmaCongrRight fun y => Equiv.subtypeEquivRight fun z => ?_
    exact Subtype.ext_iff
  have hdouble :
      ∑ x : G, Nat.card { y : H // x * (y : G) = (y : G) * x } =
      ∑ y : H, Nat.card { x : G // (y : G) * x = x * (y : G) } := by
    simp only [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
    refine Fintype.card_congr
      ⟨fun ⟨x, ⟨y, hxy⟩⟩ => ⟨y, ⟨x, hxy.symm⟩⟩,
       fun ⟨y, ⟨x, hyx⟩⟩ => ⟨x, ⟨y, hyx.symm⟩⟩,
       fun ⟨_, ⟨_, _⟩⟩ => rfl,
       fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
  have hcomm_le : commPairs G ≤ H.index ^ 2 * commPairs H := by
    calc
      commPairs G
        = ∑ x : G, Nat.card { g : G // x * g = g * x } := hsumG
      _ ≤ ∑ x : G, H.index * Nat.card { y : H // x * (y : G) = (y : G) * x } :=
          Finset.sum_le_sum fun x _ => card_commute_le_index_mul_card_commute_subgroup H x
      _ = H.index * ∑ x : G, Nat.card { y : H // x * (y : G) = (y : G) * x } :=
          (Finset.mul_sum ..).symm
      _ = H.index * ∑ y : H, Nat.card { x : G // (y : G) * x = x * (y : G) } := by
          rw [hdouble]
      _ ≤ H.index * ∑ y : H,
            H.index * Nat.card { z : H // (y : G) * (z : G) = (z : G) * (y : G) } :=
          Nat.mul_le_mul_left _ <| Finset.sum_le_sum fun y _ =>
            card_commute_le_index_mul_card_commute_subgroup H (y : G)
      _ = H.index * (H.index * commPairs H) := by
          rw [← Finset.mul_sum, ← hsumH]
      _ = H.index ^ 2 * commPairs H := by ring
  have hmul :
      Nat.card G * Nat.card H * (classNum G * Nat.card H) ≤
      Nat.card G * Nat.card H * (classNum H * Nat.card G) := by
    calc
      Nat.card G * Nat.card H * (classNum G * Nat.card H)
        = (Nat.card G * classNum G) * (Nat.card H) ^ 2 := by ring
      _ = commPairs G * (Nat.card H) ^ 2 := by rw [commPairs_eq_mul_classNum]
      _ ≤ (H.index ^ 2 * commPairs H) * (Nat.card H) ^ 2 :=
          Nat.mul_le_mul_right _ hcomm_le
      _ = (Nat.card H * H.index) ^ 2 * (Nat.card H * classNum H) := by
          rw [commPairs_eq_mul_classNum]; ring
      _ = (Nat.card G) ^ 2 * (Nat.card H * classNum H) := by rw [H.card_mul_index]
      _ = Nat.card G * Nat.card H * (classNum H * Nat.card G) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.mul_pos Nat.card_pos Nat.card_pos)

/-- Section monotonicity of commuting probability: if `Q` is a quotient of a subgroup `H ≤ G`,
then `k(G) * |Q| ≤ k(Q) * |G|`. -/
theorem section_commProb_mono {G Q : Type*} [Group G] [Group Q] [Finite G] [Finite Q]
    (H : Subgroup G) (f : H →* Q) (hf : Function.Surjective f) :
    classNum G * Nat.card Q ≤ classNum Q * Nat.card G := by
  have h1 := classNum_mul_le_of_subgroup H
  have h2 := classNum_mul_le_of_surjective f hf
  have hmul :
      Nat.card H * (classNum G * Nat.card Q) ≤
      Nat.card H * (classNum Q * Nat.card G) := by
    calc
      Nat.card H * (classNum G * Nat.card Q)
        = (classNum G * Nat.card H) * Nat.card Q := by ring
      _ ≤ (classNum H * Nat.card G) * Nat.card Q := Nat.mul_le_mul_right _ h1
      _ = (classNum H * Nat.card Q) * Nat.card G := by ring
      _ ≤ (classNum Q * Nat.card H) * Nat.card G := Nat.mul_le_mul_right _ h2
      _ = Nat.card H * (classNum Q * Nat.card G) := by ring
  exact Nat.le_of_mul_le_mul_left hmul Nat.card_pos

/-! ### 4. Non-abelian upper bound on `classNum` -/

/-- Upper bound `⌊t * (p² + p - 1) / p³⌋` on the class number of a non-abelian group of order `t`
whose least prime divisor is at least `p`. -/
def nonabelianBound (t p : ℕ) : ℕ :=
  t * (p * p + p - 1) / p ^ 3

/-- The cardinality of a conjugacy class equals the index of the centralizer of any representative,
and therefore divides `|G|`. -/
lemma card_conjClass_carrier_eq_centralizer_index {G : Type*} [Group G] [Finite G] (g : G) :
    Nat.card (ConjClasses.mk g).carrier = (Subgroup.centralizer {g}).index := by
  have hcarrier : (ConjClasses.mk g).carrier = MulAction.orbit (ConjAct G) g := by
    ext x
    rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨ConjAct.toConjAct c, rfl⟩
    · rintro ⟨c, rfl⟩
      exact ⟨ConjAct.ofConjAct c, rfl⟩
  rw [hcarrier]
  have horb := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) g)
  rw [horb]
  let φ : ConjAct G →* G :=
    { toFun := ConjAct.ofConjAct
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hφ_surj : Function.Surjective φ := fun x => ⟨ConjAct.toConjAct x, rfl⟩
  have hstab :
      MulAction.stabilizer (ConjAct G) g = (Subgroup.centralizer {g}).comap φ := by
    ext c
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_comap, Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    change ConjAct.ofConjAct c * g * (ConjAct.ofConjAct c)⁻¹ = g ↔
      g * ConjAct.ofConjAct c = ConjAct.ofConjAct c * g
    constructor
    · intro hc
      have := congrArg (· * ConjAct.ofConjAct c) hc
      simpa [mul_assoc] using this.symm
    · intro hc
      rw [← hc]
      group
  change (MulAction.stabilizer (ConjAct G) g).index = (Subgroup.centralizer {g}).index
  rw [hstab]
  exact Subgroup.index_comap_of_surjective _ hφ_surj

/-- Class number equals `|Z(G)| + |noncenter G|`. -/
lemma classNum_eq_card_center_add_card_noncenter (G : Type*) [Group G] [Finite G] :
    classNum G = Nat.card (Subgroup.center G) + Nat.card (ConjClasses.noncenter G) := by
  classical
  have := Fintype.ofFinite G
  unfold classNum
  simp only [Nat.card_eq_fintype_card]
  have hZ : Fintype.card (Subgroup.center G) = Fintype.card ((ConjClasses.noncenter G)ᶜ : Set _) :=
    Fintype.card_congr ((ConjClasses.mk_bijOn G).equiv _)
  rw [hZ, add_comm, ← Fintype.card_sum]
  exact (Fintype.card_congr (Equiv.Set.sumCompl (ConjClasses.noncenter G))).symm

/-- Multiplicative form of the non-abelian class number upper bound:
if `G` is non-abelian and every prime divisor of `|G|` is at least the prime `p`, then
`p ^ 3 * k(G) ≤ |G| * (p ^ 2 + p - 1)`. -/
theorem pow_three_mul_classNum_le_of_not_comm {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hnc : ¬ ∀ a b : G, a * b = b * a) (hp : p.Prime)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) :
    p ^ 3 * classNum G ≤ Nat.card G * (p ^ 2 + p - 1) := by
  classical
  have := Fintype.ofFinite G
  set Z := Subgroup.center G
  set z := Nat.card Z
  set t := Nat.card G
  set m := Nat.card (ConjClasses.noncenter G)
  have hz_idx : z * Z.index = t := Z.card_mul_index
  have hidx_ne_zero : Z.index ≠ 0 := Z.index_ne_zero_of_finite
  have hidx_ne_one : Z.index ≠ 1 := by
    intro h1
    have : Subsingleton (G ⧸ Z) := (Nat.card_eq_one_iff_unique.mp h1).1
    have : IsCyclic (G ⧸ Z) := isCyclic_of_subsingleton
    exact hnc (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  have hidx_not_prime : ¬ Z.index.Prime := by
    intro hpr
    have : Fact Z.index.Prime := ⟨hpr⟩
    have : IsCyclic (G ⧸ Z) := isCyclic_of_prime_card (p := Z.index) rfl
    exact hnc (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
  have hidx_dvd_t : Z.index ∣ t := ⟨z, by rw [mul_comm, hz_idx]⟩
  have hp2_le_idx : p ^ 2 ≤ Z.index := by
    set q₁ := Z.index.minFac
    have hq₁_prime : q₁.Prime := Nat.minFac_prime hidx_ne_one
    have hq₁_dvd : q₁ ∣ Z.index := Nat.minFac_dvd Z.index
    have hp_le_q₁ : p ≤ q₁ := hp_min q₁ hq₁_prime (hq₁_dvd.trans hidx_dvd_t)
    set r := Z.index / q₁
    have hr_mul : q₁ * r = Z.index := Nat.mul_div_cancel' hq₁_dvd
    have hr_ne_one : r ≠ 1 := by
      intro hr1
      rw [hr1, mul_one] at hr_mul
      exact hidx_not_prime (hr_mul ▸ hq₁_prime)
    have hr_ne_zero : r ≠ 0 := by
      intro hr0
      rw [hr0, mul_zero] at hr_mul
      exact hidx_ne_zero hr_mul.symm
    set q₂ := r.minFac
    have hq₂_prime : q₂.Prime := Nat.minFac_prime hr_ne_one
    have hq₂_dvd : q₂ ∣ r := Nat.minFac_dvd r
    have hr_dvd_idx : r ∣ Z.index := ⟨q₁, by rw [mul_comm, hr_mul]⟩
    have hr_dvd_t : r ∣ t := hr_dvd_idx.trans hidx_dvd_t
    have hp_le_q₂ : p ≤ q₂ := hp_min q₂ hq₂_prime (hq₂_dvd.trans hr_dvd_t)
    have hq₂_le_r : q₂ ≤ r := Nat.le_of_dvd (Nat.pos_of_ne_zero hr_ne_zero) hq₂_dvd
    calc
      p ^ 2 = p * p := sq p
      _ ≤ q₁ * q₂ := Nat.mul_le_mul hp_le_q₁ hp_le_q₂
      _ ≤ q₁ * r := Nat.mul_le_mul_left _ hq₂_le_r
      _ = Z.index := hr_mul
  have hp2z_le_t : p ^ 2 * z ≤ t := by
    calc
      p ^ 2 * z ≤ Z.index * z := Nat.mul_le_mul_right z hp2_le_idx
      _ = t := by rw [mul_comm, hz_idx]
  -- Every noncentral conjugacy class has size at least `p`.
  have hclass_ge_p : ∀ c ∈ ConjClasses.noncenter G, p ≤ c.carrier.toFinset.card := by
    intro c hc
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
    have hcard_eq : Nat.card (ConjClasses.mk g).carrier = (Subgroup.centralizer {g}).index :=
      card_conjClass_carrier_eq_centralizer_index g
    have hcard_dvd : Nat.card (ConjClasses.mk g).carrier ∣ t := by
      rw [hcard_eq]
      exact (Subgroup.centralizer {g}).index_dvd_card
    have hcard_gt_one : 1 < Nat.card (ConjClasses.mk g).carrier := by
      have hnt : (ConjClasses.mk g).carrier.Nontrivial := hc
      have : Nontrivial (ConjClasses.mk g).carrier := hnt.coe_sort
      exact Finite.one_lt_card
    set q := (Nat.card (ConjClasses.mk g).carrier).minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ Nat.card (ConjClasses.mk g).carrier := Nat.minFac_dvd _
    have hle_nat : p ≤ Nat.card (ConjClasses.mk g).carrier :=
      (hp_min q hq_prime (hq_dvd.trans hcard_dvd)).trans (Nat.le_of_dvd (by omega) hq_dvd)
    simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hle_nat
  have hce := Group.card_center_add_sum_card_noncenter_eq_card G
  have hsum_ge : p * m ≤ ∑ c ∈ (ConjClasses.noncenter G).toFinset, c.carrier.toFinset.card := by
    have hsum_fin :
        ∑ _c ∈ (ConjClasses.noncenter G).toFinset, p ≤
        ∑ c ∈ (ConjClasses.noncenter G).toFinset, c.carrier.toFinset.card :=
      Finset.sum_le_sum fun c hc => hclass_ge_p c (Set.mem_toFinset.mp hc)
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_fin
    have hm_eq : m = (ConjClasses.noncenter G).toFinset.card := by
      simp [m, Nat.card_eq_fintype_card]
    simpa [hm_eq] using hsum_fin
  have hz_eq : Fintype.card (Subgroup.center G) = z := (Nat.card_eq_fintype_card).symm
  have ht_eq : Fintype.card G = t := (Nat.card_eq_fintype_card).symm
  have hz_pm_le_t : z + p * m ≤ t := by omega
  have hk_eq : classNum G = z + m := classNum_eq_card_center_add_card_noncenter G
  have hp_ge_one : 1 ≤ p := hp.one_lt.le
  rw [hk_eq]
  have h1 : p ^ 2 * (z + p * m) ≤ p ^ 2 * t := Nat.mul_le_mul_left _ hz_pm_le_t
  have h2 : (p - 1) * (p ^ 2 * z) ≤ (p - 1) * t := Nat.mul_le_mul_left _ hp2z_le_t
  zify [hp_ge_one, show 1 ≤ p ^ 2 + p by nlinarith] at h1 h2 ⊢
  nlinarith

/-- Non-abelian class number upper bound using `nonabelianBound`. -/
theorem classNum_le_nonabelian_bound {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hnc : ¬ ∀ a b : G, a * b = b * a) (hp : p.Prime)
    (hp_min : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → p ≤ q) :
    classNum G ≤ nonabelianBound (Nat.card G) p := by
  unfold nonabelianBound
  rw [Nat.le_div_iff_mul_le (pow_pos hp.pos 3), mul_comm, ← sq]
  exact pow_three_mul_classNum_le_of_not_comm hnc hp hp_min

/-- Specialization of `classNum_le_nonabelian_bound` to `p = (Nat.card G).minFac`. -/
theorem classNum_le_nonabelian_bound_minFac {G : Type*} [Group G] [Finite G]
    (hnc : ¬ ∀ a b : G, a * b = b * a) :
    classNum G ≤ nonabelianBound (Nat.card G) (Nat.card G).minFac := by
  have hne1 : Nat.card G ≠ 1 := by
    intro h1
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hnc fun a b => Subsingleton.elim _ _
  exact classNum_le_nonabelian_bound hnc (Nat.minFac_prime hne1)
    fun q hq hdvd => Nat.minFac_le_of_dvd hq.two_le hdvd

/-! ### 5. Central subgroups disjoint from the commutator subgroup -/

/-- If `Z₀ ≤ Z(G)` and `Z₀ ⊓ [G, G] = ⊥`, then left translation by `Z₀` acts freely on
`ConjClasses G`, so `|Z₀| ∣ k(G)`. -/
theorem card_dvd_classNum_of_central_disjoint_commutator {G : Type*} [Group G] [Finite G]
    (Z₀ : Subgroup G) (hZ : Z₀ ≤ Subgroup.center G) (hdisj : Z₀ ⊓ commutator G = ⊥) :
    Nat.card Z₀ ∣ classNum G := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofFinite Z₀
  let _ : MulAction Z₀ (ConjClasses G) :=
    { smul := fun z =>
        Quotient.lift (fun g => ConjClasses.mk (z.1 * g)) fun g₁ g₂ hg => by
          apply ConjClasses.mk_eq_mk_iff_isConj.mpr
          have hg' : IsConj g₁ g₂ := hg
          rw [isConj_iff] at hg' ⊢
          obtain ⟨u, rfl⟩ := hg'
          refine ⟨u, ?_⟩
          have hz : u * z.1 = z.1 * u := Subgroup.mem_center_iff.mp (hZ z.2) u
          calc
            u * (z.1 * g₁) * u⁻¹ = (u * z.1) * g₁ * u⁻¹ := by group
            _ = (z.1 * u) * g₁ * u⁻¹ := by rw [hz]
            _ = z.1 * (u * g₁ * u⁻¹) := by group
      one_smul := fun c => Quotient.inductionOn c fun g => by
        show ConjClasses.mk ((1 : G) * g) = ConjClasses.mk g
        rw [one_mul]
      mul_smul := fun z₁ z₂ c => Quotient.inductionOn c fun g => by
        show ConjClasses.mk ((z₁.1 * z₂.1) * g) = ConjClasses.mk (z₁.1 * (z₂.1 * g))
        rw [mul_assoc] }
  have hfree : ∀ (c : ConjClasses G), MulAction.stabilizer Z₀ c = ⊥ := by
    intro c
    refine Quotient.inductionOn c fun g => ?_
    ext z
    simp only [Subgroup.mem_bot]
    constructor
    · intro hz
      have hconj : IsConj (z.1 * g) g := ConjClasses.mk_eq_mk_iff_isConj.mp hz
      rw [isConj_iff] at hconj
      obtain ⟨u, hu⟩ := hconj
      have hzu : u * z.1 = z.1 * u := Subgroup.mem_center_iff.mp (hZ z.2) u
      have hz_eq : z.1 = g * u * g⁻¹ * u⁻¹ := by
        have h1 : z.1 * (u * g * u⁻¹) = g := by
          calc
            z.1 * (u * g * u⁻¹) = (z.1 * u) * g * u⁻¹ := by group
            _ = (u * z.1) * g * u⁻¹ := by rw [← hzu]
            _ = u * (z.1 * g) * u⁻¹ := by group
            _ = g := hu
        calc
          z.1 = z.1 * (u * g * u⁻¹) * (u * g * u⁻¹)⁻¹ := by group
          _ = g * (u * g * u⁻¹)⁻¹ := by rw [h1]
          _ = g * u * g⁻¹ * u⁻¹ := by group
      have hz_comm : z.1 ∈ commutator G := by
        rw [commutator_eq_closure]
        exact Subgroup.subset_closure ⟨g, u, by rw [commutatorElement_def, hz_eq]⟩
      have hz_bot : z.1 ∈ (⊥ : Subgroup G) := by
        rw [← hdisj]
        exact ⟨z.2, hz_comm⟩
      exact Subtype.ext (Subgroup.mem_bot.mp hz_bot)
    · rintro rfl
      exact one_smul Z₀ _
  unfold classNum
  simp only [Nat.card_eq_fintype_card]
  have hcf := MulAction.card_eq_sum_card_group_div_card_stabilizer Z₀ (ConjClasses G)
  have hstab1 : ∀ ω : Quotient (MulAction.orbitRel Z₀ (ConjClasses G)),
      Fintype.card (MulAction.stabilizer Z₀ ω.out) = 1 := by
    intro ω
    rw [← Nat.card_eq_fintype_card, hfree ω.out]
    exact Subgroup.card_bot
  simp_rw [hstab1, Nat.div_one, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hcf
  exact ⟨Fintype.card (Quotient (MulAction.orbitRel Z₀ (ConjClasses G))), by rw [hcf, mul_comm]⟩

/-- If `gcd(|G|, k(G)) = 1`, then any central subgroup disjoint from `[G, G]` is trivial. -/
theorem eq_bot_of_central_disjoint_commutator_of_coprime {G : Type*} [Group G] [Finite G]
    (Z₀ : Subgroup G) (hZ : Z₀ ≤ Subgroup.center G) (hdisj : Z₀ ⊓ commutator G = ⊥)
    (hcop : Nat.Coprime (Nat.card G) (classNum G)) :
    Z₀ = ⊥ := by
  have hdvdG : Nat.card Z₀ ∣ Nat.card G := Subgroup.card_subgroup_dvd_card Z₀
  have hdvdK : Nat.card Z₀ ∣ classNum G :=
    card_dvd_classNum_of_central_disjoint_commutator Z₀ hZ hdisj
  have hcard1 : Nat.card Z₀ = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvdG hdvdK)
  have : Subsingleton Z₀ := (Nat.card_eq_one_iff_unique.mp hcard1).1
  ext x
  simp only [Subgroup.mem_bot]
  constructor
  · intro hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : Z₀) 1)
  · rintro rfl
    exact Z₀.one_mem

/-! ### 6. Oddness of `k(G)` for odd-order groups -/

/-- In an odd-order group, no non-identity element is conjugate to its inverse. -/
lemma eq_one_of_isConj_inv_of_odd_card {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) {g : G} (h : IsConj g g⁻¹) : g = 1 := by
  rw [isConj_iff] at h
  obtain ⟨u, hu⟩ := h
  have hu2 : u ^ 2 * g * (u ^ 2)⁻¹ = g := by
    calc
      u ^ 2 * g * (u ^ 2)⁻¹ = u * (u * g * u⁻¹) * u⁻¹ := by rw [sq]; group
      _ = u * g⁻¹ * u⁻¹ := by rw [hu]
      _ = (u * g * u⁻¹)⁻¹ := conj_inv.symm
      _ = (g⁻¹)⁻¹ := by rw [hu]
      _ = g := inv_inv g
  have hpow2 : ∀ m : ℕ, u ^ (2 * m) * g * (u ^ (2 * m))⁻¹ = g := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        u ^ (2 * (m + 1)) * g * (u ^ (2 * (m + 1)))⁻¹
          = u ^ 2 * (u ^ (2 * m) * g * (u ^ (2 * m))⁻¹) * (u ^ 2)⁻¹ := by
            rw [Nat.mul_add, pow_add]; group
        _ = u ^ 2 * g * (u ^ 2)⁻¹ := by rw [ih]
        _ = g := hu2
  have hord_u_dvd : orderOf u ∣ Nat.card G := orderOf_dvd_natCard u
  have hord_u_odd : Odd (orderOf u) := hodd.of_dvd_nat hord_u_dvd
  obtain ⟨m, hm⟩ := hord_u_odd
  have hg_inv : g = g⁻¹ := by
    have h1 : u ^ orderOf u = 1 := pow_orderOf_eq_one u
    calc
      g = 1 * g * 1⁻¹ := by group
      _ = u ^ (orderOf u) * g * (u ^ (orderOf u))⁻¹ := by rw [h1]
      _ = u * (u ^ (2 * m) * g * (u ^ (2 * m))⁻¹) * u⁻¹ := by
          rw [hm, pow_succ']; group
      _ = u * g * u⁻¹ := by rw [hpow2 m]
      _ = g⁻¹ := hu
  have hg2 : g ^ 2 = 1 := by
    rw [sq, mul_eq_one_iff_eq_inv.mpr hg_inv]
  have hord_g_dvd2 : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one hg2
  have hord_g_dvdG : orderOf g ∣ Nat.card G := orderOf_dvd_natCard g
  have hcop : Nat.Coprime 2 (Nat.card G) := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
    (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
  have hord_g_eq1 : orderOf g = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_g_dvd2 hord_g_dvdG)
  exact orderOf_eq_one_iff.mp hord_g_eq1

/-- The inversion involution on conjugacy classes of a group. -/
def conjClassesInv (G : Type*) [Group G] : ConjClasses G → ConjClasses G :=
  Quotient.lift (fun g => ConjClasses.mk g⁻¹) fun g₁ g₂ hg => by
    apply ConjClasses.mk_eq_mk_iff_isConj.mpr
    have hg' : IsConj g₁ g₂ := hg
    rw [isConj_iff] at hg' ⊢
    obtain ⟨u, rfl⟩ := hg'
    exact ⟨u, conj_inv.symm⟩

/-- An odd-order group has an odd number of conjugacy classes. -/
theorem odd_classNum_of_odd_card {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) : Odd (classNum G) := by
  classical
  have := Fintype.ofFinite G
  let f := conjClassesInv G
  have hf_inv : Function.Involutive f := by
    intro c
    refine Quotient.inductionOn c fun g => ?_
    show ConjClasses.mk (g⁻¹)⁻¹ = ConjClasses.mk g
    rw [inv_inv]
  have hf_iter : f^[2 ^ 1] = id := by
    ext c
    simpa [pow_one] using hf_inv c
  have hfix : Function.fixedPoints f = {1} := by
    ext c
    simp only [Function.mem_fixedPoints_iff, Set.mem_singleton_iff]
    refine Quotient.inductionOn c fun g => ?_
    constructor
    · intro hfg
      have hconj : IsConj g g⁻¹ := (ConjClasses.mk_eq_mk_iff_isConj.mp hfg).symm
      rw [eq_one_of_isConj_inv_of_odd_card hodd hconj]
      rfl
    · intro h1
      have hg1 : g = 1 := isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h1)
      subst hg1
      show ConjClasses.mk (1⁻¹ : G) = ConjClasses.mk 1
      rw [inv_one]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (α := ConjClasses G) (p := 2) (n := 1) hf_iter
  have hfix_card : Fintype.card (Function.fixedPoints f) = 1 := by
    rw [← Nat.card_eq_fintype_card, hfix, Nat.card_unique]
  rw [hfix_card] at hmod
  unfold classNum
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  exact hmod

/-! ### 7. Class number of groups of order `p^3` -/

/-- A group of order `p^3` (for prime `p`) has class number `p^3` (if abelian) or
`p^2 + p - 1` (if non-abelian). -/
theorem classNum_prime_cube {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hG : Nat.card G = p ^ 3) :
    classNum G = p ^ 3 ∨ classNum G = p ^ 2 + p - 1 := by
  classical
  have := Fintype.ofFinite G
  have : Fact p.Prime := ⟨hp⟩
  by_cases hcomm : ∀ a b : G, a * b = b * a
  · left
    rw [classNum_eq_card_of_comm hcomm, hG]
  · right
    set Z := Subgroup.center G
    obtain ⟨k, hk_pos, hk_eq⟩ := IsPGroup.card_center_eq_prime_pow hG (by decide : 0 < 3)
    have hZ_dvd : Nat.card Z ∣ p ^ 3 := hG ▸ Subgroup.card_subgroup_dvd_card Z
    rw [hk_eq] at hZ_dvd
    have hk_le3 : k ≤ 3 := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hZ_dvd
    have hk_ne3 : k ≠ 3 := by
      intro hk3
      rw [hk3, ← hG] at hk_eq
      have hZtop : Subgroup.center G = ⊤ := Subgroup.eq_top_of_card_eq Z hk_eq
      exact hcomm fun a b => Subgroup.mem_center_iff.mp (hZtop.symm ▸ Subgroup.mem_top b) a
    have hk_ne2 : k ≠ 2 := by
      intro hk2
      rw [hk2] at hk_eq
      have hidx : Z.index = p := by
        have hmul := Z.card_mul_index
        rw [hk_eq, hG] at hmul
        have hp2_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        exact Nat.eq_of_mul_eq_mul_left hp2_pos (by linarith [show p ^ 3 = p ^ 2 * p by ring])
      have : IsCyclic (G ⧸ Z) := isCyclic_of_prime_card hidx
      exact hcomm (isMulCommutative_of_isCyclic_quotient_center_self G).is_comm.comm
    have hk1 : k = 1 := by omega
    have hZ_card : Nat.card Z = p := by simpa [hk1] using hk_eq
    -- Every noncentral conjugacy class has size `p`.
    have hnoncenter_size : ∀ c ∈ ConjClasses.noncenter G, c.carrier.toFinset.card = p := by
      intro c hc
      obtain ⟨g, rfl⟩ := ConjClasses.exists_rep c
      have hg_notZ : g ∉ Z := by
        intro hgZ
        have hmem : ConjClasses.mk g ∈ (ConjClasses.noncenter G)ᶜ :=
          (ConjClasses.mk_bijOn G).mapsTo hgZ
        exact hmem hc
      set C := Subgroup.centralizer ({g} : Set G)
      have hZ_le_C : Z ≤ C := by
        intro z hz
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        rw [Set.mem_singleton_iff.mp hy]
        exact Subgroup.mem_center_iff.mp hz g
      have hg_mem_C : g ∈ C := by
        simp [C, Subgroup.mem_centralizer_iff]
      have hZ_lt_C : Nat.card Z < Nat.card C := by
        simp only [Nat.card_eq_fintype_card]
        refine Fintype.card_lt_of_injective_of_notMem (Subgroup.inclusion hZ_le_C)
          (Subgroup.inclusion_injective hZ_le_C) (b := ⟨g, hg_mem_C⟩) ?_
        rintro ⟨⟨z, hz⟩, hzg⟩
        have : z = g := congrArg Subtype.val hzg
        exact hg_notZ (this ▸ hz)
      have hC_lt_G : Nat.card C < Nat.card G := by
        have hC_ne_top : C ≠ ⊤ := by
          intro htop
          apply hg_notZ
          rw [Subgroup.mem_center_iff]
          intro x
          have hx : x ∈ C := htop.symm ▸ Subgroup.mem_top x
          rw [Subgroup.mem_centralizer_iff] at hx
          exact (hx g rfl).symm
        have hle : Nat.card C ≤ Nat.card G :=
          Nat.card_le_card_of_injective C.subtype Subtype.val_injective
        have hne : Nat.card C ≠ Nat.card G := fun heq => hC_ne_top (Subgroup.eq_top_of_card_eq C heq)
        omega
      have hC_dvd : Nat.card C ∣ p ^ 3 := hG ▸ Subgroup.card_subgroup_dvd_card C
      obtain ⟨j, hj_le, hj_eq⟩ := (Nat.dvd_prime_pow hp).mp hC_dvd
      rw [hZ_card, hj_eq] at hZ_lt_C
      rw [hG, hj_eq] at hC_lt_G
      have hj_gt1 : 1 < j := by
        by_contra h
        have hj_le1 : j ≤ 1 := by omega
        have : p ^ j ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hj_le1
        rw [pow_one] at this
        omega
      have hj_lt3 : j < 3 := by
        by_contra h
        have : p ^ 3 ≤ p ^ j := Nat.pow_le_pow_right hp.pos (by omega)
        omega
      have hj2 : j = 2 := by omega
      have hC_card : Nat.card C = p ^ 2 := by simpa [hj2] using hj_eq
      have hnat : Nat.card (ConjClasses.mk g).carrier = p := by
        rw [card_conjClass_carrier_eq_centralizer_index g]
        have hmul := C.card_mul_index
        rw [hC_card, hG] at hmul
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
          (by linarith [show p ^ 3 = p ^ 2 * p by ring])
      simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using hnat
    have hce := Group.card_center_add_sum_card_noncenter_eq_card G
    have hsum_eq :
        ∑ c ∈ (ConjClasses.noncenter G).toFinset, c.carrier.toFinset.card =
        (ConjClasses.noncenter G).toFinset.card * p := by
      rw [Finset.sum_congr rfl fun c hc => hnoncenter_size c (Set.mem_toFinset.mp hc),
        Finset.sum_const, smul_eq_mul]
    rw [hsum_eq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hZ_card, hG] at hce
    set m := (ConjClasses.noncenter G).toFinset.card
    have hm_mul : (1 + m) * p = p ^ 2 * p := by
      have hp3 : p ^ 3 = p ^ 2 * p := by ring
      linarith
    have hm_eq : 1 + m = p ^ 2 := Nat.eq_of_mul_eq_mul_right hp.pos hm_mul
    have hk_eq' : classNum G = Nat.card Z + Nat.card (ConjClasses.noncenter G) :=
      classNum_eq_card_center_add_card_noncenter G
    have hm_nat : Nat.card (ConjClasses.noncenter G) = m := by
      simp [m, Nat.card_eq_fintype_card]
    rw [hk_eq', hZ_card, hm_nat]
    have hp2_ge1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp.pos
    omega

/-! ### 8. Reduction bounds for `|G| = k(G) + 262144` -/

/-- For an odd-order group `G` with `|G| = k(G) + 262144` satisfying the mod-48 congruence
when `3 ∤ |G|`, deduce non-commutativity, `262144 < |G| ≤ 442368`, `3 ∣ |G|`, `|G| % 6 = 3`,
and `gcd(|G|, k(G)) = 1`. -/
theorem diff_262144_bounds {G : Type*} [Group G] [Finite G]
    (hodd : Odd (Nat.card G))
    (hdiff : Nat.card G = classNum G + 262144)
    (h48 : ¬ (3 ∣ Nat.card G) → 48 ∣ Nat.card G - classNum G) :
    (∃ a b : G, a * b ≠ b * a) ∧
    262144 < Nat.card G ∧
    Nat.card G ≤ 442368 ∧
    3 ∣ Nat.card G ∧
    Nat.card G % 6 = 3 ∧
    Nat.Coprime (Nat.card G) (classNum G) := by
  have hnc : ¬ ∀ a b : G, a * b = b * a := by
    intro hcomm
    have heq := classNum_eq_card_of_comm hcomm
    omega
  have hex : ∃ a b : G, a * b ≠ b * a := by
    push Not at hnc
    exact hnc
  have hpos : 0 < classNum G := classNum_pos G
  have hgt : 262144 < Nat.card G := by omega
  have hdvd3 : 3 ∣ Nat.card G := by
    by_contra hndvd
    have h48' := h48 hndvd
    have hsub : Nat.card G - classNum G = 262144 := by omega
    rw [hsub] at h48'
    omega
  have hle : Nat.card G ≤ 442368 := by
    have hmin3 : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → 3 ≤ q := by
      intro q hq hqdvd
      have hq2 : q ≠ 2 := by
        intro h2
        rw [h2] at hqdvd
        exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqdvd)
      have hqge2 : 2 ≤ q := hq.two_le
      omega
    have hbd := pow_three_mul_classNum_le_of_not_comm hnc Nat.prime_three hmin3
    omega
  have hmod6 : Nat.card G % 6 = 3 := by
    have hmod2 : Nat.card G % 2 = 1 := Nat.odd_iff.mp hodd
    have hmod3 : Nat.card G % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd3
    omega
  have hcop : Nat.Coprime (Nat.card G) (classNum G) := by
    have hcop2 : Nat.Coprime (Nat.card G) 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
        (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])).symm
    have hcop262144 : Nat.Coprime (Nat.card G) 262144 := by
      simpa only [show (2 : ℕ) ^ 18 = 262144 by norm_num] using hcop2.pow_right 18
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd (Nat.card G) (classNum G) ∣ Nat.card G := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd (Nat.card G) (classNum G) ∣ classNum G := Nat.gcd_dvd_right _ _
    have hd_sub : Nat.gcd (Nat.card G) (classNum G) ∣ 262144 := by
      have := Nat.dvd_sub hd1 hd2
      rwa [show Nat.card G - classNum G = 262144 by omega] at this
    exact Nat.dvd_one.mp (hcop262144.gcd_eq_one ▸ Nat.dvd_gcd hd1 hd_sub)
  exact ⟨hex, hgt, hle, hdvd3, hmod6, hcop⟩

end Kourovka2052

end
