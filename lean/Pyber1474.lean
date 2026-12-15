module

public import Kourovka2052.Section1
public import Kourovka2052.ClassFormulas
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# Gallagher's inequality and Pyber's question (Kourovka 14.74) for structured classes

Standalone draft for Lean v4.36.0 + Mathlib v4.36.0, built on the commuting-pair library of
`Kourovka2052/Section1.lean` (`commPairs`, `commPairs_eq_mul_classNum`,
`classNum_mul_le_of_subgroup`, `classNum_eq_card_of_comm`) and `classNum_congr` from
`Kourovka2052/ClassFormulas.lean`.

Main results:
* `commPairs_le_quotient_mul` and `classNum_le_mul_quotient` (Gallagher 1970):
  `k(G) ≤ k(N) * k(G ⧸ N)` for every normal subgroup `N`.
* `classNum_le_mul_index`: `k(G) ≤ k(H) * [G : H]` for every subgroup `H`.
* `card_eq_prod_sylow`: `|G| = ∏_p |P_p|`.
* `pyber_of_atMostOneNonabelian`: Pyber's inequality holds whenever at most one Sylow
  subgroup is nonabelian.
* `pyber_of_cube_condition`, `pyber_of_card_lt_216`: hence for every group whose order is
  divisible by `p^3` for at most one prime `p`, in particular for `|G| < 216`.
* `pyber_of_normalHall`: closure under extensions by normal Hall subgroups.
* `SylowTower.pyber`, `kourovka_14_74_of_sylowTower`: every group with a Sylow tower.
* `pyber_of_subgroup`, `kourovka_14_74_of_subgroup`: the inequality for a subgroup containing a
  full Sylow `p`-subgroup for every prime `p` with nonabelian Sylow subgroups implies it for `G`.
-/

namespace Pyber1474

open Kourovka2052 Finset

/-- Pyber's inequality for one group, in exactly the shape of
`Kourovka.«14.74».kourovka_14_74` from `google-deepmind/formal-conjectures`. -/
def PyberProp (G : Type*) [Group G] : Prop :=
  ∀ P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
    Nat.card (ConjClasses G) ≤ ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p))

/-- The formal-conjectures statement of Kourovka 14.74 (`kourovka_14_74`), unfolded. -/
def Kourovka1474Statement : Prop :=
  ∀ (G : Type) (_ : Group G), Finite G → PyberProp G

/-- Sanity check: `Kourovka1474Statement` is the formal-conjectures statement, verbatim. -/
theorem statement_iff_fc : Kourovka1474Statement ↔
    ∀ (G : Type) (_ : Group G), Finite G →
      ∀ P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
        Nat.card (ConjClasses G) ≤
          ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) := Iff.rfl

/-! ### 1. Commuting pairs as indicator sums -/

lemma commPairs_eq_sum (H : Type*) [Group H] [Fintype H] [DecidableEq H] :
    commPairs H = ∑ x : H, ∑ y : H, if x * y = y * x then 1 else 0 := by
  unfold commPairs
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]

variable {G : Type*} [Group G]

/-- In a coset `b` of `N`, at most `|C_N(g)|` elements commute with `g`. -/
lemma sum_coset_commute_le [Fintype G] (N : Subgroup G) [DecidablePred (· ∈ N)]
    [DecidableEq (G ⧸ N)] [DecidableEq G] (g : G) (b : G ⧸ N) :
    (∑ y : G, if (y : G ⧸ N) = b ∧ g * y = y * g then 1 else 0) ≤
      ∑ y : G, if y ∈ N ∧ g * y = y * g then 1 else 0 := by
  rw [← Finset.card_filter, ← Finset.card_filter]
  by_cases h : ∃ y₀ : G, (y₀ : G ⧸ N) = b ∧ g * y₀ = y₀ * g
  · obtain ⟨y₀, hb, hg⟩ := h
    refine Finset.card_le_card_of_injOn (fun y => y₀⁻¹ * y) ?_ ?_
    · intro y hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy ⊢
      obtain ⟨hyb, hyg⟩ := hy
      refine ⟨QuotientGroup.eq.mp (hb.trans hyb.symm), ?_⟩
      have hc : Commute g (y₀⁻¹ * y) := (Commute.inv_right hg).mul_right hyg
      exact hc
    · intro a _ c _ hac
      exact mul_left_cancel hac
  · push Not at h
    have hempty : (Finset.univ.filter fun y : G => (y : G ⧸ N) = b ∧ g * y = y * g) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_and]
      exact fun h1 h2 => h y h1 h2
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-! ### 2. Gallagher's inequality -/

/-- Commuting pairs: `|{(x,y) ∈ G² : xy = yx}| ≤ |{commuting pairs of G/N}| * |{commuting pairs of N}|`. -/
theorem commPairs_le_quotient_mul [Finite G] (N : Subgroup G) [N.Normal] :
    commPairs G ≤ commPairs (G ⧸ N) * commPairs N := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
  set CN : G → ℕ := fun x => ∑ y : G, if y ∈ N ∧ x * y = y * x then 1 else 0 with hCN
  -- sums over `N` as sums over `G`
  have hsub : ∀ f : G → ℕ, (∑ m : N, f m) = ∑ x : G, if x ∈ N then f x else 0 := by
    intro f
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype (Finset.univ.filter (· ∈ N)) (by simp) f).symm
  have hN : commPairs N = ∑ x : G, if x ∈ N then CN x else 0 := by
    rw [commPairs_eq_sum N, ← hsub CN]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : (∑ m' : N, if m * m' = m' * m then 1 else 0) =
        ∑ m' : N, (fun y : G => if (m : G) * y = y * m then 1 else 0) m' := by
      refine Finset.sum_congr rfl fun m' _ => ?_
      simp only [Subtype.ext_iff, Subgroup.coe_mul]
    rw [h1]
    refine (hsub (fun y : G => if (m : G) * y = y * m then 1 else 0)).trans ?_
    simp only [hCN]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ N <;> simp [hy]
  have hB : ∀ a : G ⧸ N, (∑ x : G, if (x : G ⧸ N) = a then CN x else 0) ≤ commPairs N := by
    intro a
    calc (∑ x : G, if (x : G ⧸ N) = a then CN x else 0)
        = ∑ x : G, ∑ y : G,
            if (x : G ⧸ N) = a ∧ (y ∈ N ∧ x * y = y * x) then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : (x : G ⧸ N) = a <;> simp [hCN, hx]
      _ = ∑ y : G, ∑ x : G,
            if (x : G ⧸ N) = a ∧ (y ∈ N ∧ x * y = y * x) then 1 else 0 := Finset.sum_comm
      _ = ∑ y : G, if y ∈ N then
            ∑ x : G, (if (x : G ⧸ N) = a ∧ y * x = x * y then 1 else 0) else 0 := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases hy : y ∈ N
          · rw [ite_eq_left hy]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [hy, true_and, eq_comm (a := x * y)]
          · simp [hy]
      _ ≤ ∑ y : G, if y ∈ N then CN y else 0 := by
          refine Finset.sum_le_sum fun y _ => ?_
          by_cases hy : y ∈ N
          · rw [ite_eq_left hy, ite_eq_left hy]
            exact sum_coset_commute_le N y a
          · simp [hy]
      _ = commPairs N := hN.symm
  have hC : ∀ x : G, (∑ y : G, if x * y = y * x then 1 else 0) ≤
      ∑ b : G ⧸ N, if (x : G ⧸ N) * b = b * (x : G ⧸ N) then CN x else 0 := by
    intro x
    rw [← Finset.sum_fiberwise Finset.univ (fun y : G => (y : G ⧸ N))
      (fun y => if x * y = y * x then 1 else 0)]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : (x : G ⧸ N) * b = b * (x : G ⧸ N)
    · rw [ite_eq_left hb, Finset.sum_filter]
      calc (∑ y : G, if (y : G ⧸ N) = b then (if x * y = y * x then 1 else 0) else 0)
          = ∑ y : G, if (y : G ⧸ N) = b ∧ x * y = y * x then 1 else 0 := by
            refine Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : (y : G ⧸ N) = b <;> simp [h1]
        _ ≤ CN x := sum_coset_commute_le N x b
    · rw [ite_eq_right hb]
      refine le_of_eq (Finset.sum_eq_zero fun y hy => ?_)
      rw [Finset.mem_filter] at hy
      rw [ite_eq_right]
      intro hxy
      apply hb
      rw [← hy.2, ← QuotientGroup.mk_mul, hxy, QuotientGroup.mk_mul]
  calc commPairs G = ∑ x : G, ∑ y : G, if x * y = y * x then 1 else 0 := commPairs_eq_sum G
    _ ≤ ∑ x : G, ∑ b : G ⧸ N, if (x : G ⧸ N) * b = b * (x : G ⧸ N) then CN x else 0 :=
        Finset.sum_le_sum fun x _ => hC x
    _ = ∑ a : G ⧸ N, ∑ x ∈ (Finset.univ : Finset G).filter (fun x : G => (x : G ⧸ N) = a),
          ∑ b : G ⧸ N, if (x : G ⧸ N) * b = b * (x : G ⧸ N) then CN x else 0 :=
        (Finset.sum_fiberwise _ _ _).symm
    _ = ∑ a : G ⧸ N, ∑ b : G ⧸ N,
          if a * b = b * a then (∑ x : G, if (x : G ⧸ N) = a then CN x else 0) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_filter]
        by_cases hab : a * b = b * a
        · rw [ite_eq_left hab]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : (x : G ⧸ N) = a
          · simp [hx, hab]
          · simp [hx]
        · rw [ite_eq_right hab]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hx : (x : G ⧸ N) = a
          · simp [hx, hab]
          · simp [hx]
    _ ≤ ∑ a : G ⧸ N, ∑ b : G ⧸ N, if a * b = b * a then commPairs N else 0 := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        by_cases hab : a * b = b * a
        · rw [ite_eq_left hab, ite_eq_left hab]
          exact hB a
        · simp [hab]
    _ = commPairs (G ⧸ N) * commPairs N := by
        rw [commPairs_eq_sum (G ⧸ N), Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a * b = b * a <;> simp [hab]

/-- **Gallagher's inequality**: `k(G) ≤ k(N) * k(G ⧸ N)` for every normal subgroup `N`. -/
theorem classNum_le_mul_quotient [Finite G] (N : Subgroup G) [N.Normal] :
    classNum G ≤ classNum N * classNum (G ⧸ N) := by
  have h := commPairs_le_quotient_mul N
  rw [commPairs_eq_mul_classNum, commPairs_eq_mul_classNum, commPairs_eq_mul_classNum] at h
  have hcard : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := (N.card_mul_index).symm
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := G))
  calc Nat.card G * classNum G
      ≤ Nat.card (G ⧸ N) * classNum (G ⧸ N) * (Nat.card N * classNum N) := h
    _ = Nat.card G * (classNum N * classNum (G ⧸ N)) := by rw [hcard]; ring

/-- **Gallagher's inequality** stated directly in terms of `Nat.card (ConjClasses _)`. -/
theorem gallagher_inequality {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses N) * Nat.card (ConjClasses (G ⧸ N)) :=
  classNum_le_mul_quotient N

/-! ### 3. Subgroup bound and Sylow bookkeeping -/

/-- `k(G) ≤ k(H) * [G : H]` for every subgroup `H` (commuting probability does not drop when
passing to a subgroup; from `classNum_mul_le_of_subgroup`). -/
theorem classNum_le_mul_index [Finite G] (H : Subgroup G) :
    classNum G ≤ classNum H * H.index := by
  have h := classNum_mul_le_of_subgroup H
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.card_pos (α := H))
  calc classNum G * Nat.card H ≤ classNum H * Nat.card G := h
    _ = classNum H * H.index * Nat.card H := by rw [← H.card_mul_index]; ring

/-- `|G| = ∏_{p ∣ |G|} |P_p|` for any choice of Sylow subgroups. -/
theorem card_eq_prod_sylow [Finite G] (P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) :
    Nat.card G = ∏ p : (Nat.card G).primeFactors, Nat.card (P p) := by
  calc Nat.card G = ∏ p ∈ (Nat.card G).primeFactors, p ^ (Nat.card G).factorization p :=
        Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne'
    _ = ∏ p : (Nat.card G).primeFactors, (p : ℕ) ^ (Nat.card G).factorization p :=
        (Finset.prod_coe_sort _ _).symm
    _ = ∏ p : (Nat.card G).primeFactors, Nat.card (P p) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
        exact (Sylow.card_eq_multiplicity (P p)).symm

/-! ### 4. Pyber's inequality when at most one Sylow subgroup is nonabelian -/

/-- If every Sylow subgroup other than `P p₀` is abelian, then
`k(G) ≤ k(P p₀) * ∏_{q ≠ p₀} |P q| = ∏_p k(P p)`. -/
theorem pyber_of_forall_ne_comm [Finite G]
    (P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G) (p₀ : (Nat.card G).primeFactors)
    (hab : ∀ q, q ≠ p₀ → ∀ a b : P q, a * b = b * a) :
    Nat.card (ConjClasses G) ≤ ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) := by
  classical
  have hidx : ((P p₀ : Subgroup G)).index = ∏ q ∈ Finset.univ.erase p₀, Nat.card (P q) := by
    have hcard := card_eq_prod_sylow P
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)] at hcard
    exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := (P p₀ : Subgroup G)))
      (((P p₀ : Subgroup G).card_mul_index).trans hcard)
  have hrest : ∏ q ∈ Finset.univ.erase p₀, Nat.card (ConjClasses (P q)) =
      ∏ q ∈ Finset.univ.erase p₀, Nat.card (P q) :=
    Finset.prod_congr rfl fun q hq => classNum_eq_card_of_comm (hab q (Finset.ne_of_mem_erase hq))
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀), hrest, ← hidx]
  exact classNum_le_mul_index (P p₀ : Subgroup G)

/-- **Pyber's inequality holds whenever at most one Sylow subgroup is nonabelian.** -/
theorem pyber_of_atMostOneNonabelian [Finite G]
    (P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G)
    (h : ∀ p q, p ≠ q → (∀ a b : P p, a * b = b * a) ∨ (∀ a b : P q, a * b = b * a)) :
    Nat.card (ConjClasses G) ≤ ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) := by
  by_cases hex : ∃ p₀, ¬ ∀ a b : P p₀, a * b = b * a
  · obtain ⟨p₀, hp₀⟩ := hex
    refine pyber_of_forall_ne_comm P p₀ fun q hq => ?_
    rcases h p₀ q hq.symm with h1 | h1
    · exact absurd h1 hp₀
    · exact h1
  · push Not at hex
    calc Nat.card (ConjClasses G) ≤ Nat.card G := classNum_le_card G
      _ = ∏ p : (Nat.card G).primeFactors, Nat.card (P p) := card_eq_prod_sylow P
      _ = ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) :=
          Finset.prod_congr rfl fun p _ => (classNum_eq_card_of_comm (hex p)).symm

/-- A Sylow `p`-subgroup of order dividing `p ^ 2` is abelian. -/
lemma sylow_comm_of_not_cube_dvd [Finite G] {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G)
    (h : ¬ p ^ 3 ∣ Nat.card G) : ∀ a b : P, a * b = b * a := by
  have hcard := Sylow.card_eq_multiplicity P
  have hle : (Nat.card G).factorization p ≤ 2 := by
    by_contra hlt
    push Not at hlt
    exact h ((Nat.pow_dvd_pow p hlt).trans (Nat.ordProj_dvd _ p))
  have key : IsMulCommutative P := by
    interval_cases hk : (Nat.card G).factorization p
    · have : Subsingleton P := (Nat.card_eq_one_iff_unique.mp (by simpa using hcard)).1
      exact ⟨⟨fun a b => Subsingleton.elim _ _⟩⟩
    · rw [pow_one] at hcard
      have : IsCyclic P := isCyclic_of_prime_card hcard
      exact ⟨⟨IsCyclic.commGroup.mul_comm⟩⟩
    · exact isMulCommutative_of_card_eq_prime_sq hp.out hcard
  exact fun a b => key.is_comm.comm a b

/-- Pyber's inequality holds when `p ^ 3 ∣ |G|` for at most one prime `p`. -/
theorem pyber_of_cube_condition [Finite G]
    (hcube : ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → p ^ 3 ∣ Nat.card G → ¬ q ^ 3 ∣ Nat.card G) :
    PyberProp G := by
  intro P
  refine pyber_of_atMostOneNonabelian P fun p q hpq => ?_
  have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.2
  have hq : (q : ℕ).Prime := Nat.prime_of_mem_primeFactors q.2
  have : Fact (p : ℕ).Prime := ⟨hp⟩
  have : Fact (q : ℕ).Prime := ⟨hq⟩
  have hne : (p : ℕ) ≠ q := fun h => hpq (Subtype.ext h)
  by_cases h3 : (p : ℕ) ^ 3 ∣ Nat.card G
  · exact Or.inr (sylow_comm_of_not_cube_dvd (P q) (hcube p q hp hq hne h3))
  · exact Or.inl (sylow_comm_of_not_cube_dvd (P p) h3)

/-- **Every group of order less than `216 = 2^3 * 3^3` satisfies Pyber's inequality.** -/
theorem pyber_of_card_lt_216 [Finite G] (hlt : Nat.card G < 216) : PyberProp G := by
  refine pyber_of_cube_condition fun p q hp hq hpq hpd hqd => ?_
  have hcop : Nat.Coprime (p ^ 3) (q ^ 3) :=
    Nat.Coprime.pow 3 3 ((Nat.coprime_primes hp hq).mpr hpq)
  have hdvd : p ^ 3 * q ^ 3 ∣ Nat.card G := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
  have hle : p ^ 3 * q ^ 3 ≤ Nat.card G := Nat.le_of_dvd Nat.card_pos hdvd
  have h2p := hp.two_le
  have h2q := hq.two_le
  have h216 : 216 ≤ p ^ 3 * q ^ 3 := by
    rcases Nat.lt_or_gt_of_ne hpq with h | h
    · have : 3 ≤ q := by omega
      calc 216 = 2 ^ 3 * 3 ^ 3 := by norm_num
        _ ≤ p ^ 3 * q ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left h2p 3) (Nat.pow_le_pow_left this 3)
    · have : 3 ≤ p := by omega
      calc 216 = 3 ^ 3 * 2 ^ 3 := by norm_num
        _ ≤ p ^ 3 * q ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left this 3) (Nat.pow_le_pow_left h2q 3)
  omega

/-! ### 5. Closure under extensions by normal Hall subgroups -/

section Hall

variable [Finite G] (N : Subgroup G) [N.Normal]

/-- A Sylow `p`-subgroup with `p ∣ |N|` lies in the normal Hall subgroup `N`. -/
lemma sylow_le_of_dvd (hcop : (Nat.card N).Coprime N.index) {p : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (hpN : p ∣ Nat.card N) : (P : Subgroup G) ≤ N := by
  have h1 : IsPGroup p ((P : Subgroup G).map (QuotientGroup.mk' N)) := P.isPGroup.map _
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h1
  have hdvd : Nat.card ((P : Subgroup G).map (QuotientGroup.mk' N)) ∣ N.index :=
    Subgroup.card_subgroup_dvd_card _
  have hpi : ¬ p ∣ N.index := fun h =>
    hp.out.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpN h))
  have hk0 : k = 0 := by
    rcases k with _ | k
    · rfl
    · exact absurd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans (hk ▸ hdvd)) hpi
  rw [hk0, pow_zero, Subgroup.card_eq_one, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk'] at hk
  exact hk

omit [N.Normal] in
/-- A Sylow `p`-subgroup with `p ∤ |N|` meets `N` trivially. -/
lemma sylow_inf_eq_bot {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) (hpN : ¬ p ∣ Nat.card N) :
    (P : Subgroup G) ⊓ N = ⊥ := by
  have h1 : IsPGroup p ↥((P : Subgroup G) ⊓ N) := P.isPGroup.to_le inf_le_left
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h1
  have hdvd : Nat.card ↥((P : Subgroup G) ⊓ N) ∣ Nat.card N := Subgroup.card_dvd_of_le inf_le_right
  rcases k with _ | k
  · rw [pow_zero] at hk
    exact Subgroup.card_eq_one.mp hk
  · exact absurd ((dvd_pow_self p (Nat.succ_ne_zero k)).trans (hk ▸ hdvd)) hpN

/-- A subgroup meeting `N` trivially maps isomorphically into `G ⧸ N`. -/
noncomputable def equivMapMkOfDisjoint (H : Subgroup G) (hd : H ⊓ N = ⊥) :
    H ≃* H.map (QuotientGroup.mk' N) :=
  MulEquiv.ofBijective ((QuotientGroup.mk' N).subgroupMap H)
    ⟨by
      intro x y hxy
      have h : (QuotientGroup.mk' N) x = (QuotientGroup.mk' N) y := congrArg Subtype.val hxy
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at h
      have hmem : (x : G)⁻¹ * y ∈ H ⊓ N := ⟨H.mul_mem (H.inv_mem x.2) y.2, h⟩
      rw [hd, Subgroup.mem_bot, inv_mul_eq_one] at hmem
      exact Subtype.ext hmem,
     (QuotientGroup.mk' N).subgroupMap_surjective H⟩

/-- **Normal Hall closure.** If `N ⊴ G` is a Hall subgroup (`gcd(|N|, [G:N]) = 1`) and Pyber's
inequality holds for `N` and for `G ⧸ N`, then it holds for `G`. -/
theorem pyber_of_normalHall (hcop : (Nat.card N).Coprime N.index)
    (hN : PyberProp N) (hQ : PyberProp (G ⧸ N)) : PyberProp G := by
  classical
  intro P
  have hGcard : Nat.card G = Nat.card N * Nat.card (G ⧸ N) := N.card_mul_index.symm
  have hcop' : (Nat.card N).Coprime (Nat.card (G ⧸ N)) := hcop
  have hpf : (Nat.card G).primeFactors =
      (Nat.card N).primeFactors ∪ (Nat.card (G ⧸ N)).primeFactors := by
    rw [hGcard]
    exact Nat.Coprime.primeFactors_mul hcop'
  have memN : ∀ p ∈ (Nat.card N).primeFactors, p ∈ (Nat.card G).primeFactors :=
    fun p hp => hpf ▸ Finset.mem_union_left _ hp
  have memQ : ∀ p ∈ (Nat.card (G ⧸ N)).primeFactors, p ∈ (Nat.card G).primeFactors :=
    fun p hp => hpf ▸ Finset.mem_union_right _ hp
  have hdisj : Disjoint (Nat.card N).primeFactors (Nat.card (G ⧸ N)).primeFactors :=
    Nat.Coprime.disjoint_primeFactors hcop'
  have hle : ∀ p : (Nat.card N).primeFactors,
      (P ⟨p, memN p p.2⟩ : Subgroup G) ≤ N := fun p => by
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    exact sylow_le_of_dvd N hcop _ (Nat.dvd_of_mem_primeFactors p.2)
  have hbot : ∀ q : (Nat.card (G ⧸ N)).primeFactors,
      (P ⟨q, memQ q q.2⟩ : Subgroup G) ⊓ N = ⊥ := fun q => by
    have : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    refine sylow_inf_eq_bot N _ fun hqN => ?_
    have h1 := Finset.disjoint_left.mp hdisj
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors q.2, hqN, Nat.card_pos.ne'⟩)
    exact h1 q.2
  let PN : (p : (Nat.card N).primeFactors) → Sylow (p : ℕ) N := fun p =>
    have : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    (P ⟨p, memN p p.2⟩).subtype (hle p)
  let PQ : (q : (Nat.card (G ⧸ N)).primeFactors) → Sylow (q : ℕ) (G ⧸ N) := fun q =>
    have : Fact (q : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors q.2⟩
    (P ⟨q, memQ q q.2⟩).mapSurjective (QuotientGroup.mk'_surjective N)
  let F : ℕ → ℕ := fun p =>
    if h : p ∈ (Nat.card G).primeFactors then Nat.card (ConjClasses (P ⟨p, h⟩)) else 1
  have hFG : ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) =
      ∏ p ∈ (Nat.card G).primeFactors, F p := by
    rw [← Finset.prod_coe_sort (Nat.card G).primeFactors F]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [F, dite_eq_left p.2]
  have hFN : ∏ p : (Nat.card N).primeFactors, Nat.card (ConjClasses (PN p)) =
      ∏ p ∈ (Nat.card N).primeFactors, F p := by
    rw [← Finset.prod_coe_sort (Nat.card N).primeFactors F]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [F, dite_eq_left (memN p p.2)]
    exact classNum_congr (Subgroup.subgroupOfEquivOfLe (hle p))
  have hFQ : ∏ q : (Nat.card (G ⧸ N)).primeFactors, Nat.card (ConjClasses (PQ q)) =
      ∏ q ∈ (Nat.card (G ⧸ N)).primeFactors, F q := by
    rw [← Finset.prod_coe_sort (Nat.card (G ⧸ N)).primeFactors F]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [F, dite_eq_left (memQ q q.2)]
    exact (classNum_congr (equivMapMkOfDisjoint N _ (hbot q))).symm
  calc Nat.card (ConjClasses G) ≤ classNum N * classNum (G ⧸ N) := classNum_le_mul_quotient N
    _ ≤ (∏ p : (Nat.card N).primeFactors, Nat.card (ConjClasses (PN p))) *
          ∏ q : (Nat.card (G ⧸ N)).primeFactors, Nat.card (ConjClasses (PQ q)) :=
        Nat.mul_le_mul (hN PN) (hQ PQ)
    _ = (∏ p ∈ (Nat.card N).primeFactors, F p) * ∏ q ∈ (Nat.card (G ⧸ N)).primeFactors, F q := by
        rw [hFN, hFQ]
    _ = ∏ p ∈ (Nat.card G).primeFactors, F p := by
        rw [← Finset.prod_union hdisj, ← hpf]
    _ = ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) := hFG.symm

end Hall

/-! ### 6. Groups with a Sylow tower -/

/-- Pyber's inequality holds (with equality) for `p`-groups. -/
theorem pyber_of_isPGroup [Finite G] {p : ℕ} [hp : Fact p.Prime] (h : IsPGroup p G) :
    PyberProp G := by
  intro P
  refine pyber_of_atMostOneNonabelian P fun a b hab => absurd ?_ hab
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp h
  have ha := Nat.prime_of_mem_primeFactors a.2
  have hb := Nat.prime_of_mem_primeFactors b.2
  have hda : (a : ℕ) ∣ p ^ n := hn ▸ Nat.dvd_of_mem_primeFactors a.2
  have hdb : (b : ℕ) ∣ p ^ n := hn ▸ Nat.dvd_of_mem_primeFactors b.2
  have h1 : (a : ℕ) = p := (Nat.prime_dvd_prime_iff_eq ha hp.out).mp (ha.dvd_of_dvd_pow hda)
  have h2 : (b : ℕ) = p := (Nat.prime_dvd_prime_iff_eq hb hp.out).mp (hb.dvd_of_dvd_pow hdb)
  exact Subtype.ext (h1.trans h2.symm)

/-- Finite groups with a (bottom-up) Sylow tower: trivial, or with a normal Sylow `p`-subgroup
`P` such that `G ⧸ P` has a Sylow tower. Supersolvable groups and groups of squarefree order
are examples. -/
inductive SylowTower : (G : Type) → [Group G] → Prop
  | of_subsingleton (G : Type) [Group G] [Subsingleton G] : SylowTower G
  | ext (G : Type) [Group G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) [(P : Subgroup G).Normal] :
      SylowTower (G ⧸ (P : Subgroup G)) → SylowTower G

/-- **Pyber's inequality holds for every finite group with a Sylow tower.** -/
theorem SylowTower.pyber {G : Type} [Group G] (h : SylowTower G) : Finite G → PyberProp G := by
  induction h with
  | of_subsingleton G =>
      intro _
      exact pyber_of_card_lt_216 (lt_of_le_of_lt (Finite.card_le_one_iff_subsingleton.mpr ‹_›)
        (by norm_num))
  | ext G p P hT ih =>
      intro hfin
      have hQ : Finite (G ⧸ (P : Subgroup G)) :=
        Finite.of_surjective _ (QuotientGroup.mk'_surjective (P : Subgroup G))
      exact pyber_of_normalHall (P : Subgroup G) P.card_coprime_index
        (pyber_of_isPGroup P.isPGroup) (ih hQ)

/-- The formal-conjectures statement restricted to groups with a Sylow tower. -/
theorem kourovka_14_74_of_sylowTower :
    ∀ (G : Type) (_ : Group G), Finite G → SylowTower G → PyberProp G :=
  fun _ _ hfin h => h.pyber hfin

/-! ### 7. Subgroup reduction (SUB) -/

/-- Per-prime bookkeeping for the subgroup reduction. If `p ∣ [G : H]` forces every Sylow
`p`-subgroup of `G` to be abelian, then `k(P) = k(Q) * p ^ v_p([G : H])` for every Sylow
`p`-subgroup `P` of `G` and every Sylow `p`-subgroup `Q` of `H`. -/
lemma classNum_sylow_eq_mul [Finite G] (H : Subgroup G) {p : ℕ} [hp : Fact p.Prime]
    (hfull : p ∣ H.index → ∀ (P : Sylow p G) (a b : P), a * b = b * a)
    (P : Sylow p G) (Q : Sylow p H) :
    Nat.card (ConjClasses P) = Nat.card (ConjClasses Q) * p ^ H.index.factorization p := by
  have hidx0 : H.index ≠ 0 := by
    have h := H.card_mul_index
    intro h0
    rw [h0, mul_zero] at h
    exact Nat.card_pos.ne' h.symm
  have hG : (Nat.card G).factorization p =
      (Nat.card H).factorization p + H.index.factorization p := by
    rw [← H.card_mul_index, Nat.factorization_mul Nat.card_pos.ne' hidx0]
    rfl
  by_cases hdiv : p ∣ H.index
  · have hPc := hfull hdiv P
    have hQc : ∀ a b : Q, a * b = b * a := by
      obtain ⟨R, hR⟩ := (Q.isPGroup.map H.subtype).exists_le_sylow
      intro a b
      have ha : ((a : H) : G) ∈ (R : Subgroup G) := hR (Subgroup.mem_map_of_mem H.subtype a.2)
      have hb : ((b : H) : G) ∈ (R : Subgroup G) := hR (Subgroup.mem_map_of_mem H.subtype b.2)
      have h := congrArg Subtype.val (hfull hdiv R ⟨_, ha⟩ ⟨_, hb⟩)
      exact Subtype.ext (Subtype.ext (by simpa using h))
    rw [show Nat.card (ConjClasses P) = Nat.card P from classNum_eq_card_of_comm hPc,
      show Nat.card (ConjClasses Q) = Nat.card Q from classNum_eq_card_of_comm hQc,
      P.card_eq_multiplicity, Q.card_eq_multiplicity, hG, pow_add]
  · have h0 : H.index.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hdiv
    rw [h0, pow_zero, mul_one]
    have hcard : Nat.card ((Q : Subgroup H).map H.subtype) = p ^ (Nat.card G).factorization p := by
      rw [Subgroup.card_map_of_injective H.subtype_injective, Q.card_eq_multiplicity, hG, h0,
        add_zero]
    calc Nat.card (ConjClasses P) = Nat.card (ConjClasses (Sylow.ofCard _ hcard)) :=
          classNum_congr (P.equiv (Sylow.ofCard _ hcard))
      _ = Nat.card (ConjClasses Q) :=
          (classNum_congr ((Q : Subgroup H).equivMapOfInjective H.subtype H.subtype_injective)).symm

/-- **Subgroup reduction.** Let `H ≤ G` contain a full Sylow `p`-subgroup of `G` for every prime
`p` at which `G` has a nonabelian Sylow subgroup (equivalently: `p ∣ [G : H]` forces the Sylow
`p`-subgroups of `G` to be abelian). Then Pyber's inequality for `H` implies it for `G`.
For solvable `G`, a Hall subgroup for the primes with nonabelian Sylow subgroups is such an `H`. -/
theorem pyber_of_subgroup [Finite G] (H : Subgroup G)
    (hfull : ∀ (p : ℕ) [Fact p.Prime], p ∣ H.index → ∀ (P : Sylow p G) (a b : P), a * b = b * a)
    (hH : PyberProp H) : PyberProp G := by
  classical
  intro P
  have hidx0 : H.index ≠ 0 := by
    have h := H.card_mul_index
    intro h0
    rw [h0, mul_zero] at h
    exact Nat.card_pos.ne' h.symm
  let g : ℕ → ℕ := fun p =>
    if hp : p.Prime then
      haveI : Fact p.Prime := ⟨hp⟩
      Nat.card (ConjClasses (default : Sylow p H))
    else 1
  let Q : (p : (Nat.card H).primeFactors) → Sylow (p : ℕ) H := fun p =>
    haveI : Fact (p : ℕ).Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    default
  let F : ℕ → ℕ := fun p =>
    if h : p ∈ (Nat.card G).primeFactors then Nat.card (ConjClasses (P ⟨p, h⟩)) else 1
  have hFG : ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) =
      ∏ p ∈ (Nat.card G).primeFactors, F p := by
    rw [← Finset.prod_coe_sort (Nat.card G).primeFactors F]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [F, dite_eq_left p.2]
  have hFQ : ∏ p : (Nat.card H).primeFactors, Nat.card (ConjClasses (Q p)) =
      ∏ p ∈ (Nat.card H).primeFactors, g p := by
    rw [← Finset.prod_coe_sort (Nat.card H).primeFactors g]
    refine Finset.prod_congr rfl fun p _ => ?_
    (simp only [g, dite_eq_left (Nat.prime_of_mem_primeFactors p.2)]); rfl
  have hsubH : (Nat.card H).primeFactors ⊆ (Nat.card G).primeFactors :=
    Nat.primeFactors_mono (Subgroup.card_subgroup_dvd_card H) Nat.card_pos.ne'
  have hsubI : H.index.primeFactors ⊆ (Nat.card G).primeFactors :=
    Nat.primeFactors_mono (Subgroup.index_dvd_card H) Nat.card_pos.ne'
  have hgH : ∏ p ∈ (Nat.card G).primeFactors, g p = ∏ p ∈ (Nat.card H).primeFactors, g p := by
    refine (Finset.prod_subset hsubH fun p hpG hpH => ?_).symm
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpG
    have : Fact p.Prime := ⟨hp⟩
    have hndvd : ¬ p ∣ Nat.card H := fun hd =>
      hpH (Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩)
    have hcard : Nat.card (default : Sylow p H) = 1 := by
      rw [Sylow.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd hndvd, pow_zero]
    have hc : ∀ a b : (default : Sylow p H), a * b = b * a := by
      have : Subsingleton (default : Sylow p H) := (Nat.card_eq_one_iff_unique.mp hcard).1
      exact fun a b => Subsingleton.elim _ _
    simp only [g, dite_eq_left hp]
    exact (classNum_eq_card_of_comm hc).trans hcard
  have hIdx : ∏ p ∈ (Nat.card G).primeFactors, p ^ H.index.factorization p = H.index := by
    rw [← Finset.prod_subset hsubI (fun p hpG hpI => by
      have hnd : ¬ p ∣ H.index := fun hd =>
        hpI (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hpG, hd, hidx0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero])]
    exact (Nat.prod_primeFactors_pow_factorization hidx0).symm
  have hper : ∀ p ∈ (Nat.card G).primeFactors, F p = g p * p ^ H.index.factorization p := by
    intro p hpG
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpG
    have : Fact p.Prime := ⟨hp⟩
    simp only [F, g, dite_eq_left hpG, dite_eq_left hp]
    exact classNum_sylow_eq_mul H (hfull p) _ _
  calc Nat.card (ConjClasses G) ≤ classNum H * H.index := classNum_le_mul_index H
    _ ≤ (∏ p : (Nat.card H).primeFactors, Nat.card (ConjClasses (Q p))) * H.index :=
        Nat.mul_le_mul (hH Q) le_rfl
    _ = (∏ p ∈ (Nat.card G).primeFactors, g p) *
          ∏ p ∈ (Nat.card G).primeFactors, p ^ H.index.factorization p := by
        rw [hFQ, hgH, hIdx]
    _ = ∏ p ∈ (Nat.card G).primeFactors, F p := by
        rw [← Finset.prod_mul_distrib]
        exact (Finset.prod_congr rfl hper).symm
    _ = ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) := hFG.symm

/-- The formal-conjectures statement reduces to subgroups containing every nonabelian Sylow. -/
theorem kourovka_14_74_of_subgroup :
    ∀ (G : Type) (_ : Group G), Finite G → ∀ H : Subgroup G,
      (∀ (p : ℕ) [Fact p.Prime], p ∣ H.index → ∀ (P : Sylow p G) (a b : P), a * b = b * a) →
      PyberProp H → PyberProp G :=
  fun _ _ _ H hfull hH => pyber_of_subgroup H hfull hH

end Pyber1474
