module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

-- `2 ^ 132` is unfolded structurally during elaboration; the default depth is too small.
set_option maxRecDepth 20000

/-!
# Erdős Problem 137 for k = 3, conditional on two EMW theorems and the finite search

`erdos_137_k3` : for every `n`, the product `(n+1)(n+2)(n+3)` is not powerful, assuming

* `EMW_main`              : EMW Theorem 1.1 (`I:main`);
* `EMW_progression_sqrt3` : EMW Theorem 15.3 (`A:progression`), the row `b = √3` of its table;
* `TheoremB`              : the computational statement of PROOF.md (Theorem B), established by the
                            lattice search of this sprint, not in Lean.

`Nat.Full` and `Nat.Powerful` are copied verbatim from Formal Conjectures
(`FormalConjecturesForMathlib/Data/Nat/Full.lean`), so the conclusion is literally the `k = 3`
instance of `Erdos137.erdos_137` negated.
-/

namespace Nat

/-- Copied from Formal Conjectures. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ k ∣ n

/-- Copied from Formal Conjectures. -/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

namespace Erdos137K3

open Finset Real

/-! ## EMW's arithmetic functions (Definitions 15.1, 15.2 of the preprint) -/

/-- `P m`: the product of the primes dividing `m` exactly once. -/
def P (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => m.factorization p = 1), p

/-- `T m = ∏_{p^3 ∣ m} p`. -/
def T (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => 3 ≤ m.factorization p), p

/-- `E₊ m = ∏_{p^k ∥ m, k ≥ 4} p^(k-3)`. -/
def Eplus (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => 4 ≤ m.factorization p), p ^ (m.factorization p - 3)

/-- `W_*(m) = m T(m)^3.09 E₊(m)^1.801`. -/
noncomputable def Wstar (m : ℕ) : ℝ :=
  (m : ℝ) * (T m : ℝ) ^ (3.09 : ℝ) * (Eplus m : ℝ) ^ (1.801 : ℝ)

/-- `b(m)`: the product of the primes with odd exponent in `m`. -/
def oddExpPart (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => Odd (m.factorization p)), p

/-! ## The constants of the interval `b = √3` (equation `A:constants`) -/

noncomputable def bI : ℝ := √3
noncomputable def R : ℝ := 8 * bI / 3 - 1 / bI
noncomputable def Y : ℝ := 2 - 2 / bI
noncomputable def A : ℝ := Y - R / 6
/-- `A₀ = A` at `b = √3`. -/
noncomputable def A0 : ℝ := A

/-- `C₂(N, D)`, row `b = √3` of the table in EMW Theorem 15.3. -/
noncomputable def C2 (N D : ℕ) : ℝ :=
  if 2 ∣ D then 12.823642
  else if N.factorization 2 = 0 then 15.625
  else if N.factorization 2 = 1 then 14.22431
  else if N.factorization 2 = 2 then 13.1952
  else 13.3491

/-! ## The three hypotheses -/

/-- EMW Theorem 1.1 (`I:main`). -/
def EMW_main : Prop :=
  ∀ n d : ℕ, 0 < d → d < n → (n - d).Powerful → n.Powerful → (n + d).Powerful → 3 ≤ d

/-- EMW Theorem 15.3 (`A:progression`) on the interval `b = √3`. -/
def EMW_progression_sqrt3 : Prop :=
  ∀ N D : ℕ, 0 < D → D < N → N.Coprime D →
    A * Real.log N + A0 * Real.log (Wstar N / N)
      < C2 N D + Y * Real.log (P N) + R / 2 * Real.log (P (N ^ 2 - D ^ 2))
        + 5 * R / 6 * Real.log D

/-- Theorem B of PROOF.md: the finite computation. -/
def TheoremB : Prop :=
  ∀ N : ℕ, 3 ≤ N → Odd N → N.Powerful → N * oddExpPart N ^ 3 ≤ 2 ^ 132 →
    ¬ ((N - 1) * N * (N + 1)).Powerful

/-! ## Elementary lemmas -/

lemma prod_Ioc_three (n : ℕ) : ∏ x ∈ Finset.Ioc n (n + 3), x = (n + 1) * (n + 2) * (n + 3) := by
  rw [show n + 3 = (n + 2) + 1 by ring, Finset.prod_Ioc_succ_top (by omega),
    Finset.prod_Ioc_succ_top (by omega), show n + 1 = n + 0 + 1 by ring,
    Finset.prod_Ioc_succ_top (by omega), Finset.Ioc_self, Finset.prod_empty]
  ring

lemma powerful_of_mul_left {a b : ℕ} (hab : a.Coprime b) (h : (a * b).Powerful) : a.Powerful := by
  intro p hp
  have hpa : p ∣ a := Nat.dvd_of_mem_primeFactors hp
  have ha0 : a ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  rcases eq_or_ne b 0 with hb | hb
  · subst hb
    have : a = 1 := by simpa using hab
    subst this
    simp at hp
  · have hpab : p ∈ (a * b).primeFactors := by
      rw [Nat.primeFactors_mul ha0 hb]; exact Finset.mem_union_left _ hp
    have hcop : (p ^ 2).Coprime b := Nat.Coprime.pow_left 2 (Nat.Coprime.coprime_dvd_left hpa hab)
    exact hcop.dvd_of_dvd_mul_right (h p hpab)

lemma powerful_of_mul_right {a b : ℕ} (hab : a.Coprime b) (h : (a * b).Powerful) : b.Powerful :=
  powerful_of_mul_left hab.symm (by rwa [mul_comm])

/-- In a powerful number every prime has exponent at least 2. -/
lemma two_le_factorization {m p : ℕ} (hm : m.Powerful) (hp : p ∈ m.primeFactors) :
    2 ≤ m.factorization p :=
  (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization (Nat.mem_primeFactors.mp hp).2.2
    |>.mp (hm p hp)

lemma P_eq_one_of_powerful {m : ℕ} (hm : m.Powerful) : P m = 1 := by
  unfold P
  rw [Finset.filter_false_of_mem, Finset.prod_empty]
  intro p hp
  have := two_le_factorization hm hp
  omega

lemma oddExpPart_dvd_T {m : ℕ} (hm : m.Powerful) : oddExpPart m ∣ T m := by
  unfold oddExpPart T
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, ?_⟩
  have h2 := two_le_factorization hm hp.1
  rcases hp.2 with ⟨k, hk⟩
  omega

lemma T_pos (m : ℕ) : 0 < T m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos

lemma Eplus_pos (m : ℕ) : 0 < Eplus m :=
  Finset.prod_pos fun _ hp =>
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _

/-- `N b^3 ≤ W_*(N)` for powerful `N ≥ 1`. -/
lemma weight_le_Wstar {m : ℕ} (hm : m.Powerful) :
    (m : ℝ) * (oddExpPart m : ℝ) ^ 3 ≤ Wstar m := by
  unfold Wstar
  have hT : (1 : ℝ) ≤ T m := by exact_mod_cast T_pos m
  have hE : (1 : ℝ) ≤ Eplus m := by exact_mod_cast Eplus_pos m
  have hbT : (oddExpPart m : ℝ) ≤ T m := by
    exact_mod_cast Nat.le_of_dvd (T_pos m) (oddExpPart_dvd_T hm)
  have h1 : (oddExpPart m : ℝ) ^ 3 ≤ (T m : ℝ) ^ (3.09 : ℝ) := by
    calc (oddExpPart m : ℝ) ^ 3 ≤ (T m : ℝ) ^ 3 := by gcongr
      _ = (T m : ℝ) ^ (3 : ℝ) := by norm_cast
      _ ≤ (T m : ℝ) ^ (3.09 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h2 : (1 : ℝ) ≤ (Eplus m : ℝ) ^ (1.801 : ℝ) := Real.one_le_rpow hE (by norm_num)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc (m : ℝ) * (oddExpPart m : ℝ) ^ 3 ≤ (m : ℝ) * (T m : ℝ) ^ (3.09 : ℝ) := by gcongr
    _ = (m : ℝ) * (T m : ℝ) ^ (3.09 : ℝ) * 1 := by ring
    _ ≤ _ := by gcongr

lemma Wstar_pos {m : ℕ} (hm : 0 < m) : 0 < Wstar m := by
  unfold Wstar
  have hT : (0 : ℝ) < T m := by exact_mod_cast T_pos m
  have hE : (0 : ℝ) < Eplus m := by exact_mod_cast Eplus_pos m
  have : (0 : ℝ) < m := by exact_mod_cast hm
  positivity

/-! ## The numerical step: `A₀ log W < 15.625` forces `W < 2^132` -/

lemma A_eq : A = 2 - 19 * √3 / 18 := by
  have hs : (0 : ℝ) < √3 := by positivity
  have hs2 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  unfold A Y R bI
  field_simp
  nlinarith [hs2]

lemma A_gt : (0.171724 : ℝ) < A := by
  have hs : √3 < 1.7320509 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [A_eq]; linarith

lemma key_bound : (15.625 : ℝ) < A * (132 * Real.log 2) := by
  have h2 := Real.log_two_gt_d9
  have hA := A_gt
  nlinarith

lemma height_bound {W : ℝ} (hW : 0 < W) (h : A * Real.log W < 15.625) : W < 2 ^ 132 := by
  have hA : 0 < A := lt_trans (by norm_num) A_gt
  have hlt : Real.log W < 132 * Real.log 2 := by
    by_contra hc
    have hc' : 132 * Real.log 2 ≤ Real.log W := le_of_not_gt hc
    have := mul_le_mul_of_nonneg_left hc' hA.le
    linarith [key_bound]
  have hlog : Real.log W < Real.log ((2 : ℝ) ^ (132 : ℕ)) := by
    rw [Real.log_pow]; exact_mod_cast hlt
  exact (Real.log_lt_log_iff hW (by positivity)).mp hlog

/-! ## The theorem -/

theorem erdos_137_k3 (h1 : EMW_main) (h2 : EMW_progression_sqrt3) (h3 : TheoremB) :
    ∀ n : ℕ, ¬ (∏ x ∈ Finset.Ioc n (n + 3), x).Powerful := by
  intro n hpow
  rw [prod_Ioc_three] at hpow
  -- consecutive integers are coprime
  have c12 : (n + 1).Coprime (n + 2) :=
    (Nat.coprime_self_add_right (m := n + 1) (n := 1)).mpr (Nat.coprime_one_right _)
  have c23 : (n + 2).Coprime (n + 3) :=
    (Nat.coprime_self_add_right (m := n + 2) (n := 1)).mpr (Nat.coprime_one_right _)
  rcases Nat.even_or_odd n with hn | hn
  · -- N = n + 2 even: all three factors are powerful, contradicting EMW Theorem 1.1 (d = 1)
    have c13 : (n + 1).Coprime (n + 3) := by
      have hodd : Odd (n + 1) := hn.add_one
      have : (n + 1).Coprime 2 := Nat.coprime_two_right.mpr hodd
      simpa [show n + 3 = 2 + (n + 1) by ring, Nat.coprime_add_self_right] using this
    have p1 : (n + 1).Powerful :=
      powerful_of_mul_left (Nat.Coprime.mul_right c12 c13) (by rwa [← mul_assoc])
    have p2 : (n + 2).Powerful :=
      powerful_of_mul_left (Nat.Coprime.mul_right c12.symm c23)
        (by rw [show (n + 2) * ((n + 1) * (n + 3)) = (n + 1) * (n + 2) * (n + 3) by ring]; exact hpow)
    have p3 : (n + 3).Powerful :=
      powerful_of_mul_right (Nat.Coprime.mul_left c13 c23) hpow
    have := h1 (n + 2) 1 one_pos (by omega) (by simpa using p1) p2 (by simpa using p3)
    omega
  · -- N = n + 2 odd
    set N := n + 2 with hNdef
    have hNodd : Odd N := hn.add_even even_two
    have hN3 : 3 ≤ N := by
      rcases hn with ⟨k, hk⟩; omega
    have c13' : N.Coprime ((n + 1) * (n + 3)) := Nat.Coprime.mul_right c12.symm c23
    have pN : N.Powerful :=
      powerful_of_mul_left c13'
        (by rw [show N * ((n + 1) * (n + 3)) = (n + 1) * N * (n + 3) by ring]; exact hpow)
    have hsq : N ^ 2 - 1 ^ 2 = (n + 1) * (n + 3) := by
      rw [hNdef]; ring_nf; omega
    have pSq : (N ^ 2 - 1 ^ 2).Powerful := by
      rw [hsq]
      exact powerful_of_mul_right c13'
        (by rw [show N * ((n + 1) * (n + 3)) = (n + 1) * N * (n + 3) by ring]; exact hpow)
    -- EMW Theorem 15.3 with D = 1
    have hE := h2 N 1 one_pos (by omega) (Nat.coprime_one_right N)
    have hC : C2 N 1 = 15.625 := by
      have h2N : N.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd])
      simp [C2, h2N]
    rw [hC, P_eq_one_of_powerful pN, P_eq_one_of_powerful pSq] at hE
    simp only [Nat.cast_one, Real.log_one, mul_zero, add_zero] at hE
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hWpos := Wstar_pos (by omega : 0 < N)
    have hsum : A * Real.log (Wstar N) < 15.625 := by
      rw [Real.log_div hWpos.ne' hNpos.ne', show A0 = A from rfl] at hE
      linarith
    have hW := height_bound hWpos hsum
    have hb : (N : ℝ) * (oddExpPart N : ℝ) ^ 3 < 2 ^ 132 := lt_of_le_of_lt (weight_le_Wstar pN) hW
    have hbN : N * oddExpPart N ^ 3 ≤ 2 ^ 132 := by
      have : N * oddExpPart N ^ 3 < 2 ^ 132 := by exact_mod_cast hb
      exact this.le
    apply h3 N hN3 hNodd pN hbN
    rw [show N - 1 = n + 1 by omega, show N + 1 = n + 3 by omega]
    exact hpow

end Erdos137K3

-- The axioms used: only the standard ones (the EMW theorems and Theorem B are hypotheses).
#print axioms Erdos137K3.erdos_137_k3
