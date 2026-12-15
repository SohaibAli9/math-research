module

public import Mathlib

@[expose] public section

/-!
# The arithmetic core

`arith_core` solves `s A + 8 B = t + 16 ((s + 8) i + s j)` with `s = v ^ 2 + v + 1`, `3 ∣ v`
and `i, j < M`, under crude size conditions on `A`. `exists_solution` chooses the sizes
`n₁, n₂, P` of the construction for every odd `t ≥ 9 ^ T` with `T ≥ 10 ^ 10`, so that the class number
`s A + 8 B` of the unprogrammed group can be lowered to exactly `t`.
-/

namespace Kourovka2051

/-- With `3 ∣ v`, the values `v ^ 2 + v + 1` cover every odd class mod `16`. -/
lemma res16 : ∀ a < 16, a % 2 = 1 → ∀ τ < 16, τ % 2 = 1 →
    ∃ v₀ < 48, v₀ % 3 = 0 ∧ (v₀ ^ 2 + v₀ + 1) * a % 16 = τ := by
  decide +kernel

/-- **The arithmetic core.** -/
theorem arith_core (A B t M V Q : ℕ) (hA : Odd A) (hB : B ≤ A) (ht : Odd t) (hV : 48 ≤ V)
    (hVM : 14 * A ≤ V * M) (htV : A * (V ^ 2 + V + 1) ≤ t) (htQ : 2 * t ≤ Q ^ 2 * A)
    (hQM : 2 * ((Q + 96) ^ 2 + 8) ≤ M) (hQA : 32 * ((Q + 96) ^ 2 + 8) ≤ A) :
    ∃ v, 3 ∣ v ∧ 48 ≤ v ∧ ∃ i j, i < M ∧ j < M ∧
      (v ^ 2 + v + 1) * A + 8 * B =
        t + 16 * ((v ^ 2 + v + 1 + 8) * i + (v ^ 2 + v + 1) * j) := by
  classical
  have hA1 : A % 2 = 1 := Nat.odd_iff.mp hA
  have ht1 : t % 2 = 1 := Nat.odd_iff.mp ht
  obtain ⟨v₀, hv₀, hv₀3, hv₀m⟩ := res16 (A % 16) (Nat.mod_lt _ (by norm_num)) (by omega)
    ((t + 8 * B) % 16) (Nat.mod_lt _ (by norm_num)) (by omega)
  obtain ⟨sf, hsf⟩ : ∃ sf : ℕ → ℕ, ∀ k, sf k = (v₀ + 48 * k) ^ 2 + (v₀ + 48 * k) + 1 :=
    ⟨_, fun _ => rfl⟩
  -- every candidate has the right residue mod `16`
  have hmod : ∀ k, (sf k * A + 8 * B) % 16 = t % 16 := by
    intro k
    have e : sf k * A = (v₀ ^ 2 + v₀ + 1) * A + 16 * (3 * k * (2 * v₀ + 48 * k + 1) * A) := by
      rw [hsf]; ring
    have h1 : sf k * A % 16 = (v₀ ^ 2 + v₀ + 1) * (A % 16) % 16 := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mul_mod, Nat.mul_mod (v₀ ^ 2 + v₀ + 1) (A % 16),
        Nat.mod_mod]
    generalize sf k * A = X at h1 ⊢
    generalize (v₀ ^ 2 + v₀ + 1) * (A % 16) = Y at h1 hv₀m
    omega
  -- a good candidate exists
  have hvQ : Q ≤ v₀ + 48 * (Q / 48 + 1) := by omega
  obtain ⟨kg, hkg⟩ : ∃ kg, kg = Q / 48 + 1 := ⟨_, rfl⟩
  have hgk : t + 16 * (sf kg * (sf kg + 8)) ≤ sf kg * A := by
    have hvQ' : v₀ + 48 * kg ≤ Q + 95 := by omega
    have hvQ'' : Q ≤ v₀ + 48 * kg := by omega
    have hsle : sf kg ≤ (Q + 96) ^ 2 := by
      rw [hsf]
      have := Nat.pow_le_pow_left hvQ' 2
      have e : (Q + 96) ^ 2 = (Q + 95) ^ 2 + 2 * (Q + 95) + 1 := by ring
      omega
    have hQs : Q ^ 2 ≤ sf kg := by
      rw [hsf]
      have := Nat.pow_le_pow_left hvQ'' 2
      omega
    have h2t : 2 * t ≤ sf kg * A := le_trans htQ (Nat.mul_le_mul_right A hQs)
    have h32 : 32 * (sf kg * (sf kg + 8)) ≤ sf kg * A := by
      calc 32 * (sf kg * (sf kg + 8)) = sf kg * (32 * (sf kg + 8)) := by ring
        _ ≤ sf kg * A := Nat.mul_le_mul_left _ (le_trans (by omega) hQA)
    generalize sf kg * A = X at h2t h32 ⊢
    generalize sf kg * (sf kg + 8) = Y at h32 ⊢
    omega
  have hgood : ∃ k, t + 16 * (sf k * (sf k + 8)) ≤ sf k * A := ⟨_, hgk⟩
  -- the first good candidate is not the zeroth
  have hfind : Nat.find hgood ≠ 0 := by
    intro h0
    have hs := Nat.find_spec hgood
    rw [h0] at hs
    have hs0 : sf 0 ≤ 2257 := by
      rw [hsf]
      have := Nat.pow_le_pow_left (show v₀ ≤ 47 by omega) 2
      norm_num at this ⊢
      omega
    have hV2 : 2353 ≤ V ^ 2 + V + 1 := by
      have := Nat.pow_le_pow_left hV 2
      norm_num at this
      omega
    have h1 : sf 0 * A ≤ 2257 * A := Nat.mul_le_mul_right A hs0
    have h2 : A * 2353 ≤ A * (V ^ 2 + V + 1) := Nat.mul_le_mul_left A hV2
    generalize sf 0 * A = X at hs h1
    generalize A * (V ^ 2 + V + 1) = Y at h2 htV
    generalize sf 0 * (sf 0 + 8) = Z at hs
    omega
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hgood = k + 1 := ⟨Nat.find hgood - 1, by omega⟩
  have hG : t + 16 * (sf (k + 1) * (sf (k + 1) + 8)) ≤ sf (k + 1) * A :=
    hk ▸ Nat.find_spec hgood
  have hNG : ¬ t + 16 * (sf k * (sf k + 8)) ≤ sf k * A := Nat.find_min hgood (by omega)
  have hle : k + 1 ≤ kg := hk ▸ Nat.find_min' hgood hgk
  -- the chosen candidate
  obtain ⟨v', hv'⟩ : ∃ v', v' = v₀ + 48 * k := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = v' + 48 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = v ^ 2 + v + 1 := ⟨_, rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s', s' = v' ^ 2 + v' + 1 := ⟨_, rfl⟩
  have hsk : sf (k + 1) = s := by rw [hsf, hs, hv, hv']; ring
  have hsk' : sf k = s' := by rw [hsf, hs', hv']
  rw [hsk] at hG
  rw [hsk'] at hNG
  have hmod' := hmod (k + 1)
  rw [hsk] at hmod'
  have hvQ' : v ≤ Q + 95 := by omega
  have hsQ : s ≤ (Q + 96) ^ 2 := by
    have := Nat.pow_le_pow_left hvQ' 2
    have e : (Q + 96) ^ 2 = (Q + 95) ^ 2 + 2 * (Q + 95) + 1 := by ring
    rw [hs]
    omega
  have hsM : 2 * (s + 8) ≤ M := le_trans (by omega) hQM
  have hs1 : 1 ≤ s := by omega
  -- `V < v`
  have hVv : V < v := by
    by_contra h
    have h' : v ≤ V := by omega
    have h1 : s ≤ V ^ 2 + V + 1 := by
      have := Nat.pow_le_pow_left h' 2
      rw [hs]; omega
    have h2 : s * A ≤ A * (V ^ 2 + V + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left A h1
    have h3 : 1 ≤ s * (s + 8) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    generalize s * A = X at hG h2
    generalize A * (V ^ 2 + V + 1) = Y at h2 htV
    generalize s * (s + 8) = Z at hG h3
    omega
  -- the excess `D`
  obtain ⟨D, hD⟩ : ∃ D, s * A + 8 * B = t + 16 * D := by
    refine ⟨(s * A + 8 * B - t) / 16, ?_⟩
    generalize s * A = X at hG hmod' ⊢
    generalize s * (s + 8) = Z at hG
    omega
  have hDlo : s * (s + 8) ≤ D := by
    generalize s * A = X at hG hD
    generalize s * (s + 8) = Z at hG ⊢
    omega
  have hDhi : D < s * M := by
    have f1 : s * A = s' * A + 96 * (v' * A) + 2352 * A := by
      rw [hs, hs', hv]; ring
    have f2 : s' * (s' + 8) ≤ s * (s + 8) := by
      have : s' ≤ s := by
        have := Nat.pow_le_pow_left (show v' ≤ v by omega) 2
        rw [hs, hs']; omega
      exact Nat.mul_le_mul this (by omega)
    have f6 : 2 * (s * (s + 8)) ≤ s * M := by
      calc 2 * (s * (s + 8)) = s * (2 * (s + 8)) := by ring
        _ ≤ s * M := Nat.mul_le_mul_left _ hsM
    have f7 : 14 * (v' * A) + 672 * A ≤ s * M := by
      have hvV : v * V ≤ s := by
        have := Nat.mul_le_mul_left v (le_of_lt hVv)
        have e : v * v = v ^ 2 := (sq v).symm
        rw [hs]; omega
      calc 14 * (v' * A) + 672 * A = v * (14 * A) := by rw [hv]; ring
        _ ≤ v * (V * M) := Nat.mul_le_mul_left _ hVM
        _ = (v * V) * M := by ring
        _ ≤ s * M := Nat.mul_le_mul_right _ hvV
    generalize s * A = X at hD f1
    generalize s' * A = X' at hNG f1
    generalize v' * A = Y at f1 f7
    generalize s * (s + 8) = Z at f2 f6
    generalize s' * (s' + 8) = Z' at hNG f2
    generalize s * M = W at f6 f7 ⊢
    omega
  -- solve `(s + 8) i + s j = D`
  have hs_odd : Odd s := by
    have h := (Nat.even_mul_succ_self v).add_one
    rw [show v * (v + 1) + 1 = s by rw [hs]; ring] at h
    exact h
  have hcop : Nat.Coprime 8 s := by
    have := Nat.Coprime.pow_left 3 (Nat.coprime_two_left.mpr hs_odd)
    simpa using this
  obtain ⟨i, hi, him⟩ := Nat.exists_mul_mod_eq_of_coprime D hcop (by omega)
  have hle' : (s + 8) * i ≤ D := by
    have : (s + 8) * i ≤ (s + 8) * s := Nat.mul_le_mul_left _ (le_of_lt hi)
    calc (s + 8) * i ≤ (s + 8) * s := this
      _ = s * (s + 8) := by ring
      _ ≤ D := hDlo
  have hdiv : s ∣ D - (s + 8) * i := by
    apply Nat.dvd_of_mod_eq_zero
    apply Nat.sub_mod_eq_zero_of_mod_eq
    rw [show (s + 8) * i = 8 * i + i * s by ring, Nat.add_mul_mod_self_right, him]
  obtain ⟨j, hj⟩ := hdiv
  refine ⟨v, by omega, by omega, i, j, by omega, ?_, ?_⟩
  · have h1 : s * j ≤ D := by omega
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 hDhi)
  · rw [← hs, hD]
    congr 1
    generalize (s + 8) * i = I at hle' hj ⊢
    generalize s * j = J at hj ⊢
    omega

/-! ### Choice of the sizes -/

/-- Size of the programmable block of the construction (rows and columns are one more). -/
def Rsz (n₁ n₂ : ℕ) : ℕ := 2 ^ (4 + n₁) * (2 * (4 + n₁)) + 2 ^ n₂ * (2 * n₂)

lemma big_pow (n : ℕ) (hn : 16 ≤ n) : 960 * (n + 5) ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma sq_bound (Q : ℕ) (hQ : 1 ≤ Q) : (Q + 96) ^ 2 + 8 ≤ 9417 * Q ^ 2 := by
  have h1 : Q ≤ Q ^ 2 := Nat.le_self_pow (by norm_num) Q
  have h2 : 1 ≤ Q ^ 2 := Nat.one_le_pow _ _ hQ
  have e : (Q + 96) ^ 2 = Q ^ 2 + 192 * Q + 9216 := by ring
  omega

/-- The programmable block is small compared with `2 ^ (n₁ + n₂)`. -/
lemma Rsz_small (n : ℕ) (hn : 32 ≤ n) :
    27 * Rsz (n - n / 2) (n / 2) + 14 * (n + 5) + 90 ≤ 2 ^ n := by
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = n - n / 2 := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ = n / 2 := ⟨_, rfl⟩
  rw [← hn₁, ← hn₂]
  have hn12 : n = n₁ + n₂ := by omega
  obtain ⟨p₁, hp₁⟩ : ∃ p₁, p₁ = 2 ^ n₁ := ⟨_, rfl⟩
  obtain ⟨p₂, hp₂⟩ : ∃ p₂, p₂ = 2 ^ n₂ := ⟨_, rfl⟩
  have hK : 2 ^ n = p₁ * p₂ := by rw [hn12, pow_add, hp₁, hp₂]
  have e1 : Rsz n₁ n₂ = 128 * p₁ + 32 * (p₁ * n₁) + 2 * (p₂ * n₂) := by
    simp only [Rsz, pow_add, hp₁, hp₂]; ring
  have hp1 : 1 ≤ p₁ := hp₁ ▸ Nat.one_le_two_pow
  have h21 : p₂ ≤ p₁ := hp₁ ▸ hp₂ ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have f1 : p₁ * n₁ ≤ p₁ * n₂ + p₁ := by
    have := Nat.mul_le_mul_left p₁ (show n₁ ≤ n₂ + 1 by omega)
    rw [mul_add, mul_one] at this; exact this
  have f2 : p₂ * n₂ ≤ p₁ * n₂ := Nat.mul_le_mul_right n₂ h21
  have f3 : n₂ ≤ p₁ * n₂ := Nat.le_mul_of_pos_left n₂ hp1
  have f4 : p₁ * (960 * (n₂ + 5)) ≤ p₁ * p₂ :=
    Nat.mul_le_mul_left p₁ (hp₂ ▸ big_pow n₂ (by omega))
  have f4' : p₁ * (960 * (n₂ + 5)) = 960 * (p₁ * n₂) + 4800 * p₁ := by ring
  rw [hK, e1]
  generalize p₁ * n₁ = z at f1 ⊢
  generalize p₂ * n₂ = w at f2 ⊢
  generalize p₁ * n₂ = y at f1 f2 f3 f4'
  generalize p₁ * p₂ = K at f4 ⊢
  omega

/-- **Choice of the sizes.** For odd `t ≥ 9 ^ T` with `T ≥ 10 ^ 10` there are sizes `n₁, n₂, P` such that
every `A, B` in the range of the construction lead to a solution of the class equation. -/
theorem exists_solution (T t : ℕ) (hT : 10 ^ 10 ≤ T) (ht : 9 ^ T ≤ t) (hodd : Odd t) :
    ∃ n₁ n₂ P, 16 ≤ n₂ ∧ ∀ A B, Odd A → B ≤ A →
      3 ^ (2 * (2 ^ (n₁ + n₂) + P + Rsz n₁ n₂)) ≤ A →
      A ≤ 3 ^ (n₁ + n₂ + 5 + 2 * (2 ^ (n₁ + n₂) + P + Rsz n₁ n₂)) →
      ∃ v, 3 ∣ v ∧ 48 ≤ v ∧ ∃ i j, i < 9 ^ 2 ^ (n₁ + n₂) ∧ j < 9 ^ 2 ^ (n₁ + n₂) ∧
        (v ^ 2 + v + 1) * A + 8 * B =
          t + 16 * ((v ^ 2 + v + 1 + 8) * i + (v ^ 2 + v + 1) * j) := by
  have ht0 : t ≠ 0 := (lt_of_lt_of_le (pow_pos (by norm_num) _) ht).ne'
  obtain ⟨E, hE⟩ : ∃ E, E = Nat.log 3 t := ⟨_, rfl⟩
  have hE1 : 3 ^ E ≤ t := hE ▸ Nat.pow_log_le_self 3 ht0
  have hE2 : t < 3 ^ (E + 1) := hE ▸ Nat.lt_pow_succ_log_self (by norm_num) t
  have h9 : (9 : ℕ) ^ T = 3 ^ (2 * T) := by rw [pow_mul]; norm_num
  have hEbig' : 2 * T ≤ E := hE ▸ Nat.le_log_of_pow_le (by norm_num) (h9 ▸ ht)
  have hT' : 10000000000 ≤ T := by norm_num at hT; exact hT
  have hEbig : 20000000000 ≤ E := by omega
  obtain ⟨X, hX⟩ : ∃ X, X = 9 * E / 20 := ⟨_, rfl⟩
  have hX0 : X ≠ 0 := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = Nat.log 2 X := ⟨_, rfl⟩
  have hK1 : 2 ^ n ≤ X := hn ▸ Nat.pow_log_le_self 2 hX0
  have hK2 : X < 2 ^ (n + 1) := hn ▸ Nat.lt_pow_succ_log_self (by norm_num) X
  have hn32 : 32 ≤ n := hn ▸ Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hR := Rsz_small n hn32
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = n - n / 2 := ⟨_, rfl⟩
  obtain ⟨n₂, hn₂⟩ : ∃ n₂, n₂ = n / 2 := ⟨_, rfl⟩
  rw [← hn₁, ← hn₂] at hR
  have hn12 : n₁ + n₂ = n := by omega
  obtain ⟨K, hK⟩ : ∃ K, K = 2 ^ n := ⟨_, rfl⟩
  rw [pow_succ, ← hK] at hK2
  rw [← hK] at hK1 hR
  obtain ⟨R, hRd⟩ : ∃ R, R = Rsz n₁ n₂ := ⟨_, rfl⟩
  rw [← hRd] at hR
  obtain ⟨m, hm⟩ : ∃ m, m = (E + 4 * K - 3 * (n + 5) - 15) / 6 := ⟨_, rfl⟩
  have hmK : K + R ≤ m := by omega
  refine ⟨n₁, n₂, m - K - R, by omega, ?_⟩
  intro A B hA hB hA1 hA2
  have hmm : 2 ^ (n₁ + n₂) + (m - K - R) + Rsz n₁ n₂ = m := by
    rw [hn12, ← hK, ← hRd]; omega
  rw [hmm] at hA1 hA2
  rw [hn12] at hA2 ⊢
  rw [← hK]
  obtain ⟨α, hα⟩ : ∃ α, α = 2 * m + (n + 5) + 7 - 2 * K := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (E + 3 - 2 * m) / 2 := ⟨_, rfl⟩
  have ha : 4 ≤ α := by omega
  have hb : 2 * m + (n + 5) + 3 ≤ α + 2 * K := by omega
  have hc : 2 * m + (n + 5) + 1 + 2 * α ≤ E := by omega
  have hd : E + 2 ≤ 2 * β + 2 * m := by omega
  have he : 2 * β + 9 ≤ 2 * K := by omega
  have hf : 2 * β + 12 ≤ 2 * m := by omega
  have hM : (9 : ℕ) ^ K = 3 ^ (2 * K) := by rw [pow_mul]; norm_num
  have p3 : ∀ x y, x ≤ y → (3 : ℕ) ^ x ≤ 3 ^ y := fun x y h => Nat.pow_le_pow_right (by norm_num) h
  have hQ1 : 1 ≤ 3 ^ β := Nat.one_le_pow _ _ (by norm_num)
  have hQb := sq_bound (3 ^ β) hQ1
  refine arith_core A B t (9 ^ K) (3 ^ α) (3 ^ β) hA hB hodd ?_ ?_ ?_ ?_ ?_ ?_
  · calc 48 ≤ 3 ^ 4 := by norm_num
      _ ≤ 3 ^ α := p3 _ _ ha
  · rw [hM, ← pow_add]
    calc 14 * A ≤ 27 * 3 ^ (n + 5 + 2 * m) := by omega
      _ = 3 ^ (2 * m + (n + 5) + 3) := by ring
      _ ≤ 3 ^ (α + 2 * K) := p3 _ _ hb
  · have hV1 : 1 ≤ 3 ^ α := Nat.one_le_pow _ _ (by norm_num)
    have hV2 : (3 : ℕ) ^ α ≤ (3 ^ α) ^ 2 := Nat.le_self_pow (by norm_num) _
    have hV3 : 1 ≤ ((3 : ℕ) ^ α) ^ 2 := Nat.one_le_pow _ _ hV1
    calc A * ((3 ^ α) ^ 2 + 3 ^ α + 1) ≤ 3 ^ (n + 5 + 2 * m) * (3 * (3 ^ α) ^ 2) :=
          Nat.mul_le_mul hA2 (by omega)
      _ = 3 ^ (2 * m + (n + 5) + 1 + 2 * α) := by ring
      _ ≤ 3 ^ E := p3 _ _ hc
      _ ≤ t := hE1
  · calc 2 * t ≤ 3 * 3 ^ (E + 1) := by omega
      _ = 3 ^ (E + 2) := by ring
      _ ≤ 3 ^ (2 * β + 2 * m) := p3 _ _ hd
      _ = (3 ^ β) ^ 2 * 3 ^ (2 * m) := by ring
      _ ≤ (3 ^ β) ^ 2 * A := Nat.mul_le_mul_left _ hA1
  · rw [hM]
    calc 2 * ((3 ^ β + 96) ^ 2 + 8) ≤ 3 ^ 9 * (3 ^ β) ^ 2 := by norm_num; omega
      _ = 3 ^ (2 * β + 9) := by ring
      _ ≤ 3 ^ (2 * K) := p3 _ _ he
  · calc 32 * ((3 ^ β + 96) ^ 2 + 8) ≤ 3 ^ 12 * (3 ^ β) ^ 2 := by norm_num; omega
      _ = 3 ^ (2 * β + 12) := by ring
      _ ≤ 3 ^ (2 * m) := p3 _ _ hf
      _ ≤ A := hA1

end Kourovka2051
