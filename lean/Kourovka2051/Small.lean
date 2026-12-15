module

public import Kourovka2051.Cert0
public import Kourovka2051.Cert1
public import Kourovka2051.Cert2
public import Kourovka2051.Cert3
public import Kourovka2051.Cert4

@[expose] public section

/-!
# Every odd `t` with `3 < t < 10 ^ 5` is a class number

Each odd `t` with `5 ≤ t < 100005` has a Frobenius certificate `(d, r)` (`exists_group_of_frob`),
checked by the kernel in ten packed chunks of 5000 targets (`Kourovka2051.Certs.chunk_k_ok`).
-/

namespace Kourovka2051

/-- A chunk of certificates covers every odd target in its range. -/
lemma of_chunk {n t₀ p : ℕ} (h : packOK n t₀ p = true) (ht₀ : t₀ % 2 = 1) (t : ℕ) (ht : Odd t)
    (h1 : t₀ ≤ t) (h2 : t < t₀ + 2 * n) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t := by
  have hodd := Nat.odd_iff.mp ht
  have := packOK_sound n t₀ p h (Nat.odd_iff.mpr ht₀) ((t - t₀) / 2) (by omega)
  rwa [show t₀ + 2 * ((t - t₀) / 2) = t by omega] at this

/-- **Kourovka Notebook Problem 20.51 for `t < 10 ^ 5`.** Every odd `t` with `3 < t < 10 ^ 5` is
the number of conjugacy classes of a finite non-abelian group of odd order. -/
theorem kourovka_20_51_small : ∀ t > 3, t < 10 ^ 5 → Odd t →
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t := by
  intro t ht3 htN hodd
  have h5 : 5 ≤ t := by have := Nat.odd_iff.mp hodd; omega
  obtain ⟨k, hk⟩ : ∃ k, k = (t - 5) / 10000 := ⟨_, rfl⟩
  have hk10 : k < 10 := by norm_num at htN; omega
  interval_cases k
  · exact of_chunk Certs.chunk_0_ok rfl t hodd (by omega) (by omega)
  · exact of_chunk Certs.chunk_1_ok rfl t hodd (by omega) (by omega)
  · exact of_chunk Certs.chunk_2_ok rfl t hodd (by omega) (by omega)
  · exact of_chunk Certs.chunk_3_ok rfl t hodd (by omega) (by omega)
  · exact of_chunk Certs.chunk_4_ok rfl t hodd (by omega) (by omega)
  · exact of_chunk Certs.chunk_5_ok rfl t hodd (by omega) (by omega)
  · exact of_chunk Certs.chunk_6_ok rfl t hodd (by omega) (by omega)
  · exact of_chunk Certs.chunk_7_ok rfl t hodd (by omega) (by omega)
  · exact of_chunk Certs.chunk_8_ok rfl t hodd (by omega) (by omega)
  · exact of_chunk Certs.chunk_9_ok rfl t hodd (by omega) (by omega)

end Kourovka2051
