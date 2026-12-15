module

public import SemiClifford4Q.LemmaP
public import SemiClifford4Q.Patterns
public import SemiClifford4Q.LemmaF

@[expose] public section

/-!
# Main results

The target statements of `ChallengeSemiClifford4Q.lean`, verbatim, with their proofs.
-/

namespace SemiClifford4Q

/-- **Lemma P, angle-free part** (all `n`). Let `|a| = |b| = 1` with `a, b ∉ μ_4`, and let
`p = 0`, `q = 0` or `p ≠ q`. The GSC pairs of `rot(P_p, a) P_w rot(P_q, b)†` are exactly the
`(L, L)` with `L` Lagrangian and `p, q ∈ L`. In particular they do not depend on the angles. -/
theorem lemmaP_angle_free {n : ℕ} {p q w : Label n} (hpq : p = 0 ∨ q = 0 ∨ p ≠ q) {a b : ℂ}
    (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1) (hb : b * star b = 1) (hb4 : b ^ 4 ≠ 1)
    (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot q b)) ↔
      IsLagrangian L ∧ p ∈ L ∧ q ∈ L ∧ M = L :=
  lemmaP_angle_free' hpq ha ha4 hb hb4 L M

/-- **Lemma P, anticommuting labels** (all `n`). If `P_p` and `P_q` anticommute and
`|a| = |b| = 1` with `a, b ∉ μ_4`, then `rot(P_p, a) P_w rot(P_q, b)†` has no GSC pair. -/
theorem lemmaP_anticomm {n : ℕ} {p q w : Label n} (h : omega p q = 1) {a b : ℂ}
    (ha : a * star a = 1) (ha4 : a ^ 4 ≠ 1) (hb : b * star b = 1) (hb4 : b ^ 4 ≠ 1) :
    gscPairs (rot p a * pauli n w * star (rot q b)) = ∅ :=
  lemmaP_anticomm' h ha ha4 hb hb4

/-- **Lemma P, same label, `ν ∈ μ_2`** (all `n`). Put `ν = a b̄` if `P_w` commutes with `P_p`
and `ν = a b` otherwise. If `ν^2 = 1`, the GSC pairs of `rot(P_p, a) P_w rot(P_p, b)†` are all
`(L, L)` with `L` Lagrangian. -/
theorem lemmaP_same_label_mu2 {n : ℕ} {p w : Label n} {a b ν : ℂ} (hb : b * star b = 1)
    (hν : ν = if omega w p = 0 then a * star b else a * b) (hν2 : ν ^ 2 = 1)
    (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot p b)) ↔ IsLagrangian L ∧ M = L :=
  lemmaP_same_label_mu2' hb hν hν2 L M

/-- **Lemma P, same label, `ν ∈ μ_4 \ μ_2`** (all `n`). With `ν` as above and `|a| = |b| = 1`,
if `ν^2 = -1`, the GSC pairs of `rot(P_p, a) P_w rot(P_p, b)†` are all `(L, t_p L)` with `L`
Lagrangian, where `t_p(v) = v + ω(v, p) p` is the transvection. -/
theorem lemmaP_same_label_mu4 {n : ℕ} {p w : Label n} {a b ν : ℂ} (ha : a * star a = 1)
    (hb : b * star b = 1) (hν : ν = if omega w p = 0 then a * star b else a * b)
    (hν2 : ν ^ 2 = -1) (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot p b)) ↔
      IsLagrangian L ∧ (M : Set (Label n)) = transvection p '' (L : Set (Label n)) :=
  lemmaP_same_label_mu4' ha hb hν hν2 L M

/-- **Lemma P, same label, `ν ∉ μ_4`** (all `n`). With `ν` as above and `|a| = |b| = 1`, if
`ν^4 ≠ 1`, the GSC pairs of `rot(P_p, a) P_w rot(P_p, b)†` are the `(L, L)` with `L` Lagrangian
and `p ∈ L`. -/
theorem lemmaP_same_label_generic {n : ℕ} {p w : Label n} {a b ν : ℂ} (ha : a * star a = 1)
    (hb : b * star b = 1) (hν : ν = if omega w p = 0 then a * star b else a * b)
    (hν4 : ν ^ 4 ≠ 1) (L M : Submodule (ZMod 2) (Label n)) :
    (L, M) ∈ gscPairs (rot p a * pauli n w * star (rot p b)) ↔
      IsLagrangian L ∧ p ∈ L ∧ M = L :=
  lemmaP_same_label_generic' ha hb hν hν4 L M

/-- **Pattern realizability.** Let `λ_1, λ_2, λ_3` be `2^K`-th roots of unity outside `μ_4`,
for any `K`. Then there are `32`-nd roots of unity `μ_1, μ_2, μ_3` outside `μ_4` with the same
angle pattern: for all `i, j`, `λ_i λ̄_j ∈ μ_2` iff `μ_i μ̄_j ∈ μ_2`, `λ_i λ̄_j ∈ μ_4` iff
`μ_i μ̄_j ∈ μ_4`, and likewise for `λ_i λ_j` and `μ_i μ_j`. So every pattern of at most three
angles at any level already occurs at level 6. -/
theorem pattern_realizability (K : ℕ) (lam : Fin 3 → ℂ) (hlam : ∀ i, lam i ^ (2 ^ K) = 1)
    (hng : ∀ i, lam i ^ 4 ≠ 1) :
    ∃ mu : Fin 3 → ℂ, (∀ i, mu i ^ 32 = 1) ∧ (∀ i, mu i ^ 4 ≠ 1) ∧ ∀ i j,
      (((lam i * star (lam j)) ^ 2 = 1 ↔ (mu i * star (mu j)) ^ 2 = 1) ∧
        ((lam i * star (lam j)) ^ 4 = 1 ↔ (mu i * star (mu j)) ^ 4 = 1) ∧
        ((lam i * lam j) ^ 2 = 1 ↔ (mu i * mu j) ^ 2 = 1) ∧
        ((lam i * lam j) ^ 4 = 1 ↔ (mu i * mu j) ^ 4 = 1)) :=
  pattern_realizability' K lam hlam hng

/-- **Lemma F, order-three witness** (finite core of Theorem F). If a permutation `π` of
`F_2^3` is not of flag type, then for some `a, b ∈ F_2^3` the product `τ_a t_b = π t_a π⁻¹ t_b` of a
shadow and a translation has order exactly `3`. -/
theorem lemmaF_order_three (π : Equiv.Perm F23) (hπ : ¬ IsFlagType π) :
    ∃ a b : F23, orderOf (shadow π a * transl b) = 3 :=
  lemmaF_order_three' π hπ

/-- **Shadow obstruction** (finite core of Theorem F). If, for every `a ∈ F_2^3`, the
translations `t_b` and the shadow `τ_a = π t_a π⁻¹` lie in a common 2-group of permutations of
`F_2^3`, then `π` is of flag type. -/
theorem shadow_two_group_obstruction (π : Equiv.Perm F23)
    (h : ∀ a : F23, ∃ H : Subgroup (Equiv.Perm F23), IsPGroup 2 H ∧ (∀ b, transl b ∈ H) ∧
      shadow π a ∈ H) :
    IsFlagType π :=
  shadow_two_group_obstruction' π h

/-- **Lemma F, characterization.** A permutation `π` of `F_2^3` is of flag type iff its shadow
group `⟨t_b, π t_a π⁻¹ : a, b ∈ F_2^3⟩` is a 2-group. -/
theorem isFlagType_iff_isPGroup (π : Equiv.Perm F23) :
    IsFlagType π ↔ IsPGroup 2 (Subgroup.closure (Set.range transl ∪ Set.range (shadow π))) :=
  isFlagType_iff_isPGroup' π

end SemiClifford4Q
