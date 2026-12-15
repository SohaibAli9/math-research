module

public import SemiClifford4Q.TheoremB
public import SemiClifford4Q.CGK
public import SemiClifford4Q.LemmaP
public import SemiClifford4Q.Patterns

@[expose] public section

/-!
# Main results

The target statements of `ChallengeSemiClifford4Q.lean`, verbatim, with their proofs.
-/

namespace SemiClifford4Q

/-- **Theorem B, core.** If `U` is unitary and `U 𝒜_S U† = 𝒜_T`, then every correction
`U P_v U†` maps `𝒜_T` onto itself. -/
theorem corrections_preserve_algebra {n : ℕ} {U : Op n} (hU : U ∈ unitary (Op n))
    {S T : Submodule (ZMod 2) (Label n)} (hST : MapsAlg U S T) (v : Label n) :
    MapsAlg (U * pauli n v * star U) T T :=
  corrections_preserve_algebra' hU hST v

/-- **Theorem B, `ℱ(n_c, n - n_c)` version.** Every correction of a gate in
`ℱ(n_c, n - n_c) ∩ 𝒞_{k+2}(n)` lies in `ℱ(n_c, n - n_c) ∩ 𝒞_{k+1}(n)`. With `n = 4`, `n_c = 2`
this is the closure of `ℱ(2,2)` under corrections used in the induction of Theorem E. -/
theorem correction_mem_controlFamily {n nc k : ℕ} {U : Op n} (hU : U ∈ hierarchy n (k + 2))
    (hF : U ∈ controlFamily n nc) (v : Label n) :
    U * pauli n v * star U ∈ hierarchy n (k + 1) ∧
      U * pauli n v * star U ∈ controlFamily n nc :=
  correction_mem_controlFamily' hU hF v

/-- **Theorem B, GSC version.** Every correction of a GSC gate in `𝒞_{k+2}(n)` is a GSC gate
in `𝒞_{k+1}(n)`. -/
theorem correction_isGSC {n k : ℕ} {U : Op n} (hU : U ∈ hierarchy n (k + 2)) (hG : IsGSC U)
    (v : Label n) :
    U * pauli n v * star U ∈ hierarchy n (k + 1) ∧ IsGSC (U * pauli n v * star U) :=
  correction_isGSC' hU hG v

/-- **Phase gates in the one-qubit hierarchy** (Cui, Gottesman and Krishna). For `k ≥ 1`,
`diag(1, λ) ∈ 𝒞_k(1)` iff `λ^{2^k} = 1`. This is the input to Lemma M(c): a non-Clifford block
angle of a gate in `𝒞_k` lies in `μ_{2^{k-1}} \ μ_4`. -/
theorem diagPhase_mem_hierarchy_iff (k : ℕ) (hk : 1 ≤ k) (lam : ℂ) :
    diagPhase lam ∈ hierarchy 1 k ↔ lam ^ (2 ^ k) = 1 :=
  diagPhase_mem_hierarchy_iff' k hk lam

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

end SemiClifford4Q
