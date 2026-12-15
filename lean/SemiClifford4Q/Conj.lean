module

public import SemiClifford4Q.Symplectic

@[expose] public section

/-!
# Conjugation and Pauli algebras

Basic calculus of the conjugation map `A ↦ U A U†` acting on the Pauli algebras `𝒜_S`.
-/

namespace SemiClifford4Q

open Matrix

variable {n : ℕ}

lemma conj_apply (U A : Op n) : conj U A = U * A * star U := by
  simp [conj, mul_assoc]

lemma conj_mul (U V : Op n) : conj (U * V) = conj U ∘ₗ conj V := by
  refine LinearMap.ext fun A => ?_
  simp only [conj_apply, LinearMap.comp_apply, star_mul, mul_assoc]

lemma conj_one : conj (1 : Op n) = LinearMap.id := by
  refine LinearMap.ext fun A => ?_
  simp [conj_apply]

lemma conj_smul (c : ℂ) (hc : c * star c = 1) (U : Op n) : conj (c • U) = conj U := by
  refine LinearMap.ext fun A => ?_
  rw [conj_apply, conj_apply, star_smul, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    smul_smul, mul_comm (star c) c, hc, one_smul]

lemma map_map_conj (U V : Op n) (S : Submodule ℂ (Op n)) :
    (S.map (conj V)).map (conj U) = S.map (conj (U * V)) := by
  rw [← Submodule.map_comp, conj_mul]

lemma map_conj_one (S : Submodule ℂ (Op n)) : S.map (conj (1 : Op n)) = S := by
  rw [conj_one, Submodule.map_id]

lemma conj_pauli_pauli (w v : Label n) :
    conj (pauli n w) (pauli n v) = sgn (omega w v) • pauli n v := by
  rw [conj_apply, pauli_conj_pauli]

lemma pauliAlg_eq_span (S : Submodule (ZMod 2) (Label n)) :
    pauliAlg S = Submodule.span ℂ (pauli n '' (S : Set (Label n))) := rfl

/-- If `conj U` maps every generator `P_v` (`v ∈ S`) to a nonzero multiple of `P_{f v}`, then it maps
`span {P_v : v ∈ S}` onto `span {P_u : u ∈ f '' S}`. -/
lemma map_span_pauli_of_forall {U : Op n} {S : Set (Label n)} (f : Label n → Label n)
    (c : Label n → ℂ) (hc : ∀ v ∈ S, c v ≠ 0)
    (h : ∀ v ∈ S, conj U (pauli n v) = c v • pauli n (f v)) :
    (Submodule.span ℂ (pauli n '' S)).map (conj U) = Submodule.span ℂ (pauli n '' (f '' S)) := by
  rw [Submodule.map_span]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [h v hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f v, ⟨v, hv, rfl⟩, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hmem : conj U (pauli n v) ∈ Submodule.span ℂ (conj U '' (pauli n '' S)) :=
      Submodule.subset_span ⟨pauli n v, ⟨v, hv, rfl⟩, rfl⟩
    rw [h v hv] at hmem
    have := Submodule.smul_mem _ (c v)⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ (hc v hv), one_smul] at this

lemma sgn_ne_zero (x : ZMod 2) : sgn x ≠ 0 := by
  rcases zmod2_cases x with rfl | rfl <;> simp

/-- Paulis normalize every Pauli algebra. -/
lemma mapsAlg_pauli (w : Label n) (S : Submodule (ZMod 2) (Label n)) : MapsAlg (pauli n w) S S := by
  unfold MapsAlg
  rw [pauliAlg_eq_span, map_span_pauli_of_forall id (fun v => sgn (omega w v))
    (fun v _ => sgn_ne_zero _) (fun v _ => conj_pauli_pauli w v), Set.image_id]

lemma mapsAlg_iff (U : Op n) (S T : Submodule (ZMod 2) (Label n)) :
    MapsAlg U S T ↔ (pauliAlg S).map (conj U) = pauliAlg T := Iff.rfl

/-- Right multiplication by a Pauli does not change GSC pairs. -/
lemma mapsAlg_mul_pauli_iff (X : Op n) (w : Label n) (S T : Submodule (ZMod 2) (Label n)) :
    MapsAlg (X * pauli n w) S T ↔ MapsAlg X S T := by
  unfold MapsAlg
  rw [← map_map_conj]
  have := mapsAlg_pauli w S
  unfold MapsAlg at this
  rw [this]

/-- Unit scalars do not change GSC pairs. -/
lemma mapsAlg_smul_iff (c : ℂ) (hc : c * star c = 1) (X : Op n)
    (S T : Submodule (ZMod 2) (Label n)) : MapsAlg (c • X) S T ↔ MapsAlg X S T := by
  unfold MapsAlg
  rw [conj_smul c hc]

lemma mapsAlg_star_of_unitary {U : Op n} (hU : U ∈ unitary (Op n))
    {S T : Submodule (ZMod 2) (Label n)} (h : MapsAlg U S T) : MapsAlg (star U) T S := by
  unfold MapsAlg at *
  rw [← h, map_map_conj, Unitary.star_mul_self_of_mem hU, map_conj_one]

lemma mapsAlg_mul {U V : Op n} {S T R : Submodule (ZMod 2) (Label n)}
    (hU : MapsAlg U T R) (hV : MapsAlg V S T) : MapsAlg (U * V) S R := by
  unfold MapsAlg at *
  rw [← map_map_conj, hV, hU]

/-- Two pairs with the same input have the same output. -/
lemma mapsAlg_unique {U : Op n} {S T T' : Submodule (ZMod 2) (Label n)}
    (h : MapsAlg U S T) (h' : MapsAlg U S T') : T = T' :=
  pauliAlg_injective (h.symm.trans h')

end SemiClifford4Q
