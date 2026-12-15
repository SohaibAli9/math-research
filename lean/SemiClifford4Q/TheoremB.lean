module

public import SemiClifford4Q.Hierarchy

@[expose] public section

/-!
# Theorem B: closure of `ℱ(n_c, n_t)` and of `GSC` under corrections

If `U 𝒜_S U† = 𝒜_T`, then every correction `h_v = U P_v U†` satisfies
`h_v 𝒜_T h_v† = U P_v 𝒜_S P_v† U† = 𝒜_T`, because `P_v` normalizes `𝒜_S`. Hence corrections of
gates in `ℱ(n_c, n_t) ∩ 𝒞_{k+1}(n)` lie in `ℱ(n_c, n_t) ∩ 𝒞_k(n)`, and all of them preserve the
same algebra `𝒜_T`. This is what allows induction on the level inside one family (REPORT.md, §3.2).
-/

namespace SemiClifford4Q

variable {n : ℕ}

/-- Every correction of `U` preserves the output algebra `𝒜_T` of `U`. -/
theorem corrections_preserve_algebra' {U : Op n} (hU : U ∈ unitary (Op n))
    {S T : Submodule (ZMod 2) (Label n)} (hST : MapsAlg U S T) (v : Label n) :
    MapsAlg (U * pauli n v * star U) T T :=
  mapsAlg_mul (mapsAlg_mul hST (mapsAlg_pauli v S)) (mapsAlg_star_of_unitary hU hST)

lemma correction_mem_hierarchy {U : Op n} {k : ℕ} (hU : U ∈ hierarchy n (k + 2)) (v : Label n) :
    U * pauli n v * star U ∈ hierarchy n (k + 1) :=
  (mem_hierarchy_add_two.1 hU).2 _ (pauli_mem_pauliGroup v)

/-- **Theorem B** (closure under corrections, `ℱ(n_c, n - n_c)` version). -/
theorem correction_mem_controlFamily' {nc k : ℕ} {U : Op n} (hU : U ∈ hierarchy n (k + 2))
    (hF : U ∈ controlFamily n nc) (v : Label n) :
    U * pauli n v * star U ∈ hierarchy n (k + 1) ∧
      U * pauli n v * star U ∈ controlFamily n nc := by
  obtain ⟨_, S, T, hS, hT, hSd, hTd, hST⟩ := hF
  have hh := correction_mem_hierarchy hU v
  exact ⟨hh, ⟨k + 1, hh⟩, T, T, hT, hT, hTd, hTd,
    corrections_preserve_algebra' (mem_hierarchy_add_two.1 hU).1 hST v⟩

/-- **Theorem B** (closure under corrections, `GSC` version). -/
theorem correction_isGSC' {k : ℕ} {U : Op n} (hU : U ∈ hierarchy n (k + 2)) (hG : IsGSC U)
    (v : Label n) :
    U * pauli n v * star U ∈ hierarchy n (k + 1) ∧ IsGSC (U * pauli n v * star U) := by
  obtain ⟨⟨L, M⟩, hL, hM, hLM⟩ := hG
  exact ⟨correction_mem_hierarchy hU v, ⟨(M, M), hM, hM,
    corrections_preserve_algebra' (mem_hierarchy_add_two.1 hU).1 hLM v⟩⟩

end SemiClifford4Q
