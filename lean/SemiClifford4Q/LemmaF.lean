module

public import SemiClifford4Q.F31Core

@[expose] public section

/-!
# Lemma F, part 2: Step R, the 2-group converse, and the main results

See `SemiClifford4Q/F31Core.lean` for the overview of the proof.
-/

namespace SemiClifford4Q

open Matrix Equiv

/-! ### Step R: flag type iff some derivative is constant -/

/-- The standard complete flag `⟨e₀⟩ < ⟨e₀, e₁⟩` of `F_2^3`. -/
abbrev stdW₁ : Submodule (ZMod 2) F23 := Submodule.span (ZMod 2) {![1, 0, 0]}

/-- The plane of the standard flag. -/
abbrev stdW₂ : Submodule (ZMod 2) F23 := Submodule.span (ZMod 2) (Set.range ![![1, 0, 0], ![0, 1, 0]])

lemma mem_stdW₁ {v : F23} : v ∈ stdW₁ ↔ v = 0 ∨ v = ![1, 0, 0] := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    rcases F23.zmod2_cases r with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

lemma mem_stdW₂ {v : F23} : v ∈ stdW₂ ↔ ∃ r s : ZMod 2, v = r • ![1, 0, 0] + s • ![0, 1, 0] := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g 0, g 1, by rw [Fin.sum_univ_two]; rfl⟩
  · rintro ⟨r, s, rfl⟩
    exact ⟨![r, s], by rw [Fin.sum_univ_two]; rfl⟩

lemma finrank_stdW₁ : Module.finrank (ZMod 2) stdW₁ = 1 :=
  finrank_span_singleton e0_ne_zero

lemma finrank_stdW₂ : Module.finrank (ZMod 2) stdW₂ = 2 := by
  have hli : LinearIndependent (ZMod 2) ![(![1, 0, 0] : F23), ![0, 1, 0]] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma stdW₁_le_stdW₂ : stdW₁ ≤ stdW₂ := by
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.subset_span ⟨0, rfl⟩

/-- **Step R, (ii) ⇒ (i).** If `D_a π ≡ c` for some `a ≠ 0`, then `π` is of flag type. -/
theorem isFlagType_of_const {π : Perm F23} {a c : F23} (ha : a ≠ 0)
    (hc : ∀ x, π (x + a) = π x + c) : IsFlagType π := by
  have hπa : π a = π 0 + c := by simpa using hc 0
  have hc0 : c ≠ 0 := by
    intro h
    rw [h, add_zero] at hπa
    exact ha (π.injective hπa)
  obtain ⟨u, hu⟩ := Dihedral.exists_not_mem F23.card [0, a] (by simp)
  obtain ⟨z, hz⟩ := Dihedral.exists_not_mem F23.card [0, a, u, a + u] (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hu hz
  have hd0 : π u + π 0 ≠ 0 := fun h => hu.1 (π.injective (by grind))
  have hdc : π u + π 0 ≠ c := fun h => hu.2 (π.injective (by grind))
  obtain ⟨z', hz'⟩ := Dihedral.exists_not_mem F23.card [0, c, π u + π 0, c + (π u + π 0)]
    (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz'
  have hM : IsFrame a u z := ⟨ha, hu.1, hu.2, hz.1, hz.2.1, hz.2.2.1, hz.2.2.2⟩
  have hN : IsFrame c (π u + π 0) z' :=
    ⟨hc0, hd0, hdc, hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2⟩
  set M := frameEquiv hM with hMdef
  set N := frameEquiv hN with hNdef
  have hMe0 : M ![1, 0, 0] = a := frameEquiv_e0 hM
  have hMe1 : M ![0, 1, 0] = u := frameEquiv_e1 hM
  have hNe0 : N ![1, 0, 0] = c := frameEquiv_e0 hN
  have hNe1 : N ![0, 1, 0] = π u + π 0 := frameEquiv_e1 hN
  -- `ρ = N⁻¹ ∘ π ∘ M`
  let ρ : Perm F23 := (M.toEquiv.trans π).trans N.symm.toEquiv
  have hρ : ∀ x, ρ x = N.symm (π (M x)) := fun _ => rfl
  -- the derivatives of `π` along `a`, `u`, `a + u` stay in `span(c, d)`
  have hstep : ∀ w (r s : ZMod 2), ∃ r' : ZMod 2,
      π (w + (r • a + s • u)) - π w = r' • c + s • (π u + π 0) := by
    intro w r s
    have hb := bilin_mem_of_const ha hc u w
    unfold bilin at hb
    have hwu : π (w + u + a) = π (w + u) + c := hc _
    rcases F23.zmod2_cases r with rfl | rfl <;> rcases F23.zmod2_cases s with rfl | rfl
    · exact ⟨0, by simp⟩
    · rcases hb with h | h
      · exact ⟨0, by simp only [zero_smul, one_smul, zero_add]; rw [add_comm u w] at h; grind⟩
      · exact ⟨1, by simp only [zero_smul, one_smul, zero_add]; rw [add_comm u w] at h; grind⟩
    · exact ⟨1, by simp only [zero_smul, one_smul, add_zero]; rw [hc]; grind⟩
    · rcases hb with h | h
      · refine ⟨1, ?_⟩
        simp only [one_smul]
        rw [add_comm u w] at h
        rw [show w + (a + u) = w + u + a by abel, hwu]
        grind
      · refine ⟨0, ?_⟩
        simp only [one_smul, zero_smul, zero_add]
        rw [add_comm u w] at h
        rw [show w + (a + u) = w + u + a by abel, hwu]
        grind
  refine ⟨N.toAffineEquiv, M.symm.toAffineEquiv, ρ, stdW₁, stdW₂, finrank_stdW₁, finrank_stdW₂,
    stdW₁_le_stdW₂, ?_, ?_, ?_⟩
  · intro x y hxy
    rw [hρ, hρ, ← map_sub N.symm]
    rcases mem_stdW₁.1 hxy with h | h
    · rw [sub_eq_zero.1 h, sub_self, map_zero N.symm]
      exact Submodule.zero_mem _
    · have hx : x = y + ![1, 0, 0] := by rw [← h]; abel
      rw [hx, map_add M, hMe0, hc, add_sub_cancel_left, ← hNe0, LinearEquiv.symm_apply_apply]
      exact Submodule.mem_span_singleton_self _
  · intro x y hxy
    rw [hρ, hρ, ← map_sub N.symm]
    obtain ⟨r, s, hrs⟩ := mem_stdW₂.1 hxy
    have hx : x = y + (r • ![1, 0, 0] + s • ![0, 1, 0]) := by rw [← hrs]; abel
    obtain ⟨r', hr'⟩ := hstep (M y) r s
    rw [hx, map_add M, map_add M, map_smul M, map_smul M, hMe0, hMe1, hr', ← hNe0, ← hNe1,
      ← map_smul N, ← map_smul N, ← map_add N, LinearEquiv.symm_apply_apply]
    exact mem_stdW₂.2 ⟨r', s, rfl⟩
  · intro x
    simp [hρ]

/-- **Step R, (i) ⇒ (ii).** If `π` is of flag type, then some `D_a π` (`a ≠ 0`) is constant. -/
theorem const_of_isFlagType {π : Perm F23} (h : IsFlagType π) :
    ∃ a, a ≠ 0 ∧ ∃ c, ∀ x, π (x + a) = π x + c := by
  obtain ⟨α, β, ρ, W₁, W₂, h1, -, -, hρ1, -, hπ⟩ := h
  obtain ⟨w, hw0, hw⟩ := finrank_eq_one_iff'.1 h1
  have hW : ∀ v ∈ W₁, v = 0 ∨ v = (w : F23) := by
    intro v hv
    obtain ⟨r, hr⟩ := hw ⟨v, hv⟩
    have hr' := congrArg Subtype.val hr
    rcases F23.zmod2_cases r with rfl | rfl
    · left; simpa using hr'.symm
    · right; simpa using hr'.symm
  have hw0' : (w : F23) ≠ 0 := fun h => hw0 (Subtype.ext h)
  have hρ : ∀ y, ρ (y + w) = ρ y + w := by
    intro y
    have hm := hρ1 (y + w) y (by simp)
    rcases hW _ hm with h0 | h0
    · exfalso
      have := ρ.injective (sub_eq_zero.1 h0)
      exact hw0' (by simpa using this)
    · exact eq_add_of_sub_eq' h0
  refine ⟨β.linear.symm w, ?_, α.linear w, fun x => ?_⟩
  · intro h0
    apply hw0'
    simpa using congrArg β.linear h0
  · rw [hπ, hπ]
    have hb : β (x + β.linear.symm w) = β x + w := by
      have := β.map_vadd x (β.linear.symm w)
      simp only [vadd_eq_add, LinearEquiv.apply_symm_apply] at this
      rw [add_comm x, this, add_comm]
    rw [hb, hρ]
    have := α.map_vadd (ρ (β x)) w
    simp only [vadd_eq_add] at this
    rw [add_comm (ρ (β x)), this, add_comm]

/-- **Step R.** `π` is of flag type iff `D_a π` is constant for some `a ≠ 0`. -/
theorem isFlagType_iff_const (π : Perm F23) :
    IsFlagType π ↔ ∃ a, a ≠ 0 ∧ ∃ c, ∀ x, π (x + a) = π x + c :=
  ⟨const_of_isFlagType, fun ⟨_, ha, _, hc⟩ => isFlagType_of_const ha hc⟩

/-! ### The converse: flag type ⇒ the shadow group is a 2-group -/

/-- The permutations that act on `F_2^3/⟨c⟩` by a translation:
`g(y) ∈ y + e + {0, c}` for a fixed `e`. -/
def quotTransl (c : F23) : Subgroup (Perm F23) where
  carrier := {g | ∃ e, ∀ y, g y + y + e = 0 ∨ g y + y + e = c}
  one_mem' := ⟨0, fun y => Or.inl (by rw [Perm.one_apply, F23.add_self, add_zero])⟩
  mul_mem' := by
    rintro g h ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨e + f, fun y => ?_⟩
    rw [Perm.mul_apply]
    rcases he (h y) with h1 | h1 <;> rcases hf y with h2 | h2
    · left; grind
    · right; grind
    · right; grind
    · left; grind
  inv_mem' := by
    rintro g ⟨e, he⟩
    refine ⟨e, fun y => ?_⟩
    have := he (g⁻¹ y)
    rw [perm_apply_inv] at this
    rcases this with h1 | h1
    · left; grind
    · right; grind

lemma pow_four_of_mem_quotTransl {c : F23} {g : Perm F23} (hg : g ∈ quotTransl c) :
    g ^ 4 = 1 := by
  obtain ⟨e, he⟩ := hg
  have h2 : ∀ y, g (g y) = y ∨ g (g y) = y + c := by
    intro y
    rcases he y with h1 | h1 <;> rcases he (g y) with h2 | h2
    · left; grind
    · right; grind
    · right; grind
    · left; grind
  ext y : 1
  rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_succ, pow_succ, pow_succ, pow_one]
  simp only [Perm.mul_apply, Perm.one_apply]
  rcases h2 y with h | h
  · rw [h, h]
  · rw [h]
    rcases h2 (y + c) with h' | h'
    · have hyc : y + c = y := g.injective (g.injective (by rw [h', h]))
      rw [h', hyc]
    · rw [h']
      grind

/-- **Converse.** If `D_a π ≡ c` for some `a ≠ 0`, the shadow group `⟨t_b, τ_u⟩` is a 2-group;
indeed `g^4 = 1` for each of its elements. -/
theorem isPGroup_of_const {π : Perm F23} {a c : F23} (ha : a ≠ 0)
    (hc : ∀ x, π (x + a) = π x + c) :
    IsPGroup 2 (Subgroup.closure (Set.range transl ∪ Set.range (shadow π))) := by
  have hle : Subgroup.closure (Set.range transl ∪ Set.range (shadow π)) ≤ quotTransl c := by
    rw [Subgroup.closure_le]
    rintro g (⟨b, rfl⟩ | ⟨u, rfl⟩)
    · exact ⟨b, fun y => Or.inl (by rw [transl_apply]; grind)⟩
    · refine ⟨π u + π 0, fun y => ?_⟩
      rw [shadow_apply]
      have hb := bilin_mem_of_const ha hc u (π⁻¹ y)
      unfold bilin at hb
      rw [add_comm u, perm_apply_inv] at hb
      rcases hb with h | h
      · left; grind
      · right; grind
  intro g
  refine ⟨2, Subtype.ext ?_⟩
  simp only [Subgroup.coe_pow, Subgroup.coe_one]
  exact pow_four_of_mem_quotTransl (hle g.2)

/-! ### Main results -/

/-- **Lemma F, order-three witness.** -/
theorem lemmaF_order_three' (π : Perm F23) (hπ : ¬ IsFlagType π) :
    ∃ a b : F23, orderOf (shadow π a * transl b) = 3 :=
  order_three_of_not_const π fun h => hπ ((isFlagType_iff_const π).2 h)

/-- **Shadow obstruction.** -/
theorem shadow_two_group_obstruction' (π : Perm F23)
    (h : ∀ a : F23, ∃ H : Subgroup (Perm F23), IsPGroup 2 H ∧ (∀ b, transl b ∈ H) ∧
      shadow π a ∈ H) :
    IsFlagType π := by
  by_contra hπ
  obtain ⟨a, b, hab⟩ := lemmaF_order_three' π hπ
  obtain ⟨H, hH, hT, hS⟩ := h a
  obtain ⟨k, hk⟩ := hH ⟨_, H.mul_mem hS (hT b)⟩
  have hdvd : orderOf (shadow π a * transl b) ∣ 2 ^ k :=
    orderOf_dvd_of_pow_eq_one (by simpa using congrArg Subtype.val hk)
  rw [hab] at hdvd
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
  omega

/-- **Lemma F, characterization.** -/
theorem isFlagType_iff_isPGroup' (π : Perm F23) :
    IsFlagType π ↔ IsPGroup 2 (Subgroup.closure (Set.range transl ∪ Set.range (shadow π))) := by
  constructor
  · intro h
    obtain ⟨a, ha, c, hc⟩ := (isFlagType_iff_const π).1 h
    exact isPGroup_of_const ha hc
  · intro h
    refine shadow_two_group_obstruction' π fun a => ⟨_, h, fun b => ?_, ?_⟩
    · exact Subgroup.subset_closure (Or.inl ⟨b, rfl⟩)
    · exact Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)

end SemiClifford4Q
