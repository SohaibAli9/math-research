module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Challenge: Gallagher's inequality and Pyber's question (Kourovka 14.74)

Matches `FormalConjectures/Kourovka/14_74.lean` (`Kourovka.«14.74».kourovka_14_74`, L. Pyber):

> Let `k(G)` denote the number of conjugacy classes of a finite group `G`. Is it true that
> `k(G) ≤ k(P_1) ⋯ k(P_s)`, where `P_1, …, P_s` are Sylow subgroups of `G` with
> `|G| = |P_1| ⋯ |P_s|`?

We target five theorems:
- `Pyber1474.gallagher_inequality`: Gallagher's inequality `k(G) ≤ k(N) * k(G ⧸ N)`.
- `Pyber1474.pyber_of_atMostOneNonabelian`: Pyber's inequality whenever at most one Sylow
  subgroup of `G` is nonabelian.
- `Pyber1474.pyber_of_card_lt_216`: Pyber's inequality for every finite group with `|G| < 216`.
- `Pyber1474.kourovka_14_74_of_sylowTower`: Pyber's inequality for every finite group with a
  Sylow tower.
- `Pyber1474.kourovka_14_74_of_subgroup`: Subgroup reduction to subgroups containing a full
  Sylow `p`-subgroup for every prime `p` with nonabelian Sylow subgroups.
-/

namespace Pyber1474

/-- Pyber's inequality for one group, in exactly the shape of
`Kourovka.«14.74».kourovka_14_74` from `google-deepmind/formal-conjectures`. -/
def PyberProp (G : Type*) [Group G] : Prop :=
  ∀ P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G,
    Nat.card (ConjClasses G) ≤ ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p))

/-- Finite groups with a (bottom-up) Sylow tower: trivial, or with a normal Sylow `p`-subgroup
`P` such that `G ⧸ P` has a Sylow tower. -/
inductive SylowTower : (G : Type) → [Group G] → Prop
  | of_subsingleton (G : Type) [Group G] [Subsingleton G] : SylowTower G
  | ext (G : Type) [Group G] (p : ℕ) [Fact p.Prime] (P : Sylow p G) [(P : Subgroup G).Normal] :
      SylowTower (G ⧸ (P : Subgroup G)) → SylowTower G

/-- **Gallagher's inequality**: `k(G) ≤ k(N) * k(G ⧸ N)` for every normal subgroup `N`. -/
theorem gallagher_inequality {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses N) * Nat.card (ConjClasses (G ⧸ N)) := by
  sorry

/-- **Pyber's inequality holds whenever at most one Sylow subgroup is nonabelian.** -/
theorem pyber_of_atMostOneNonabelian {G : Type*} [Group G] [Finite G]
    (P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G)
    (h : ∀ p q, p ≠ q → (∀ a b : P p, a * b = b * a) ∨ (∀ a b : P q, a * b = b * a)) :
    Nat.card (ConjClasses G) ≤ ∏ p : (Nat.card G).primeFactors, Nat.card (ConjClasses (P p)) := by
  sorry

/-- Pyber's inequality holds for every finite group of order `< 216`. -/
theorem pyber_of_card_lt_216 {G : Type*} [Group G] [Finite G] (hlt : Nat.card G < 216) :
    PyberProp G := by
  sorry

/-- The formal-conjectures statement restricted to groups with a Sylow tower. -/
theorem kourovka_14_74_of_sylowTower :
    ∀ (G : Type) (_ : Group G), Finite G → SylowTower G → PyberProp G := by
  sorry

/-- The formal-conjectures statement reduces to subgroups containing every nonabelian Sylow. -/
theorem kourovka_14_74_of_subgroup :
    ∀ (G : Type) (_ : Group G), Finite G → ∀ H : Subgroup G,
      (∀ (p : ℕ) [Fact p.Prime], p ∣ H.index → ∀ (P : Sylow p G) (a b : P), a * b = b * a) →
      PyberProp H → PyberProp G := by
  sorry

end Pyber1474
