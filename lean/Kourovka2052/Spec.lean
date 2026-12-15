module

public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Specification of Kourovka Notebook Problem 20.52 (D. MacHale)

Matches `FormalConjectures/Kourovka/20_52.lean` (`Kourovka.«20.52».kourovka_20_52`) verbatim:

> Let `k(G)` be the number of conjugacy classes of a finite group `G`. Is it true that for every
> integer `m > 0` there exists a finite non-abelian group `G(m)` of odd order such that
> `|G(m)| - k(G(m)) = 16 m`?
-/

namespace Kourovka2052

/-- Verbatim statement of Kourovka Notebook Problem 20.52 (D. MacHale), matching
`google-deepmind/formal-conjectures` (`FormalConjectures/Kourovka/20_52.lean`). -/
def Kourovka2052Statement : Prop :=
  ∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m

/-- Shorthand for the number of conjugacy classes `k(G)` of a group `G`. -/
noncomputable abbrev classNum (G : Type*) [Group G] : ℕ :=
  Nat.card (ConjClasses G)

/-- Number of ordered commuting pairs `(x, y)` in a finite group `G`. -/
noncomputable def commPairs (G : Type*) [Group G] : ℕ :=
  Nat.card { p : G × G // p.1 * p.2 = p.2 * p.1 }

/-- Reduction: showing no finite odd-order group has `|G| = k(G) + 262144` immediately
refutes `Kourovka2052Statement` at `m = 16384`. -/
theorem kourovka_20_52_false_of_excluded
    (h : ∀ (G : Type) [Group G] [Finite G],
      Odd (Nat.card G) → Nat.card G ≠ Nat.card (ConjClasses G) + 262144) :
    ¬ Kourovka2052Statement := by
  intro hstmt
  obtain ⟨G, hG, hfin, _, hodd, heq⟩ := hstmt 16384 (by norm_num)
  exact @h G hG hfin hodd (by simpa using heq)

end Kourovka2052
