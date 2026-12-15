module

public import Mathlib

@[expose] public section

/-!
# Challenge: Kourovka Notebook Problem 20.51 (D. MacHale), asymptotic form

Problem 20.51 asks whether for every odd integer `t > 3` there exists a finite non-abelian group
of odd order with exactly `t` conjugacy classes (`FormalConjectures/Kourovka/20_51.lean`,
`Kourovka.«20.51».kourovka_20_51`).

The two target theorems answer the question affirmatively in two ranges, with the conclusion of
the formal-conjectures statement verbatim:
- `Kourovka2051.kourovka_20_51_large`: every odd `t ≥ 30 * 9 ^ 10 ^ 10`;
- `Kourovka2051.kourovka_20_51_small`: every odd `t` with `3 < t < 10 ^ 5`.
-/

namespace Kourovka2051

/-- **Kourovka Notebook Problem 20.51 for all large odd `t`.** Every odd `t ≥ 30 * 9 ^ 10 ^ 10`
is the number of conjugacy classes of a finite non-abelian group of odd order. -/
theorem kourovka_20_51_large : ∀ t ≥ 30 * 9 ^ 10 ^ 10, Odd t →
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t := by
  sorry

/-- **Kourovka Notebook Problem 20.51 for `t < 10 ^ 5`.** Every odd `t` with `3 < t < 10 ^ 5` is
the number of conjugacy classes of a finite non-abelian group of odd order. -/
theorem kourovka_20_51_small : ∀ t > 3, t < 10 ^ 5 → Odd t →
    ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ Nat.card (ConjClasses G) = t := by
  sorry

end Kourovka2051
