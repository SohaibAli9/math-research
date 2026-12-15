module

public import Mathlib.GroupTheory.ClassEquation
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-!
# Challenge: Disproof of Kourovka Notebook Problem 20.52 (D. MacHale)

Matches `FormalConjectures/Kourovka/20_52.lean` (`Kourovka.«20.52».kourovka_20_52`) verbatim:

> Let `k(G)` be the number of conjugacy classes of a finite group `G`. Is it true that for every
> integer `m > 0` there exists a finite non-abelian group `G(m)` of odd order such that
> `|G(m)| - k(G(m)) = 16 m`?

We state the two target theorems refuting Problem 20.52 at `m = 16384` (`16 * m = 262144`):
- `Kourovka2052.no_odd_group_diff_262144`
- `Kourovka2052.kourovka_20_52_false`
-/

namespace Kourovka2052

/-- Verbatim statement of Kourovka Notebook Problem 20.52 (D. MacHale), matching
`google-deepmind/formal-conjectures` (`FormalConjectures/Kourovka/20_52.lean`). -/
def Kourovka2052Statement : Prop :=
  ∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m

/-- No finite group of odd order satisfies `|G| = k(G) + 262144` (`= k(G) + 16 * 16384`). -/
theorem no_odd_group_diff_262144
    (G : Type) [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) :
    Nat.card G ≠ Nat.card (ConjClasses G) + 262144 := by
  sorry

/-- **Disproof of Kourovka Notebook Problem 20.52 (D. MacHale).** -/
theorem kourovka_20_52_false : ¬ Kourovka2052Statement := by
  sorry

end Kourovka2052
