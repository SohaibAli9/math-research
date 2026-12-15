module

public import Kourovka2052.Spec
public import Kourovka2052.SolvabilityBridge
public import Kourovka2052.Residuals5Bridge
public import Kourovka2052.Residuals6

@[expose] public section

/-!
# Disproof of Kourovka Notebook Problem 20.52 (D. MacHale)

Combines:
1. Unconditional solvability (`SolvabilityBridge.isSolvable_of_odd_diff_262144`, avoiding
   Feit-Thompson via Burnside's `p^a`-class-size theorem, Burnside's transfer theorem, and
   elimination of 5 surviving simple-factor pairs),
2. The kernel-checked commuting-probability sieve over all 30,037 candidate orders
   (`SolvabilityBridge.order_mem_eight_residuals`), and
3. The group-theoretic exclusions of all eight residual orders (`Residuals5`, `Residuals5Bridge`,
   and `Residuals6`)

to prove that no finite odd-order group `G` satisfies `|G| = k(G) + 262144` (`m = 16384`),
refuting Kourovka Notebook Problem 20.52 (`FormalConjectures/Kourovka/20_52.lean`).
-/

namespace Kourovka2052

/-- No finite group of odd order satisfies `|G| = k(G) + 262144` (`= k(G) + 16 * 16384`). -/
theorem no_odd_group_diff_262144
    (G : Type) [Group G] [Finite G]
    (hodd : Odd (Nat.card G)) :
    Nat.card G ≠ Nat.card (ConjClasses G) + 262144 := by
  intro hdiff
  have : Group.IsSolvable G := isSolvable_of_odd_diff_262144 G hodd hdiff
  have hmem := order_mem_eight_residuals G hodd hdiff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h
  · exact exclude_order_263169 G h (by change Nat.card (ConjClasses G) = 1025; omega)
  · exact exclude_order_263655 G h (by change Nat.card (ConjClasses G) = 1511; omega)
  · exact exclude_order_264627 G h (by change Nat.card (ConjClasses G) = 2483; omega)
  · exact exclude_order_266625 G h (by change Nat.card (ConjClasses G) = 4481; omega)
  · exact exclude_order_268119 G h (by change Nat.card (ConjClasses G) = 5975; omega)
  · exact exclude_order_269325 G h (by change Nat.card (ConjClasses G) = 7181; omega)
  · exact exclude_order_273375 G h (by change Nat.card (ConjClasses G) = 11231; omega)
  · exact exclude_order_299475 G h (by change Nat.card (ConjClasses G) = 37331; omega)

/-- Complete formal refutation of Kourovka Notebook Problem 20.52 (D. MacHale), matching
`FormalConjectures/Kourovka/20_52.lean` verbatim. -/
theorem kourovka_20_52_false : ¬ Kourovka2052Statement :=
  kourovka_20_52_false_of_excluded no_odd_group_diff_262144

end Kourovka2052
