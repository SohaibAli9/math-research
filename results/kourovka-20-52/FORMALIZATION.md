# Lean 4 Formalization of the Disproof of Kourovka Problem 20.52

The disproof of Kourovka Notebook Problem 20.52 (D. MacHale) at `m = 16,384` (`16 m = 262,144`) is formally verified in Lean 4 (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`) in [`lean/Kourovka2052/`](../../lean/Kourovka2052/).

## Target Statement and Theorems

The formal statement matches `google-deepmind/formal-conjectures` (`FormalConjectures/Kourovka/20_52.lean`) verbatim:

```lean
def Kourovka2052Statement : Prop :=
  ∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
    Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m
```

Main verified theorems in [`lean/Kourovka2052/Main.lean`](../../lean/Kourovka2052/Main.lean) and [`lean/SolutionKourovka2052.lean`](../../lean/SolutionKourovka2052.lean):

- `Kourovka2052.no_odd_group_diff_262144`: no finite group `G` of odd order satisfies `Nat.card G = Nat.card (ConjClasses G) + 262144`.
- `Kourovka2052.kourovka_20_52_false : ¬ Kourovka2052Statement`.

Both theorems depend strictly on Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`), with zero `sorry`, zero `admit`, zero `native_decide`, and zero reliance on the Feit-Thompson odd-order theorem.

## Module Structure (21,982 lines across 13 files)

| File | Lines | Contents |
| :--- | ---: | :--- |
| `lean/Kourovka2052/Spec.lean` | 46 | Verbatim statement `Kourovka2052Statement`, `classNum`, `commPairs`, reduction lemma |
| `lean/Kourovka2052/Section1.lean` | 829 | Commuting-pair identity, section monotonicity, nonabelian bound Eq. (1), central-factor exclusion, odd class count, `p^3` class count |
| `lean/Kourovka2052/CharTheory.lean` | 2,126 | Complex character theory via Wedderburn-Artin decomposition of `ℂ[G]`, Frobenius-Burnside degree divisibility, Burnside mod-16 and mod-48 congruences, Burnside `p^a`-class-size theorem, Brauer fixed-class trace lemma |
| `lean/Kourovka2052/ClassFormulas.lean` | 6,518 | Frattini `q`-group kernel, `GL_j(p)` bound, Section 2 Arrow Lemma, cyclic quotient Eqs. (3), (4), (9), coprime fixed-class bijection, Schur-Zassenhaus cyclic complement conjugacy, coprime semidirect product Eqs. (5) to (8), Section 3.3 `GL_2(p)` projective-line classification |
| `lean/Kourovka2052/Solvability.lean` | 2,830 | Feit-Thompson-free solvability proof (`SOLVABILITY.md`): Burnside transfer, kernel-checked sieve to 5 pairs, elimination of all 5 pairs |
| `lean/Kourovka2052/SieveArith.lean` | 3,234 | Purely kernel-checked Section 4 finite sieve (`decide +kernel`, zero `native_decide`) over all 30,037 candidate orders down to 8 residual orders, plus Sections 5.1 to 5.3 candidate-row enumerations |
| `lean/Kourovka2052/SieveBridge.lean` | 623 | Instantiation of `SieveModel` by finite solvable groups (`solvableSieveModel`) |
| `lean/Kourovka2052/SolvabilityBridge.lean` | 198 | Unconditional `isSolvable_of_odd_diff_262144` and `order_mem_eight_residuals` |
| `lean/Kourovka2052/Residuals5.lean` | 1,826 | Section 5 exclusions of orders `263169`, `263655`, `269325`, `266625`, `268119`, `299475` |
| `lean/Kourovka2052/Residuals5Bridge.lean` | 670 | Unconditional wrappers wiring `SieveArith` candidate rows into `Residuals5` |
| `lean/Kourovka2052/Residuals6.lean` | 3,025 | Centralizer Observation, `GL_7(ZMod 3)` Sylow 11 cyclicity via `GaloisField 3 5`, and Section 6 exclusions of `264627` and `273375` |
| `lean/Kourovka2052/Main.lean` | 52 | Final assembly of `no_odd_group_diff_262144` and `kourovka_20_52_false` |
| `lean/Kourovka2052.lean` | 5 | Top-level library re-export |

## Reproduction

```bash
cd lean
lake exe cache get
lake build Kourovka2052 SolutionKourovka2052
lake env lean --stdin <<'EOF'
import SolutionKourovka2052
#print axioms Kourovka2052.no_odd_group_diff_262144
#print axioms Kourovka2052.kourovka_20_52_false
EOF
```

Expected output:

```text
'Kourovka2052.no_odd_group_diff_262144' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kourovka2052.kourovka_20_52_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```
