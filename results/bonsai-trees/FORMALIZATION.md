# Lean 4 formalization of the disproof of Lillo and Rosas Conjecture 6.9

**Verification tier:** `formal-complete` (zero `sorry`, zero `native_decide`, standard Lean 4 axioms only).

## Summary

The Lean 4 package in [`lean/Bonsai69/`](../../lean/Bonsai69/) formally disproves Conjecture 6.9 of Adrian Lillo and Mercedes Rosas, *Record partitions determine rooted forests: a Hopf-algebraic approach* ([arXiv:2612.18870v1](https://arxiv.org/abs/2612.18870v1), p. 20), directly from the literal combinatorial definition over uniform bijective labelings (`Equiv.Perm (Fin n)`), without measure theory or real analysis.

### Proved theorems (`lean/Bonsai69/Main.lean`)

- `Bonsai69.disprove_lillo_rosas_conj_6_9 : ¬ LilloRosasConjecture6_9`
- `Bonsai69.counterexample_order_134`: explicit 134-vertex tree with two adjacent, non-isomorphic rootings sharing identical `expectedBonsaiCount` at every order `m`.
- `Bonsai69.counterexample_family_134_plus_18k`: infinite family at every order `134 + 18 * k`.
- `Bonsai69.counterexample_all_mod6_ge_164`: infinite family at every order `n ≥ 164` with `n % 6 = 2`.
- `Bonsai69.expectedBonsaiCount_eq_betaInt`: exact equality between `expectedBonsaiCount T m` and the `z^m` coefficient of the purely rational Beta functional `betaInt (D'_node T)`.

### Modules

- [`lean/Bonsai69/Spec.lean`](../../lean/Bonsai69/Spec.lean): immutable specification matching Section 2 and Conjecture 6.9 of `arXiv:2612.18870v1` (`RootedTree`, `RootedIso`, `IsStrictAncestor`, `IsRecord`, `cutParent`, `bonsaiRoot`, `bonsaiComponent`, `bonsaiCount`, `expectedBonsaiCount`, `SameUnrootedAdjacentRoots`, `LilloRosasConjecture6_9`).
- [`lean/Bonsai69/Poly.lean`](../../lean/Bonsai69/Poly.lean): inductive trees, bivariate polynomials `P` and `D'` in `ℚ[z][p]`, the rational Beta functional `betaInt`, and Sections 2 through 5 algebraic identities.
- [`lean/Bonsai69/TreeDef.lean`](../../lean/Bonsai69/TreeDef.lean): node-level `P_node`, `D'_node`, `strictAncestors`, `depth`, `children`, `IsAnchoredSubtree`, `boundary`, and `RootedIso` invariance of `P_node`.
- [`lean/Bonsai69/PermCount.lean`](../../lean/Bonsai69/PermCount.lean): finite permutation double-counting proof of `card_perm_lt_and_gt` and `prob_perm_lt_and_gt`.
- [`lean/Bonsai69/Combinatorics.lean`](../../lean/Bonsai69/Combinatorics.lean): characterization of bonsai components via anchored subtrees (`bonsaiComponent_iff_anchored`), disjointness (`anchoredSubtree_disjoint`), and product expansion (`P_node_eq_sum_anchored`).
- [`lean/Bonsai69/Embed.lean`](../../lean/Bonsai69/Embed.lean): embedding `RTree` into `RootedTree` and construction of adjacent rootings (`exists_adjacent_rootings`).
- [`lean/Bonsai69/Main.lean`](../../lean/Bonsai69/Main.lean): final assembly and disproof theorems.

## Reproduction and kernel receipt

Toolchain: `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`, pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).

```bash
cd lean
lake exe cache get
lake build Challenge Solution Bonsai69
lake env lean --stdin <<'EOF'
import Solution
#print axioms Bonsai69.disprove_lillo_rosas_conj_6_9
#print axioms Bonsai69.counterexample_order_134
#print axioms Bonsai69.counterexample_family_134_plus_18k
#print axioms Bonsai69.counterexample_all_mod6_ge_164
EOF
```

Observed output on `leanprover/lean4:v4.36.0` (2026-12-15, Palomar verification run `49525383984`):

```text
Build completed successfully (2818 jobs).
'Bonsai69.disprove_lillo_rosas_conj_6_9' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bonsai69.counterexample_order_134' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bonsai69.counterexample_family_134_plus_18k' depends on axioms: [propext, Classical.choice, Quot.sound]
'Bonsai69.counterexample_all_mod6_ge_164' depends on axioms: [propext, Classical.choice, Quot.sound]
```

*(Historical note: the initial build earlier on 2026-12-15 ran on `leanprover/lean4:v4.34.1` / Mathlib `v4.34.1`, 1375 jobs, with the same four standard-axiom receipts before upgrading to `v4.36.0` for Palomar compatibility.)*
