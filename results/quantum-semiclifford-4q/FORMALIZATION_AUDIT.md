# Audit: Theorem E chain, Lemma F, and the `semiclifford_4q` Lean package (Palomar v2)

## Changes in v2

- The Challenge (`ChallengeSemiClifford4Q.lean`) and `comparator-semiclifford-4q.json` now hold
  exactly 9 targets: the five cases of Lemma P (every n), pattern realizability (every level), and
  the finite core of Theorem F (`lemmaF_order_three`, `shadow_two_group_obstruction`,
  `isFlagType_iff_isPGroup`).
- Theorem B (correction closure) and the one-qubit phase criterion are supporting lemmas only:
  `corrections_preserve_algebra'`, `correction_mem_controlFamily'`, `correction_isGSC'`,
  `diagPhase_mem_hierarchy_iff'`. Their definitions (Pauli group, hierarchy, GSC, control family,
  diagPhase) moved from `Defs.lean` to `HierarchyDefs.lean`, so they are not in the Challenge.
- Lemma F is new: `F31Quadratic.lean`, `F31Dihedral.lean`, `F31Core.lean`, `LemmaF.lean`. The
  proof is the conceptual hand proof, with no enumeration of permutations of F_2^3 (see
  "Lemma F" below). The only `decide` calls are on closed facts about `ZMod 2` and on the
  coordinates of a sum of eight explicit vectors.

Theorem E (REPORT.md, Section 3.5): F(2,2) ∩ C_k(4) ⊆ GSC(4) for every k, hence
F(2,2) ∩ C(4) ⊆ GSC(4), at every conductor.

## Verdict

- No gap found in the hand steps of Theorem E, given the cited Wang and Zhang results and the
  finite computations.
- Two of the steps that extend the computation to every level are now machine-checked in Lean 4 for
  every number of qubits: Lemma P and pattern realizability. Theorem B and the one-qubit phase
  criterion behind Lemma M(c) are machine-checked too.
- Theorem E itself is not formalized (see "Not formalized" below).
- The finite core of Theorem F (Lemma F) is machine-checked by the conceptual argument. The operator
  layer of Theorem F (from F(3,1) unitaries to permutations of F_2^3) is not formalized.

## What was checked, and how

| Step | Status | Evidence |
| --- | --- | --- |
| Theorem B (closure of F(n_c, n - n_c) and GSC under corrections), every n | Lean | `correction_mem_controlFamily`, `correction_isGSC`, `corrections_preserve_algebra` |
| diag(1, λ) ∈ C_k(1) iff λ^(2^k) = 1, for k ≥ 1 (Lemma M(c) input) | Lean | `diagPhase_mem_hierarchy_iff` |
| Lemma P, all five cases, every n | Lean | `lemmaP_angle_free`, `lemmaP_anticomm`, `lemmaP_same_label_mu2`, `lemmaP_same_label_mu4`, `lemmaP_same_label_generic` |
| Pattern realizability, every level | Lean | `pattern_realizability` |
| Lemma F: non-flag π gives π t_a π⁻¹ t_b of order 3 | Lean | `lemmaF_order_three` |
| Lemma F: 2-group shadow obstruction, and the iff | Lean | `shadow_two_group_obstruction`, `isFlagType_iff_isPGroup` |
| `f22_symbolic.symbolic_table` implements exactly the Lean Lemma P | read line by line | see below |
| Pattern counts (1, 7, 39) and realizability at levels 6 to 9 | independent Python | `gen/audit_patterns.py`, `logs/audit_patterns.log` |
| Level-6 filter: 0 survivors | re-run | `gen/audit_rerun_mu32.py`, `logs/audit_rerun_mu32.log` |

### Lemma P versus the symbolic table

`f22_symbolic.symbolic_table` (sprint directory) encodes each case of Lemma P in the same way as the
Lean statements:

- The angles are λ = ζ_N^a, and the code drops Gaussian angles with `a % (N/4) == 0`. In Lean this
  is `a ^ 4 ≠ 1`, together with `a * star a = 1`.
- ν is `az - ay` when `ω(P, p) = 0` and `az + ay` otherwise. In Lean this is
  `ν = if omega w p = 0 then a * star b else a * b`.
- The three classes of ν are tested with `nu % (N/2) == 0` and `nu % (N/4) == 0`. In Lean they are
  `ν ^ 2 = 1`, `ν ^ 2 = -1` and `ν ^ 4 ≠ 1`.
- The transvection pairs `(L, t_p L)` correspond to `lemmaP_same_label_mu4`.
- The pair set `{(L, L) : p ∈ L}` corresponds to `lemmaP_same_label_generic`. The one-label cases
  correspond to `lemmaP_angle_free` with `p = 0` or `q = 0`.
- The distinct commuting labels give the single pair `(S, S)` with `S = span(p, q)`. This is the
  two-qubit form of `lemmaP_angle_free`: the only Lagrangian of F_2^4 that contains p and q is
  their span.
- Anticommuting labels give the empty set, as in `lemmaP_anticomm`.

So the μ_16 and μ_32 symbolic runs rest on a machine-checked Lemma P. The `--reduced` angle set,
one angle from each pair {λ, -λ}, is also justified by Lemma P: the pair sets depend on the angles
only through ν² and ν⁴, and these do not change under λ ↦ -λ.

### Pattern realizability

- Report convention (pairs i < j, three classes each). The counts at every level from 6 to 9 are
  1, 7 and 39 patterns for tuples of length 1, 2 and 3, and each pattern already occurs at level 6.
- Lean convention (all ordered pairs, i = j included). This also records whether λ_i ∈ μ_8. The
  counts are 2, 9 and 54, again all realized at level 6. The Lean theorem proves this finer
  statement for every level K: any three non-Gaussian 2^K-th roots of unity have
  32nd-root-of-unity witnesses with the same fine pattern.
- Level 5 (μ_16) realizes only 38 of the 39 coarse three-angle patterns. So level 5 does not reduce
  to level 6 or the other way round, and both exact runs are needed. The report runs both, at
  μ_16 for k = 5 and at μ_32 for every k ≥ 6. This is not a gap.

### The 39 level-6 patterns and their refutation

- No file of per-pattern refutation witnesses (e, P) exists yet. REPORT.md, Section 6, item 5,
  lists one as future certificate work.
- The refutation is the exhaustive μ_32 filter. It covers all 28 non-Gaussian angles, hence all 39
  patterns, over all 262,968 skeletons, and leaves 0 of 232,251,936 configurations.
- The reduced run was re-executed in this audit without writing to `results/`. It gave 42,166,544
  configurations and 0 survivors in 35.6 s, which matches the stored
  `results/f22_symbolic_N32_reduced.json`.

### Lemma F (finite core of Theorem F)

The Lean proof follows the hand proof step by step.

1. **Step Q** (`F31Quadratic.lean`). The cubic ANF coefficient of a coordinate of π is its weight
   parity, which is 0 for a bijection. Hence B_π(u, x) = π(u+x) + π(u) + π(x) + π(0) is
   biadditive and alternating, and B_π(u, x) = Φ_π(u ⨯ x) for a linear Φ_π (`bilin_eq_phi`). So
   every derivative D_a π(x) = π(x+a) + π(x) is affine with linear part x ↦ Φ_π(a ⨯ x)
   (`deriv_eq`).
2. **Step R** (`LemmaF.lean`). π is of flag type iff some derivative D_a π (a ≠ 0) is constant
   (`isFlagType_iff_const`). The hard direction builds the flag from the four-point fact: if
   D_a π ≡ c then π maps each coset of ⟨a⟩ onto a coset of ⟨c⟩ and each coset of ⟨a, u⟩ onto a
   coset of ⟨c, D_u π(0)⟩ (`bilin_mem_of_const`), and linear frames carry these to the standard
   flag ⟨e_0⟩ ≤ ⟨e_0, e_1⟩.
3. **Step K and Step W** (`F31Core.lean`). If no derivative is constant, every a ≠ 0 has
   Φ_π(a ⨯ x) ≠ 0 for some x. A case analysis on ker Φ_π gives a direction a whose derivative has
   rank-2 linear part (`stepK`). With b = D_a π(0), the involution τ_a t_b fixes exactly
   {π(0), π(a)}.
4. **Step D** (`F31Dihedral.lean`). In a dihedral group generated by two fixed-point-free
   involutions of an 8-element set whose product has exactly two fixed points, the product has
   order 3 (`orderOf_eq_three`): otherwise the orbit points give 9 or 10 distinct elements.
5. **Converse.** If D_a π ≡ c, every generator acts on F_2^3/⟨c⟩ by a translation, so every
   element g of the shadow group satisfies g^4 = 1 (`pow_four_of_mem_quotTransl`), and the group is
   a 2-group (`isPGroup_of_const`). The obstruction theorem then follows because an element of
   order 3 cannot lie in a 2-group.

## Subtleties found and how they were resolved

1. **Lemma P holds for every n.** The report states it for two qubits. In the Lean version, the
   distinct-commuting-labels case reads `(L, L)` with `p, q ∈ L`, and at n = 2 this is the single
   Lagrangian span(p, q). The non-Gaussian hypotheses are needed only in the angle-free part. The
   same-label cases need only |a| = |b| = 1, and the μ_2 case needs only |b| = 1.
2. **Pattern convention.** The report's 39 counts pairs i < j. The Lean theorem preserves a finer
   pattern, so it implies the report's statement.
3. **Level 5 versus level 6.** See above. Both computations are needed, and the report has both.
4. **Comparator instance paths.** The first package elaborated `Submodule (ZMod 2) _` through
   `CommRing (ZMod 2)` in the Challenge but through `Field (ZMod 2)` in the Solution. The two are
   definitionally equal but not syntactically equal. `Defs.lean`, and therefore the Challenge, now
   import `Mathlib.Algebra.Field.ZMod`. `gen/compare_elaborated.py` checks that all 9 targets and
   all 18 Challenge definitions elaborate identically under `pp.all` and have equal kernel
   `Expr.hash` values (types, and values of definitions).

## Not formalized

Theorem E also uses the following inputs, none of which is formalized here:

- Wang and Zhang: level-four-gsc (C_4(n) ⊆ GSC(n)), two-group-chamber, tool-blocks, tool-unique,
  C(3) ⊆ GSC(3), control-form, fib-sharp-small.
- The Stage-1 skeleton enumeration (262,968 skeletons, `f22_skeleton.py`).
- The symplectic transport of pair sets.
- The exact μ_16 and μ_32 runs.

A complete formalization would need these as Lean theorems, together with a certificate layer for
the finite computations without `native_decide` (REPORT.md, Section 6, item 5). Theorems A, C and
D and Corollary E1 rest on the same Wang and Zhang inputs and are not formalized either.

## Reproduce

Run these from `lean-palomar-v2/`, with `$HOME/.elan/bin` on `PATH`:

```
LEAN_NUM_THREADS=1 lake build ChallengeSemiClifford4Q SolutionSemiClifford4Q
python3 gen/make_palomar.py              # regenerate Challenge and Main from gen/statements.py
python3 gen/check_palomar.py             # static Palomar checks
python3 gen/compare_elaborated.py DIR    # comparator emulation (DIR outside the package)
python3 gen/audit_patterns.py            # independent pattern counts
(cd .. && uv run python lean-palomar-v2/gen/audit_rerun_mu32.py)   # level-6 re-run
```
