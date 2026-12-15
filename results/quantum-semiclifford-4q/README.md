# Four-qubit Clifford hierarchy at level five

**Theorem.** Every four-qubit gate at level five is generalized semi-Clifford, i.e. `C_5(4) ⊆ GSC(4)`.

This proves the level-five instance of [Wang and Zhang, Conjecture 2](https://arxiv.org/abs/2610.06402). The proof is informal and computer-assisted. It passed a [fresh-context cross-provider audit](OPUS_ADVERSARIAL_AUDIT.md) with minor notes, now addressed in the reports. The general four-qubit inclusion for `k ≥ 6` remains open.

## Proof

1. [Case (i)](CASE1_REPORT.md) rules out gates with no Pauli pair. For every `U ∈ C_5(4)` some nonidentity Pauli maps to a Pauli up to sign. Input and output Cliffords send the pair to the same control Z with matching sign. The resulting gate commutes with Z and has the form `diag(A,B)`.
2. [Case (ii)](CASE2_REPORT.md) proves that every such one-control gate in `C_5(4)` is GSC, including when both blocks are non-Clifford. Its reductions use [Theorem E](REPORT.md) for a pair of dimension two and [Theorem F](F31_REPORT.md) for dimension three. Clifford invariance gives the conclusion for U.

Theorems E and F cover `F(2,2)` and `F(3,1)` at every level and conductor. Theorem F uses Corollary E1 to reduce to Theorem E.

**Trust base.** The proof uses Wang and Zhang's Gaussian certificates (1,020 classes), their cited hand theorems, the Cui, Gottesman and Krishna diagonal criterion, and Theorem E's exact level-five enumeration (262,968 skeletons, 29,445,792 configurations, zero survivors in two implementations). The independent scripts below check finite claims in the new cases and Lemma F. They do not replay the Gaussian certificates or Theorem E's enumeration.

## Lean 4 scope

Palomar v2 selects **nine targets** in namespace `SemiClifford4Q` on Lean and Mathlib v4.36.0.

| Result | Selected declarations |
| --- | --- |
| Lemma P, all five Pauli-rotation cases for every number of qubits | `lemmaP_angle_free`, `lemmaP_anticomm`, `lemmaP_same_label_mu2`, `lemmaP_same_label_mu4`, `lemmaP_same_label_generic` |
| Realization of angle patterns by 32nd roots of unity | `pattern_realizability` |
| Lemma F, the permutation argument on three bits, proved without enumerating permutations | `lemmaF_order_three`, `shadow_two_group_obstruction`, `isFlagType_iff_isPGroup` |

The [proof library](../../lean/SemiClifford4Q/) also proves correction closure (Theorem B) and the known one-qubit phase criterion as supporting results. The [solution](../../lean/SolutionSemiClifford4Q.lean) uses only `propext`, `Classical.choice` and `Quot.sound`, with no `sorry`, `native_decide` or `bv_decide`. The [challenge](../../lean/ChallengeSemiClifford4Q.lean) deliberately leaves one placeholder per target.

**The full inclusion is informal.** The operator layer and induction of Theorem F, Theorem E and its finite computations, and Cases (i) and (ii) remain outside the formalization. See the [formalization audit](FORMALIZATION_AUDIT.md), [comparator](../../lean/comparator-semiclifford-4q.json) and [metadata](../../lean/palomar/semiclifford-4q/formalization.yaml). [AUDIT.md](AUDIT.md) records the earlier package.

## Reproduction

Run from the repository root with the pinned Lean toolchain and Python 3 with NumPy installed.

```bash
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1
(cd lean && lake build ChallengeSemiClifford4Q SolutionSemiClifford4Q)
cd results/quantum-semiclifford-4q/verification
python3 -I -B audit_case1.py
python3 -I -B audit_case2.py
python3 -I -B audit_lemmaF.py
```

Case 2 reads the bundled [witness data](verification/f13_verify_survivor_cs.json) by default. Compare the output with the [audit](OPUS_ADVERSARIAL_AUDIT.md). Expect zero moving-plane survivors, 64 exceptional cubic cases, 66 surviving frames all with equal Lagrangians, and support size 32 in all 12 witness examples. Of 40,320 permutations, 29,568 have an order-three witness and 10,752 have a constant derivative. References to other scripts, logs and data in the reports describe the original sprint workspace.
