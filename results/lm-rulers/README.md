# Linear-multiplicity rulers, Problem 7

**Prior-art stop, 2026-12-14 UTC.** Luke Ivers has posted a [complete affirmative Lean solution](https://github.com/lukeivers/linear-multiplicity-rulers-lean4/tree/bfdae1d21febf81a3876474c0b150ec1032997b9) for every positive integer size. This directory records the screening decision only. No original result or independent Lean replay is claimed.

## Target

Aditya Gupta and Kevin O'Bryant, [Optimal Diameters of High Multiplicity g-Golomb Rulers, v2](https://arxiv.org/pdf/2605.14229v2#page=14), Sections 5.1 and 7, Problem 7, ask “Is L(n) equal to the greedy bound for all n? This holds at least for n ≤ 250.”

The [DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/7b465cb0ddde5a4b2c23aad4f2c545ce8600ae14/FormalConjectures/Arxiv/2605.14229/LinearMultiplicityRulers.lean) fixes the integer bound and requires a normalized witness.

```lean
theorem lm_diameter_attains_gap_bound :
    ∀ n : ℕ, 1 ≤ n → ∃ A : Finset ℕ,
      0 ∈ A ∧ A.card = n ∧ IsLMRuler A ∧ A.sup id = gapLowerBound n := by
  sorry
```

The finite interval in `IsLMRuler` suffices because a difference greater than the largest mark has count zero. The bound sums the first n minus one terms in the list containing d minus one copies of each d starting at 2. Attainment settles the exact minimum [OEIS A392517](https://oeis.org/A392517) and hence its leading asymptotic constant. A finite extension of the paper's computations alone would leave the universal quantifier open.

## Why the gate closed

GitHub code search for `lm_diameter_attains_gap_bound` found Ivers's commit `bfdae1d21febf81a3876474c0b150ec1032997b9`. Direct text comparisons matched all three [definitions](https://github.com/lukeivers/linear-multiplicity-rulers-lean4/blob/bfdae1d21febf81a3876474c0b150ec1032997b9/LinearMultiplicityRulers/Defs.lean#L19-L28) and the [theorem statement](https://github.com/lukeivers/linear-multiplicity-rulers-lean4/blob/bfdae1d21febf81a3876474c0b150ec1032997b9/Solution.lean#L18-L21) with DeepMind's declarations. The namespace differs. The [proof](https://github.com/lukeivers/linear-multiplicity-rulers-lean4/blob/bfdae1d21febf81a3876474c0b150ec1032997b9/LinearMultiplicityRulers/Proof.lean#L6442-L6456) handles the singleton, then writes n minus one as k(k−1)/2 + r with 0 ≤ r < k. It forms prefix sums of blocks that alternate the largest and smallest unused gap in each interval. For k below 42 it uses a kernel-checked finite computation. For k at least 42 it counts consecutive sums inside and across block boundaries. Both branches conclude the full LM condition.

I checked the SHA-256 values of the six Lean files and comparator configuration against the [author's verification receipt](https://github.com/lukeivers/linear-multiplicity-rulers-lean4/blob/bfdae1d21febf81a3876474c0b150ec1032997b9/VERIFICATION_RECEIPT.json), dated 2026-12-13. All seven matched. The receipt reports six accepted comparator checks and only `propext`, `Classical.choice`, and `Quot.sound`. The two placeholders in `Challenge.lean` belong to the statement file. The solution imports the proved modules separately. These source and integrity checks do not constitute a local kernel replay.

The bounded web, GitHub, [Palomar](https://data.palomar-registry.org/recent.json) and [certXiv](https://certxiv.org/api/v1/papers?q=linear-multiplicity%20rulers&scope=native&view=summary&limit=3) searches used the theorem name, title, arXiv identifier or OEIS number. I found no separate registry record in the 200 recent Palomar entries checked or the certXiv native searches. The prior-art decision rests on the public proof and its own receipt. DeepMind's open label alone is insufficient evidence of novelty.

The proposed exact pair-count verifier, gap permutations and lower-bound analysis were cancelled under the explicit stop rule. No local verifier output exists. Source copies are in `/root/data/math-research/lm-rulers/` as `gupta-obryant-v2.pdf`, `LinearMultiplicityRulers.lean` (Git blob `b63e7da13326642a29450cfe17f1c11880c596ed`), and `ivers/`.
