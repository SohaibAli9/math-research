# Lean plan: Erdős 137, k = 3

Target in Formal Conjectures: `FormalConjectures/ErdosProblems/137.lean`. FC states

```lean
theorem erdos_137 : ∃ k ≥ 3, ∃ n, (∏ x ∈ Finset.Ioc n (n + k), x).Powerful
```

(`research open`). The `k = 3` instance of its negation is

```lean
∀ n : ℕ, ¬ (∏ x ∈ Finset.Ioc n (n + 3), x).Powerful
```

This is the conclusion of the theorem below. It does **not** settle `erdos_137`, which concerns every `k ≥ 3`.

## 1. Done and kernel-checked: the conditional theorem

File: `lean/Erdos137K3.lean`, 268 lines, sha256 `8f6ed1c460ffe629556c331ca1f46ce809f85581b74b6e2ae85b26629d26c534`.

```lean
theorem Erdos137K3.erdos_137_k3 (h1 : EMW_main) (h2 : EMW_progression_sqrt3) (h3 : TheoremB) :
    ∀ n : ℕ, ¬ (∏ x ∈ Finset.Ioc n (n + 3), x).Powerful
```

* Compiles with no `sorry`. `#print axioms` gives `[propext, Classical.choice, Quot.sound]`.
* Toolchain: Lean `v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (tag `v4.36.0`).
* Reproduce: `cd lean && source env.sh && lean Erdos137K3.lean`. `env.sh` points `LEAN_PATH` at an existing Mathlib build. It is used read-only: plain `lean`, no `lake`, nothing written outside `lean/`. A fresh `lake` project pinned to the same Mathlib revision works equally well.
* `Nat.Full` and `Nat.Powerful` are copied verbatim from `FormalConjecturesForMathlib/Data/Nat/Full.lean`, so the conclusion is literally FC's predicate.

What the Lean proof does:

1. **Product.** `∏ x ∈ Ioc n (n+3), x = (n+1)(n+2)(n+3)` (`prod_Ioc_three`).
2. **Coprime splitting.** `(a*b).Powerful` with `a.Coprime b` implies `a.Powerful` and `b.Powerful`.
3. **Even centre.** All three factors are powerful, contradicting `h1` with `d = 1`.
4. **Odd centre `N = n + 2`.**
   * `N` and `N^2 - 1 = (n+1)(n+3)` are powerful, so `P N = P (N^2-1) = 1`.
   * `h2` with `D = 1` and `C₂ = 15.625` gives `A * log W_*(N) < 15.625`.
   * `A = 2 - 19√3/18 > 0.171724`, using `√3 < 1.7320509`.
   * `log 2 > 0.6931471803` (Mathlib's `Real.log_two_gt_d9`), so `W_*(N) < 2^132`.
   * `N b^3 ≤ W_*(N)`, because `b ∣ T(N)` for powerful `N`.
   * `h3` finishes.

### Faithfulness audit of the hypotheses

Each definition was compared line by line with `refs/EMW.tex`.

| Lean | EMW source | Notes |
|---|---|---|
| `EMW_main : ∀ n d, 0 < d → d < n → (n-d).Powerful → n.Powerful → (n+d).Powerful → 3 ≤ d` | Thm 1.1 `I:main`, l.238 | `n - d` is exact since `d < n`. EMW's "powerful" includes 1; FC's agrees on positive integers. |
| `P`, `T`, `Eplus`, `Wstar` | Def 15.1 `def:simple`, Def 15.2 `def:weight`, l.12985 | Real powers `3.09`, `1.801` via `Real.rpow`. Lean's scientific literals are exact rationals. |
| `bI = √3`, `R = 8b/3 - 1/b`, `Y = 2 - 2/b`, `A = Y - R/6`, `A0 = A` | eq. `A:constants`, l.13004 | Only the interval `b = √3` is used. |
| `C2 N D` | table in Thm 15.3, row `b = √3` | All five entries are transcribed, not only the one used. |
| `EMW_progression_sqrt3 : ∀ N D, 0 < D → D < N → N.Coprime D → A log N + A0 log(W_*/N) < C2 + Y log P(N) + R/2 log P(N²-D²) + 5R/6 log D` | Thm 15.3 `A:progression`, l.13015 | Natural logarithms. `N² - D²` is exact since `D < N`. |
| `TheoremB` | PROOF.md, Theorem B | The computational statement (Section 2 below). |

## 2. Remaining hypotheses: what discharging each would take

### 2a. `TheoremB` (our computation)

Statement:

```lean
∀ N, 3 ≤ N → Odd N → N.Powerful → N * oddExpPart N ^ 3 ≤ 2 ^ 132 → ¬ ((N-1)*N*(N+1)).Powerful
```

It splits into two parts of very different difficulty.

**(i) Witnesses: easy.** For each candidate `N` produced by the search (`witnesses-K132.json`), the certificate shows `odd(N-1)` is not powerful, in one of two forms:

* **Simple prime.** `p ∣ N-1` and `¬ p^2 ∣ N-1` with `p < 10^6`: `norm_num` (`Nat.Prime p` via the `Nat.Prime` norm_num extension) plus `decide` on the divisibility facts.
* **Cofactor.** Needs one formalized lemma: if `z` has no prime factor below `p`, `z < p^5`, and `z` is not a square or a cube, then `z` is not powerful. The arithmetic facts are checked by `norm_num` and `Nat.sqrt`. "No prime factor below `p`" for `p` up to about `10^6` is a `decide`-heavy but routine check; a cheaper `gcd`-with-primorial formulation also works.

Effort: about 1 to 2 days, plus kernel time proportional to the number of candidates.

**(ii) Completeness of the enumeration: hard.** This is the content of PROOF.md Sections 6 and 7: every pair with `N b^3 ≤ 2^132` is among the candidates. Formalizing it means:

1. **Imaginary quadratic orders.** `ℤ[√-b]` (S1) and `ℤ[(1+√-b)/2]` (S2) as concrete rings. Mathlib has `Zsqrtd`; the half-integral ring would be built as `ℤ × ℤ` with explicit multiplication, or via a quadratic-algebra structure if the Mathlib version provides one.
2. **Ideal lemmas.** Lemma 6.1 (divisor ideals `K_u`), the ideal at 2, Lemma 6.2 (two lattices), Lemma 6.3 (normal form of `J`) and Lemma 6.5 (converse). They need ideal products, conjugation, the norm/index identity `𝔞𝔞̄ = N(𝔞)O`, and "an ideal containing a principal ideal of the same norm equals it". Mathlib's Dedekind-domain and `Ideal.absNorm` API covers this in principle. Connecting it to explicit Hermite-normal-form lattices is the bulk of the work.
3. **The cone enumeration.** Reduced bases, the three unimodular cones, the sign test (an integer binary form that is ±1 at an interior point must have mixed signs), and Stern-Brocot completeness (every primitive interior point is reached). This is self-contained combinatorics, about 1 to 2 weeks.
4. **A verified enumerator, executed.** The C++ run took about 9.5 CPU-hours (Section 9 of PROOF.md). Options:
   * **Kernel evaluation (`decide`):** infeasible. Kernel reduction is orders of magnitude slower than compiled code, even with GMP-accelerated `Nat` literals.
   * **`native_decide` / `Lean.ofReduceBool` on a Lean implementation proven equal to the specification:** plausible. A Lean port with `Int` arithmetic is perhaps 3 to 20 times slower than the checked C++, so tens to a hundred-odd CPU-hours, split into one lemma per job (1415 jobs). The trust base then includes the Lean compiler, the runtime and GMP. Mathlib does not accept `native_decide`; a standalone repository could.
   * **Certificates:** no succinct certificate is known. A trace of every pruned cone has the size of the search tree, far too large to replay.

Honest estimate for (ii): several person-weeks of formalization, plus about 100 CPU-hours of `native_decide`, with the compiler in the trust base. Not a short sprint.

### 2b. `EMW_main`, `EMW_progression_sqrt3`

These are the analytic core of a roughly 15 000-line preprint posted 14 Dec 2026. As of 15 Dec 2026:

* the `openai/math` repository has no Lean formalization of EMW's main results;
* `formalization.yaml` has no EMW entry;
* the comparator challenges cover abc-type statements, not EMW.

Discharging these hypotheses is out of scope. The realistic path is to keep them as named hypotheses and replace them if and when OpenAI or others formalize EMW. A note on `EMW_main` for `d = 1`: inside EMW it is itself Theorem 15.3 plus EMW's own step-1 search, so both of our EMW hypotheses ultimately rest on Theorem 15.3 and on computations.

## 3. Proposed FC-side contribution

Formal Conjectures records statements, not proofs. Suggested additions to `137.lean`:

```lean
/-- The case `k = 3`: a product of three consecutive positive integers is never powerful.
Proved conditionally on Theorems 1.1 and 15.3 of [EMW] and a finite lattice computation
(see erdos-137-k3 sprint record). -/
@[category research open, AMS 11]
theorem erdos_137.variants.three : ∀ n, ¬ (∏ x ∈ Finset.Ioc n (n + 3), x).Powerful := by
  sorry
```

It stays `research open` until the EMW dependency is refereed or formalized and the computation is independently replicated. Do not open an FC PR without the user's go-ahead: that would be an outbound publication.

## 4. Suggested order of work

1. Keep `lean/Erdos137K3.lean` as the reference conditional statement. Done.
2. Witness checking (2a(i)) for all candidates from `witnesses-K132.json`: 1 to 2 days.
3. Formalize the elementary half of Theorem B: Lemma 3.6 and the 2-adic table. Easy, and it pins the exact search specification in Lean.
4. Decide whether the `native_decide` route (2a(ii)) is acceptable for the intended venue. If not, the honest Lean claim stays "conditional on EMW and on Theorem B".
