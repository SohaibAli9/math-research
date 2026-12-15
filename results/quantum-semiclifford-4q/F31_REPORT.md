# The F(3,1) case of the four-qubit generalized semi-Clifford conjecture: a permutation-shadow theorem

This report proves the F(3,1) case of [Wang and Zhang, Conjecture 2](https://arxiv.org/abs/2610.06402)
at every level and conductor. The full four-qubit inclusion is proved through level five.

Sprint directory: `/root/.local/share/vps-scratch/maths-sprints/quantum-semiclifford-4q/`. New files are in
`f31/` and `results/f31_*.json`. Notation, labels and paper keys are as in `REPORT.md`.

---

## 0. Bottom line

**Proved (new): Theorem F.** If U ∈ C(4) and U A_S U† = A_T with S, T isotropic of dimension 3, then the
control permutation of U is of flag type. Hence

    F(3,1) ∩ C(4) ⊆ F(2,2) ∩ C(4) ⊆ GSC(4)      (every level k, every conductor).

Equivalently, **no gate of the Clifford hierarchy on four qubits has a non-flag-type F(3,1) structure.**
A counterexample of type (iii) in `REPORT.md` cannot exist, so the requested counterexample hunt has
nothing to find in this class. The exact search below confirms this as a consistency check; it is not
part of the proof.

- The proof is short and almost entirely by hand. It uses one new idea, the **permutation shadow**: a gate
  that normalizes A_T permutes the 8 minimal projections of A_T, and this gives a homomorphism into
  Sym(F_2^3) ≅ S_8 that sends Paulis to translations and the correction h_v to π t_a π^{-1}.
- The finite core (Lemma F) has a complete hand proof: a non-flag permutation of F_2^3 always has a
  correction shadow τ_a and a Pauli shadow t_b whose product has order 3. A 2-group cannot contain an
  element of order 3.
- Inputs from `REPORT.md`: Theorem A (GSC ⇔ Γ(U) finite 2-group, n ≤ 4), Theorem B (closure under
  corrections), Corollary E1 (flag type ⇒ F(2,2)) and Theorem E (F(2,2) ∩ C(4) ⊆ GSC(4)). Theorem E is the
  only input that rests on a computer enumeration.

**By-product (every n).** For every n, F(3, n − 3) ∩ C_5(n) ⊆ F(2, n − 2) (Corollary F2). At level 5 this
needs only the paper's level-4 theorem, not Theorem E.

**Combined theorem.** C_5(4) ⊆ GSC(4). [Case (i)](CASE1_REPORT.md) gives a Pauli pair, which
Cliffords normalize to the same control Z on both sides. [Case (ii)](CASE2_REPORT.md) proves GSC
for the resulting one-control gate, using [Theorem E](REPORT.md) at level five and Theorem F.
Theorem F itself uses Corollary E1 and Theorem E. The general inclusion for k ≥ 6 stays open.

The [audited informal proof](OPUS_ADVERSARIAL_AUDIT.md) uses Wang and Zhang's Gaussian certificates,
their cited hand theorems, the CGK diagonal criterion and Theorem E's 29,445,792-configuration
level-five enumeration. The nine Lean targets cover the five cases of Lemma P for every n,
32nd-root pattern realizability and three conceptual Lemma F theorems. Theorem E, Theorem F's
operator layer and induction, both cases and the combined theorem remain informal.

**Verification.** All arithmetic is exact: F_2, integer permutations of F_2^3, and integer phases modulo
2^20. No floating point is used.

| Check | Method | Result |
|---|---|---|
| Lemma F, all 40,320 permutations of F_2^3 | `f31/perm_classes.py`: affine classes and group closure orders | 4 affine classes; both non-flag classes fail the local 2-group test |
| Lemma F, all 40,320 (independent code) | `f31/witness.py`: flag type as membership in AGL·Syl·AGL, plus explicit order-3 elements τ_a t_b | 29,568 non-flag permutations, every one with an order-3 witness; 10,752 flag-type, none with one |
| The hand proof of Lemma F, step by step | `f31/rank_check.py` | B bilinear for all 40,320; flag ⇔ radical ⇔ rank ≤ 1; 602,112 (π, a, b) instances of Step W, all with order 3 and exactly 2 fixed points |
| Lemma F finite core in the Lean 4 kernel | `f31/lean/LemmaFKernel.lean`: core Lean, `decide +kernel`, no `native_decide`, no Mathlib | see Section 5.3 |
| Theorem F on actual gates | `f31/monomial_check.py`: exact levels of monomial F(3,1) gates, C kernel and pure-Python oracle | 120 of 120 non-flag gates have level > 7; flag-type and affine controls reach levels 1 to 7; the two oracles agree on all 240 gates |

---

## 1. Setting and definitions

- U ∈ U(16) is a four-qubit gate, P̄ = P̄(4) is the projective Pauli group, and h_v = U P_v U† is a correction.
- **F(3,1) structure.** Let S, T ≤ F_2^8 be isotropic of dimension 3 with U A_S U† = A_T. This is
  `REPORT.md`'s F(3,1), the 3-GSC gates (paper Lemma `control-form`).
- **Labels.** Fix bases s_1, s_2, s_3 of S and t_1, t_2, t_3 of T, with Hermitian representatives P_{s_i},
  P_{t_i}. For x ∈ F_2^3, E^S_x is the joint eigenprojection of the P_{s_i} with eigenvalues (−1)^{x_i}. These
  are the 8 minimal projections of A_S, each of rank 2. Define E^T_y the same way.
- **Control permutation.** Conjugation by U is an algebra isomorphism A_S → A_T, so it maps minimal
  projections to minimal projections: U E^S_x U† = E^T_{π(x)}. This defines π = π_U ∈ Sym(F_2^3).
  - A different choice of bases or signs changes π to α π β with α, β affine.
  - In `REPORT.md`'s normal form U = C_1 (Σ_x |π(x)⟩⟨x| ⊗ V_x) C_2, this is the same π up to affine maps.
- **Syndromes.** For w ∈ F_2^8, write s_S(w) = (ω(w, s_i))_i and s_T(w) = (ω(w, t_i))_i. Then
  P_w E^S_x P_w† = E^S_{x + s_S(w)}, and likewise for T. Both maps are onto F_2^3, because S and T are isotropic
  of dimension 3.
- **Translations and shadows.** t_b(y) = y + b, and T_3 = {t_b} is the translation group. For a ∈ F_2^3, the
  **shadow** of a is τ_a := π t_a π^{-1}.
- **Flag type** (as in `REPORT.md`, Corollary E1). π is of flag type if π = α ∘ ρ ∘ β with α, β affine and
  ρ preserving a complete affine flag 0 < W_1 < W_2 < F_2^3. "Preserving" means that ρ maps every coset of
  each W_i onto a coset of W_i. This notion is invariant under π ↦ α π β.

## 2. The shadow homomorphism

**Lemma S.** Let 𝒩 be the group of unitaries g with g A_T g† = A_T, taken modulo scalars. Define
sh(g) ∈ Sym(F_2^3) by g E^T_y g† = E^T_{sh(g)(y)}. Then:

1. sh is a group homomorphism.
2. sh(P_w) = t_{s_T(w)} for every Pauli P_w. In particular sh(P̄) = T_3.
3. For every v ∈ F_2^8, h_v ∈ 𝒩 and sh(h_v) = π t_{s_S(v)} π^{-1} = τ_{s_S(v)}.

*Proof.*

- (1) Elements of 𝒩 induce automorphisms of A_T. These automorphisms permute the minimal projections, and
  scalars act trivially.
- (2) P_w P_t P_w† = ±P_t, so P_w normalizes A_T. The second statement follows from the syndrome rule in
  Section 1.
- (3) h_v A_T h_v† = A_T by Theorem B. For the formula:

      h_v E^T_y h_v† = U P_v (U† E^T_y U) P_v† U† = U P_v E^S_{π^{-1}(y)} P_v† U† = U E^S_{π^{-1}(y) + a} U† = E^T_{π(π^{-1}(y) + a)},

  with a = s_S(v). ∎

**Consequence.** If H ≤ 𝒩 is a finite 2-group, then sh(H) ≤ Sym(F_2^3) is a 2-group. In particular, if
⟨P̄, h_v⟩ is a finite 2-group, then so is ⟨T_3, τ_{s_S(v)}⟩, and every product τ_a t_b has 2-power order.

## 3. Lemma F (finite core, hand proof)

**Lemma F.** For π ∈ Sym(F_2^3) the following are equivalent:

- (i) π is of flag type;
- (ii) there is a ≠ 0 such that D_a π(x) := π(x + a) + π(x) is constant in x;
- (iii) for all a, b ∈ F_2^3, the permutation τ_a t_b = π t_a π^{-1} t_b has 2-power order.

Moreover, if π is not of flag type, there are a ≠ 0 and b ≠ 0 such that τ_a t_b has order exactly 3.

Theorem F uses only "not (i) ⇒ not (iii)", in the explicit order-3 form. The other implications are
included for completeness.

### 3.1 Step Q: every permutation of F_2^3 is quadratic

- Each coordinate function of π is balanced: it takes the value 1 on 4 points. So it has even weight.
- The coefficient of x_1 x_2 x_3 in the algebraic normal form is the parity of the weight, which is 0.
  So every coordinate has degree ≤ 2.
- Hence B(x, y) := π(x + y) + π(x) + π(y) + π(0) is F_2-bilinear, symmetric and alternating (B(x, x) = 0).
- Consequently D_a π(x) = B(a, x) + D_a π(0) is affine in x. Its linear part M_a := B(a, ·) satisfies
  M_a(a) = 0.

### 3.2 Step R: flag type ⇔ some D_a π is constant

- (⇐) Suppose D_a π ≡ c with a ≠ 0. Then c ≠ 0 by injectivity, and π maps each coset of ⟨a⟩ onto a coset
  of ⟨c⟩.
  - The induced map π̄: V/⟨a⟩ → V/⟨c⟩ is a bijection between two affine planes over F_2. Every such
    bijection is affine, since AGL(2,2) ≅ S_4 acts as the full symmetric group on the 4 points.
  - So π̄ maps parallel classes of lines to parallel classes of lines. For any plane W_2 ⊃ ⟨a⟩, it therefore
    maps the W_2-cosets onto the W'_2-cosets of a plane W'_2 ⊃ ⟨c⟩.
  - Choose linear β, α^{-1} that carry the standard flag ⟨e_1⟩ < ⟨e_1, e_2⟩ to (⟨a⟩, W_2) and to
    (⟨c⟩, W'_2) respectively. Then ρ = α π β preserves the standard flag, and π = α^{-1} ρ β^{-1}.
- (⇒) Write π = α ρ β, where ρ preserves the cosets of W_1 = ⟨w⟩. Then ρ(x + w) = ρ(x) + w. With
  β(x) = L x + d, this gives π(x + L^{-1} w) = π(x) + L_α w, where L_α is the linear part of α.

### 3.3 Step K: a non-flag π has a direction with a rank-2 derivative

- Let Φ: V → V be the linear map with Φ(e_1) = B(e_2, e_3), Φ(e_2) = B(e_1, e_3) and Φ(e_3) = B(e_1, e_2).
- Expanding bilinearly gives B(a, x) = Φ(a × x), where a × x is the cross product over F_2.
- For a ≠ 0, the map x ↦ a × x has kernel ⟨a⟩, and its image lies in a^⊥ = {u : a·u = 0}, because
  a·(a × x) = 0. Since 3 − 1 = 2 = dim a^⊥, the image is exactly a^⊥.
- So M_a = 0 iff a^⊥ ⊆ ker Φ. Every 2-dimensional subspace of F_2^3 is a^⊥ for some a ≠ 0.
- By Step R, π is non-flag iff dim ker Φ ≤ 1. In that case rank M_a = 2 − dim(a^⊥ ∩ ker Φ), and:
  - if ker Φ = 0, then rank M_a = 2 for every a ≠ 0;
  - if ker Φ = ⟨κ⟩, then rank M_a = 2 for each of the 4 vectors a with a·κ = 1.
- In both cases there is an a ≠ 0 with ker M_a = ⟨a⟩.
- Remark: rank Φ ∈ {0, 1, 2, 3} separates the 4 affine classes of 3-bit permutations, of sizes 1344, 9408,
  18816 and 10752. The flag-type permutations are exactly those with rank Φ ≤ 1 (machine-checked).

### 3.4 Step D: the dihedral count

Let τ, t be fixed-point-free involutions of a finite set, and let g = τ t.

- The union of the two perfect matchings τ and t is a disjoint union of even cycles that alternate between
  τ-edges and t-edges. A doubled edge, where τ and t swap the same pair, counts as a cycle of length 2.
- On a cycle of length 2m, g acts as a rotation by two steps:
  - if m = 1, g fixes both points;
  - if m ≥ 2, g acts as two disjoint m-cycles and has no fixed points.
- On 8 points, suppose g has exactly 2 fixed points. Then there is exactly one cycle of length 2. The other
  6 points form cycles of length 2m ≥ 4 whose lengths add up to 6, so they form a single 6-cycle.
- Hence g has cycle type (1, 1, 3, 3) and order 3.

### 3.5 Step W: the witness

- Let π be non-flag. Pick a as in Step K, pick any x_0, and put b := D_a π(x_0). Then b ≠ 0, because π is
  injective and a ≠ 0.
- τ_a is conjugate to t_a, so both τ_a and t_b are fixed-point-free involutions.
- Fixed points of g = τ_a t_b:
  - g(y) = y iff π(σ(y + b) + a) = y, where σ = π^{-1};
  - with x = σ(y + b), which is a bijective change of variables, this holds iff D_a π(x) = b.
- D_a π is affine with a rank-2 linear part, and b lies in its image. So it takes the value b on exactly
  one coset of ⟨a⟩, that is, at exactly 2 points.
- By Step D, g has order 3.

This gives "not (i) ⇒ not (iii)" in the order-3 form.

### 3.6 The remaining implications

- (ii) ⇔ (i) is Step R.
- (i) ⇒ (iii):
  - Write π = α ρ β with ρ ∈ Stab(𝓕) for an affine flag 𝓕. Then π T_3 π^{-1} = α ρ T_3 ρ^{-1} α^{-1}.
  - This group lies in α Stab(𝓕) α^{-1} = Stab(α𝓕), because T_3 ≤ Stab(𝓕).
  - T_3 ≤ Stab(α𝓕) as well, since translations preserve every coset partition.
  - Stab(α𝓕) is a 2-group of order 2^7 by paper Lemma `tool-flags`(1). So ⟨T_3, π T_3 π^{-1}⟩ is a 2-group.

### 3.7 Explicit representatives (hand-checkable)

The values below are written as tables of images of 0, ..., 7, with the bits of x in the order x_0 + 2 x_1 + 4 x_2.

- **Rank-2 class (18,816 permutations).** π = (0, 1, 2, 3, 4, 6, 7, 5), the 3-cycle 5 → 6 → 7 → 5.
  - With a = b = 4, τ_4 t_4 = (1 3 2)(5 6 7). Its fixed points are 0 and 4, so it has order 3.
- **Rank-3 class (10,752 permutations).** π = (0, 1, 2, 4, 3, 6, 7, 5).
  - With a = b = 1, τ_1 t_1 has order 3.

Both examples come from `results/f31_witness.json`. The first was also checked by hand.

## 4. Theorem F

**Theorem F.** Let U ∈ C(4) with U A_S U† = A_T, where S and T are isotropic of dimension 3. Then π_U is of
flag type. Consequently U ∈ F(2,2) by Corollary E1, so U ∈ GSC(4) by Theorem E. In particular:

- F(3,1) ∩ C(4) ⊆ GSC(4);
- residual class (iii) of `REPORT.md` is empty at every level.

*Proof.* We prove, by induction on k, the claim

> Claim(k): every U ∈ C_k(4) with a 3-dimensional pair (S, T) has a control permutation of flag type.

**Base case, k ≤ 4.**

- U is GSC by Theorem `level-four-gsc`, so Γ(U) is a finite 2-group by Theorem A.
  (The paper's proof of `level-four-gsc` shows this directly.)
- For any v and w, both h_v and P_w lie in Γ(U), so ⟨P_w, h_v⟩ is a finite 2-group.

**Inductive step, k ≥ 5.**

- Let v ∈ F_2^8. By Theorem B, h_v ∈ C_{k−1}(4) satisfies h_v A_T h_v† = A_T. Its control permutation for
  the pair (T, T) is the shadow sh(h_v) = τ_{s_S(v)}, by Lemma S(3).
- By Claim(k − 1), this permutation is of flag type. By Corollary E1, h_v ∈ F(2,2). By Theorem E, h_v is GSC.
- By Theorem A, Γ(h_v) is a finite 2-group. Moreover h_v² = U P_v² U† is scalar, and h_v normalizes Γ(h_v).
  Hence ⟨P̄, h_v⟩ ≤ Γ(h_v)⟨h_v⟩ is a finite 2-group. (This is the argument of Corollary A1.)

**Conclusion, in both cases.** Suppose π_U were not of flag type.

- Lemma F gives a and b with τ_a t_b of order 3.
- Choose v with s_S(v) = a and w with s_T(w) = b. Both exist because the syndrome maps are onto.
- By Lemma S, sh(h_v P_w) = τ_a t_b has order 3.
- But sh(⟨P_w, h_v⟩) is the image of a finite 2-group, hence a 2-group. Contradiction.

So π_U is of flag type. The consequences follow from Corollary E1 and Theorem E. ∎

**Remarks.**

1. Only one correction h_v and one Pauli P_w are needed. The local data (one correction at a time) is
   already enough. This is exactly why F(3,1) escapes the local-to-global problem (LG4) that blocks
   the general case.
2. The argument never looks at the target blocks V_x or at the conductor. Whatever the blocks are, a
   non-flag control permutation is incompatible with the hierarchy.
3. A sharper statement follows. Let U ∈ C(4) be GSC via a pair (L, M), and let S ≤ L have dimension 3. Then
   the control permutation of the induced F(3,1) structure is of flag type. This is consistent with paper
   Proposition `tool-monomial` (n ≤ 4: GSC hierarchy gates have flag-preserving monomial cores).

**Corollary F2 (every n, level 5).** For every n ≥ 4, F(3, n − 3) ∩ C_5(n) ⊆ F(2, n − 2).

*Proof.*

- Lemma S, Lemma F and the conclusion step do not depend on n_t = n − 3.
- For U ∈ C_5(n), every correction h_v lies in C_4(n). By the paper's proof of Theorem `level-four-gsc`,
  Γ(h_v) is then a finite 2-group, and so is ⟨P̄, h_v⟩ ≤ Γ(h_v)⟨h_v⟩.
- So π_U is of flag type, and the proof of Corollary E1 gives two commuting Pauli pairs. That proof does not
  use n_t. ∎

The argument does not go beyond level 5 for n ≥ 5. Above that, one would need the corrections to be GSC,
and U_E6 shows that this fails in general at n = 5.

## 5. Computation and certificates

All scripts are run from the sprint directory with `uv run python ...`. Pure integer arithmetic throughout.

### 5.1 `f31/perm_classes.py`: affine classes and group orders

Runtime is about 5 s. For each affine class representative, it computes:

- flag type, by matching coset partitions against the 21 complete linear flags;
- the order of ⟨T_3, π T_3 π^{-1}⟩;
- the order of ⟨T_3, τ_a⟩ for each a.

| Class | Size | Representative | Flag type | Degrees | Order of ⟨T, πTπ^{-1}⟩ | Orders of ⟨T, τ_a⟩, a = 0..7 |
|---|---|---|---|---|---|---|
| 0 (rank 0, affine) | 1344 | identity | yes | (1,1,1) | 8 | 8 for all a |
| 1 (rank 1, Toffoli) | 9408 | (0,1,2,3,4,5,7,6) | yes | (2,1,1) | 32 | 8, 8, 16, 16, 16, 16, 16, 16 |
| 2 (rank 2) | 18816 | (0,1,2,3,4,6,7,5) | **no** | (2,2,1) | 96 | 8, 16, 16, 16, **96, 96, 96, 96** |
| 3 (rank 3) | 10752 | (0,1,2,4,3,6,7,5) | **no** | (2,2,2) | 20160 | 8, **96 for every a ≠ 0** |

The 4 classes match the known classification of 3-bit permutations up to affine equivalence (De Cannière,
2007). Every class here is detected by rank Φ (`f31/rank_check.py`). For the non-flag classes, the local
groups of order 96 = 2^5 · 3 are not 2-groups.

### 5.2 `f31/witness.py` and `f31/rank_check.py`: the independent exhaustive verifiers

These two scripts share no code with `perm_classes.py`, except that `rank_check.py` imports its flag test
only to compare characterizations.

- **`witness.py`** (about 8 s, `results/f31_witness.json`). It computes the flag-type set as the double coset
  AGL · Syl · AGL:
  - Syl is the explicit order-128 stabilizer of the standard flag (asserted);
  - AGL is generated and asserted to have order 1344;
  - the double coset is closed by breadth-first search.
  It then scans all 40,320 permutations for (a, b) with τ_a t_b of order not a power of 2. Result:
  - 10,752 flag-type permutations, none with such a pair;
  - 29,568 non-flag permutations, every one with such a pair, and every witness found has order 3.
- **`rank_check.py`** (about 10 s, `results/f31_rank_check.json`) checks Steps Q to W of the hand proof over
  all 40,320 permutations:
  - B is bilinear;
  - flag type ⇔ some B(a, ·) = 0 ⇔ rank Φ ≤ 1;
  - every non-flag π has a rank-2 direction;
  - for every such a and every b in Im D_a π (602,112 cases), τ_a t_b has exactly 2 fixed points and order 3.

### 5.3 `f31/lean/LemmaFKernel.lean`: the finite core in the Lean 4 kernel

- Core Lean 4 (v4.36.0), no Mathlib, `decide +kernel`, no `native_decide`, no axioms beyond the kernel's.
- A permutation is encoded as a 24-bit natural number.
- Statement checked: for every one of the 8! permutations p of {0, ..., 7}, at least one of the following
  holds:
  - (flag witness) some a ≠ 0 has p(x xor a) xor p(x) constant;
  - (shadow witness) for some a ≠ 0 and b = p(a) xor p(0), g = τ_a t_b is not the identity and g³ = id.
- The search is split into 336 kernel-checked chunks `c_i_j_l : chunk lemmaFTest i j l = (120, 120)`, by the
  first three values p(0), p(1), p(2). Each chunk is a separate declaration, so kernel memory stays bounded.
- `chunk_count` checks that the 336 prefixes are exactly the injective triples.
- Negative controls (scratch file, not part of the deliverable) fail as expected:
  - `chunk isFlag 0 1 2 = (120, 120)` and `chunk hasOrder3Witness 0 1 2 = (120, 120)` are both rejected;
  - `chunk isFlag 0 1 2 = (120, 32)` is accepted, matching Python (32 flag-type permutations with prefix
    0, 1, 2).
- Status of the full run: **all 336 chunk theorems and `chunk_count` are accepted by the kernel**, with no errors and exit 0. Wall time 350 s, peak RSS 0.85 GB (`f31/lean/lean_run.log`).
- Glue that is still informal: the chunks cover all permutations exactly once. `dfs` enumerates injective
  completions of the prefix, so this is immediate, but it is not stated as a Lean theorem. The Mathlib-level
  statement over `Equiv.Perm (Fin 3 → ZMod 2)` is now proved independently of this enumeration by the conceptual argument in Section 7.

### 5.4 `f31/monomial_check.py`: exact levels of actual F(3,1) gates

- Gates: U |x, t⟩ = ζ_16^{j_x t} |π(x), t xor s_x⟩, that is, U = (Π_π ⊗ I) ⊕_x X^{s_x} diag(1, ζ_16^{j_x}).
- Sample: for each of the four class representatives, 60 gates. Fifteen use the representative itself and 45
  use random affine conjugates. Sample 0 is the bare permutation gate Π_π ⊗ I; the others have random blocks.
- Two exact level oracles are used: the C kernel (`monolevel.c`) with cap 7, and the pure-Python
  `LevelOracle` with cap 5.
- Results (`results/f31_monomial_check.json`):

| Control permutation | Levels found by the C kernel (cap 7) | Python (cap 5) | Disagreements |
|---|---|---|---|
| affine | 1: 1, 5: 4, 6: 13, 7: 42 | 1: 1, 5: 4, > 5: 55 | 0 |
| Toffoli (flag) | 3: 1, 5: 3, 6: 6, 7: 18, > 7: 32 | 3: 1, 5: 3, > 5: 56 | 0 |
| non-flag, rank 2 | **> 7: 60** | > 5: 60 | 0 |
| non-flag, rank 3 | **> 7: 60** | > 5: 60 | 0 |

- This matches Theorem F. Even the bare permutation gate Π_π ⊗ I, which is trivially GSC because it is a
  permutation matrix, is not in C(4) when π is non-flag. So a non-flag F(3,1) structure is incompatible with
  the hierarchy, not with GSC.
- The flag-type and affine controls show that the oracles do find hierarchy members in this family.

### 5.5 On the requested counterexample hunt

Theorem F proves that C_k(4) contains no gate with a non-flag F(3,1) structure, for any k, any blocks and
any conductor. A search over k = 5, 6, 7 in this class therefore cannot produce a counterexample.
Section 5.4 is the exact sanity check of that prediction. A genuine counterexample to Conjecture 2 at n = 4,
if one exists, must have level at least six and lie in class (i) or (ii).

## 6. Updated coverage and what remains for n = 4

For n_c ≥ 1, each row concerns gates admitting a pair of isotropic label spaces of dimension n_c whose Pauli algebras map to one another. These rows can overlap. The last row concerns gates with no Pauli pair.

| n_c | Status at level 5 | Status at levels k ≥ 6 |
|---|---|---|
| 4 | GSC by definition | GSC by definition |
| 3 | **GSC (Theorem F)** | **GSC (Theorem F)** |
| 2 | GSC (Theorem E) | GSC (Theorem E) |
| 1 | GSC by [Case (ii)](CASE2_REPORT.md) | Theorem C covers a Clifford block given C_{k−1}(4) ⊆ GSC(4). The general case is open. |
| 0 (no Pauli pair) | impossible by [Case (i)](CASE1_REPORT.md) | partial conductor bounds in Case (i) |

For the induction at k ≥ 6, assume C_{k−1}(4) ⊆ GSC(4). The two remaining statements are

- **(R1) Endpoint.** If U is not GSC, then U has a Pauli pair (U ∈ F(1,3)). The paper proves this only over
  Q(i), using the R_4 certificate (Lemma `finite-endpoint`).
- **(R2) F(1,3) with two non-Clifford blocks.** U = diag(A, B), with A and B non-Clifford three-qubit hierarchy
  gates, is GSC or has a second commuting Pauli pair.

Why the shadow method does not reach (R1) and (R2):

- For n_c ≤ 2 every permutation of F_2^{n_c} is affine, so the shadow group is always a 2-group and gives no
  information.
- Without any Pauli pair there is no normalized Pauli subalgebra, so there is no shadow at all.
- Both residual cases are instances of the local-to-global problem LG4 of `REPORT.md` Section 3.1, which is
  false at n = 5.

For (R1), the higher-level result of Case (i) leaves only 3 ≤ m ≤ k−3 for the maximum correction
conductor of a least-level counterexample without a pair. For (R2), Case (ii) relies on fourth-level
corrections, so a higher-level argument would have to replace that input.

## 7. Lean 4 status of Theorem F

The [Palomar v2 proof library](../../lean/SemiClifford4Q/) proves Lemma F by the hand argument in
Section 3. The quadratic structure, derivative rank and dihedral count give `lemmaF_order_three`.
The two group formulations are `shadow_two_group_obstruction` and `isFlagType_iff_isPGroup`.
This proof works directly on permutations of `Fin 3 → ZMod 2` and does not use Section 5.3's
enumeration. See the [formalization audit](FORMALIZATION_AUDIT.md).

A Lean proof of Theorem F would still need the action on the minimal projections of A_T,
the shadow homomorphism of Section 2 and the induction of Section 4 with Theorem A,
Corollary E1 and Theorem E. Theorem B is already available as a supporting result.

## 8. Reproduction

For the repository replay see [audit_lemmaF.py](verification/audit_lemmaF.py) and the [instructions](README.md#reproduction). The following commands refer to the original sprint workspace.

```
cd /root/.local/share/vps-scratch/maths-sprints/quantum-semiclifford-4q
uv run python f31/perm_classes.py                                    # classes, orders (5 s)
uv run python f31/witness.py > results/f31_witness.json              # independent exhaustive witness check (8 s)
uv run python f31/rank_check.py > results/f31_rank_check.json        # hand-proof steps, exhaustive (10 s)
uv run python f31/monomial_check.py results/f31_monomial_check.json  # exact levels, two oracles (about 4 min)
cd f31/lean && lean -j 1 LemmaFKernel.lean                           # Lean kernel check of the finite core
```

Memory: every Python check stays under 250 MB. The Lean file peaks at 0.85 GB and takes about 6 minutes.
