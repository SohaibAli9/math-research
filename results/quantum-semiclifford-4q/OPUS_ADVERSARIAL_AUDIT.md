# Adversarial audit: Wang and Zhang Conjecture 2 at n = 4, k = 5, that is C_5(4) ⊆ GSC(4)

Auditor: Claude Opus 5.5. I started from a fresh context, trusted nothing in the package, and wrote my own code.
Date: 2026-12-16.
Scope: `REPORT.md` (Theorem E and the overall architecture), `F31_REPORT.md` (Theorem F),
`case1/CASE1_REPORT.md` (the Pauli pair endpoint) and `case2_astra/CASE2_REPORT.md` (the one-control case).
Paper: `paper_src/x/WZ.tex`. I checked every cited key against the paper's actual statement.

## Verdict: PASS WITH MINOR NOTES

I found no mathematical gap. Every deduction in CASE1 and CASE2 was checked line by line. Every finite
claim was recomputed by code written from scratch (`audit_case1.py`, `audit_case2.py`,
`audit_lemmaF.py`). Where it was cheap, the brute force searched a strictly larger space than the
reports did, and it found nothing new.

The notes below are presentation gaps, a citation that needs more precision, stale documents, and an
explicit trust base. None of them changes the conclusion. The trust base consists of external
inputs that this audit did not re-certify:

1. the paper's finite certificates behind `thm:n4-gaussian`, which include `app:finite-endpoint`
   and the F(1,3) return lemmas over the 1,020 Gaussian classes;
2. the level-5 mixed-case enumeration of Theorem E (29,445,792 configurations, run by two
   implementations in the sprint and not rerun here);
3. the paper's hand theorems (`level-four-gsc`, `two-group-chamber`, `tool-flags`,
   `tool-monomial`, `tool-blocks`, `fib-phase`, `conductor-plane`) and the CGK diagonal criterion.

The claim holds at level 5 only. Levels k ≥ 6 at n = 4 remain open. CASE1 Section 1 extends only to
m ∈ {2, k−2, k−1}, and CASE2 uses h_v ∈ C_4 throughout.

## 1. Is the case split complete?

**Architecture as it actually stands.** The old three-class partition (i), (ii), (iii) of REPORT.md is
superseded, and the new split is trivially exhaustive.

- **CASE1 theorem.** Every U ∈ C_5(4) has a Pauli pair: some v ≠ 0 with U P_v U† ∝ P_w.
- **Normalization.** A pair lets input and output Cliffords make U Z_1 U† = Z_1, with an X on the
  control fixing the sign. So U ≐ C_1 diag(A, B) C_2.
- **CASE2 theorem.** Every diag(A, B) ∈ C_5(4) is GSC. Its proof calls Theorem E and Theorem F as
  lemmas whenever a second pair, or a 2- or 3-dimensional pair, appears.

"Pair" versus "no pair" is a true dichotomy. Clifford multiplication preserves both C_5(4) and GSC
(`lem:basic-operations`(1)). So the conclusion C_5(4) ⊆ GSC(4) follows with no missing class.

**The adversarial edge cases asked about.**

- **A Pauli mapped to a Pauli with phase ±i.** This is impossible and also irrelevant. With
  Hermitian P_v, the correction h_v is a Hermitian involution, so h_v = c P_w forces c = ±1. Every
  pair notion in both reports is projective anyway.
- **Conductors.** The paper's `conductor-plane` (WZ.tex line 966) states three things. Every
  U ∈ C_k(n) is a scalar times a matrix over K_k = Q(ζ_{2^k}), so cond(U) ≤ k. It states
  max{2, r−1} ≤ m ≤ r. And Hermitian involutions in C_ℓ have entries in K_{ℓ+1}.
  - So odd roots of unity, non-cyclotomic global phases and any other scalar are quotiented out by
    the projective conductor.
  - At k = 5 we get m = max cond(h_v) ∈ {2, 3, 4} and M = cond(U) ∈ {m, m+1}.
  - CASE1 covers m = 2 (Gaussian theorem), m = 3 (Sections 4 to 7) and m = 4 (Section 3).
  - CASE2 covers m = 4, reduced to m ≤ 3 by phase removal; m = 3 (Sections 3 to 5); and m = 2.
  - Both lists are complete.
- **Non-diagonal Clifford conjugation.** Every reduction uses Cliffords on both sides. Cliffords are
  projectively over Q(i), which I checked on generators, so they commute projectively with every
  Galois automorphism used. That is all the proofs need.
- **Hypothesis matches against the paper.**
  - `thm:n4-gaussian` (line 503): the hypothesis is "every correction is Gaussian", which is
    exactly m = 2. ✓
  - `tool-monomial` (line 1567): n ≤ 4, flag-preserving π, dyadic ratios. ✓
  - `tool-flags`(2): a 2-group containing the translations preserves a complete affine flag.
    This justifies CASE1 line 28's "single Clifford conjugation". ✓
  - `fib-phase` (line 2904): f Δ_λ ∈ C_{max(a,ℓ)}. With a = 5 and ℓ ≤ 5 this gives CASE2's
    phase freedom in both directions (use λ^{-1}). ✓
  - `tool-blocks`(1), (3): the common pair criterion and the block restriction of 2-groups. ✓
  - `galois-normal-form` (line 2027) is stated for n = 3. Its Steps 1 to 3, which CASE1 Section 5
    re-derives for n = 4, are dimension-free, and I re-derived them below. The paper itself says
    (line ~520) that these steps hold for n ≤ 4.
  - CGK (paper remark at line 492): diag e^{2πi Σ θ_A x^A} ∈ C_k iff 2^{k+1−|A|} θ_A ∈ Z. At
    level 3 with ζ_8^G this means: degree-2 coefficients even, degree-3 coefficients ≡ 0 mod 4. ✓

## 2. Case (i): `case1/CASE1_REPORT.md`, line by line

| Lines | Claim | Audit |
|---|---|---|
| 24 | `conductor-plane` gives m ≤ k−1 and m ≤ M ≤ m+1 | Correct, but the paper states cond(U) ≤ k and max{2, r−1} ≤ m ≤ r. Here m ≤ k−1 is a one-line consequence (h_v ∈ C_{k−1} has cond ≤ k−1). **Note N2.** |
| 28 | One Clifford conjugation makes h monomial with a triangular π | Correct. ⟨P̄, h⟩ is a finite 2-group (level-four theorem), so it fixes a MASA (`two-group-chamber`). Its permutation image contains all translations, so it preserves a flag (`tool-flags`(2)). In a regular abelian action, blocks are cosets of subgroups. |
| 41 to 45 | B ∈ C_j, j ≥ 3 ⇒ B^{-1}σ(B) is projectively Pauli | Correct. B P B^{-1} ∈ C_{j−1} has cond ≤ j−1, so σ fixes it projectively, so B^{-1}σ(B) is projectively central modulo Paulis. |
| 47 to 53 | σ, d_v and the cocycle (1) | Correct, and exact (the Pauli phases lie in μ_4 and are σ-fixed). For m = 4: σ generates Gal(K_5/K_3) via 9 ∈ (Z/32)^*, which restricts to ζ_16 ↦ −ζ_16 on K_4. ✓ |
| 49, 55 | Some d_v is nonscalar; m = k−1 is closed by the orbit observation | Correct. If every d_v were projectively σ-fixed, the entry ratios would lie in K_{m−1}. H ≅ F_2^8 projectively fixes a nonzero vector in any invariant subspace. Its projective centralizer is H. |
| 69 to 75 | Monomial form; G_a mod 2 is affine | Correct. B = h X^a h^{-1} = Π_{τ_a} diag(ζ^{G_a}) with G_a(y) = F(π^{-1}y + a) − F(π^{-1}y). I re-derived this. |
| 75 to 77 | Derivatives lie in span(1, π coordinates), which has dim ≤ 2 mod affine, so deg f ≤ 2 | **Verified exhaustively**: degree 3 ⇒ derivative rank mod affine = 3 (all 30,720 functions); degree 4 ⇒ 10 (all 32,768); all 32,768 triangular permutations have coordinate span ≤ 2 mod affine. |
| 79 to 83 | Walsh support of quadratic signs; traceless non-Pauli ⇒ rank 2, support z + S | Standard. Also exercised in the brute force below. |
| 85 to 111 | h preserves the plane S (polar-form cases, normal form (2), coefficient 2 mod 4) | Hand derivation of (2) re-done; it matches. **Verified exhaustively, and more broadly than the report.** See Section 2.1. |
| 115 | β_v^4 = 1, σ(d_v) = d_v, d_v² is a character, the d's commute | Correct (h d h = d^{-1} exactly; abab = a²b² with scalar squares ⇒ ab = ba). Identical to the paper's Step 1 and Step 2. |
| 117 to 127 | A = W^{-1}σ(W) is diagonalized by a right Clifford; A(x) = i^{p·x}(−1)^{q(x)}; e_a | Correct. I re-derived i^{p·(x+a) − p·x} = i^{p·a}(−1)^{(p·a)(p·x)}. Translation invariance of E: e_a(x+b) = e_{a+b} + e_b + const (verified, 0 failures). |
| 133 | Clifford trace and support rule | Correct (comparing C P_w = ± P_{γw} C coefficientwise). |
| 135 | Quartic q ⇒ E = all functions of degree ≤ 3 ⇒ a two-point indicator, trace 12 | **Verified**: all 16,384 (quartic q mod affine, p) give E = deg ≤ 3. And 12/16 is not 2^{-r/2}. |
| 137 to 147 | Cubic q: good directions; coset indicators; stabilizer projectors; W_u; a 3-dim pair | **Verified**: for all 15,360 (cubic q, p), the good set is a subspace of dim 2 (6,720 cases) or 3 (8,640 cases), every X character is in E, and all four coset indicators of every good line are in E. The projective-geometry steps (pairwise meeting planes, no common line, an isotropic 3-space) were checked by hand. |
| 151 to 175 | Plane family: N_c of form (4); pairwise meeting and orthogonal; dim C = 3 or a common line | Hand-checked (NJ(w) = ω(s,t) ω(w,r) r, and ω(w, NJw) forces ω(s,t) = 0). **Verified**: against a fixed isotropic plane, all 5,355 isotropic planes of F_2^8 give 90 compatible ones, all meeting it in a line and orthogonal to it (4,928 noncommuting, 336 commuting but with a bad product). |
| 179 to 191 | Two pairings; "all zero" ⇒ W preserved ⇒ orbit; "nondegenerate" ⇒ two-term expansions ⇒ 4 ≠ 2 | Correct. In the "all zero" case the image of the W Pauli group under h_v contains the Paulis of S_c and of S_{c+t}, hence all 8, as a group. The stabilizer of P_w is the ω-complement of the span of the support differences. |
| 220 | Coverage m ∈ {2, 3, 4} at k = 5 | Complete. |

### 2.1 Section 4.2, the step the report itself calls essential

The report checks only the normalized form (2). My brute force (`audit_case1.py`,
`moving_plane_search`) drops the hand reduction and enumerates directly. It ranges over every
triangular involution π (2,064) and every traceless rank-2 quadratic sign f, keeping the pairs with:

- the Galois derivative condition D_a f ∈ span(1, π coordinates);
- the parity condition f + f∘π constant;
- a moved plane (S' ≠ S).

That leaves 4,096 (π, f) pairs, in every relative position of S and S', not only the "line, L outside
S + S'" case. For each pair I enumerated all 2^16 lifts F mod 4 with F + F∘π constant mod 4: 1,376,256
lifts in total. For every direction a whose shadow τ_a is affine, I imposed the necessary mod-4 CGK
condition for level 3 on G_a.

**Survivors: 0.** Separately, the normal form (2) gives 0, 512, 512 and 512 involutive lifts for
(a, c) = (0,0), (0,1), (1,0), (1,1). Each of these lifts has xyz coefficient exactly 2 mod 4, which
matches the report.

## 3. Case (ii): `case2_astra/CASE2_REPORT.md`, line by line

| Lines | Claim | Audit |
|---|---|---|
| 11 | A pair gives the block form | Correct. |
| 31 | Orbit test ⇒ a 2-dim pair containing z ⇒ Theorem E | Correct. The orbit lies in z^⊥ because h_v Z h_v† = ±Z. The fixed vector in the quotient makes H normalize A_{⟨z, w_0⟩}, and its pullback is Pauli-normalized and commutative. |
| 33 | Block test | Correct: K_I† K_P = A P A†, and P = I gives A† D A = B† D B. Adjoining z gives parameter 2, 3 or 4 (Theorem E, Theorem F, GSC). |
| 35 | Phase freedom with order dividing 32 | Correct by `fib-phase` (a = 5, ℓ ≤ 5) and its inverse, with GSC preserved by `tool-blocks`(1). |
| 39 to 47 | σ: ζ_{2^{m+1}} ↦ ζ^{1+2^{m−1}} has order 4 with fixed field K_{m−1}; D Clifford with action v ↦ v + l(v)z forces l ∈ {0, ω(·, z)}; phase removal | Correct, including the computation R^{-1}σ(R) = S^{-1}. **Note N1**: line 47 uses "D commutes with Z" without proof. It is true, because h_z = Z is σ-fixed, so d_z = I, and P_z D P_z D^{-1} = U† d_z U = I. Without commutation, R^{-1} D R ≠ D, so the sentence matters and should carry this one-line proof. |
| 49 | m = 4 ⇒ every d_v is a projective Pauli on the control line ⇒ m ≤ 3 | Correct (σ restricted to K_4 is ζ_16 ↦ −ζ_16; d_v commutes with Z; orbit test). |
| 53 | The diagonalization keeps Z as a coordinate | Correct. The Pauli conjugates of D all commute with Z, so z can be adjoined to the isotropic support and sent to z_1 by a Z-preserving Clifford. |
| 62 | Block structure of transported signs (z ∈ S: single Paulis with distinct commuting labels; z ∉ S: four terms per block) | Correct. (aP + bQ)² is nonscalar for commuting P ≠ Q, and equal labels would kill two of the four support terms. |
| 64 | Quartic q is excluded | Verified (same as CASE1 line 135). |
| 68 to 76 | Quadratic: fibers, d_v ∝ g_c or Z g_c with the same S_c, distinct planes, mutual orthogonality | Correct. The linear lift makes g_c g_d = g_{c+d} exactly. |
| 80 to 84 | 4.1, no common line | Correct. The first branch needs a correction realizing the lift itself, not Z times it, which the report states. In the second branch, z ∉ W, and h_v commutes with g_d up to a factor Z that does not change signs on W ⊆ z^⊥. |
| 88 to 94 | 4.2, r = 1 and r = 3 | Correct: ω(p_c, q_d) is alternating (from ω(p_{c+d}, q_{c+d}) = 0), and the radical forces p_d = q_d. |
| 96 to 108 | 4.2, r = 2: hyperplanes H_c, two-term blocks, a collision, k = d, a three-cycle under K_I | Hand-checked at every step: the three functionals sum to zero; T is symmetric, so k ∈ C; D_0(a) commutes with Z^a because ω(r_a, p_a) = 0; Z^d D_0(d) ∝ D_1(d). A three-cycle on three projective Paulis is impossible inside a finite 2-group. |
| 112 | Coordinates for the cubic case | Correct. "Intrinsic" holds: for each of the 15,360 cubic q there is exactly one direction u_0 with deg D_{u_0} q ≤ 1 (assertion in my code, 0 failures). |
| 116 to 124 | Good directions; Theorem F when two good directions miss the control; the exceptional configuration | **Verified**: among 1,024 (Q_2, p) with cubic part xyz and z the control, 960 have ≥ 2 good directions with control bit 1, and exactly **64** are exceptional, all with good set {e_x, e_y, e_x + e_y}. |
| 130 to 134 | Flip-sign law (2): a = Lw, b = (L+I)w, independent of s | **Verified** on all 64 exceptional cases and all 8 flips each. 8 distinct L occur, 8 times each. |
| 138 | Four terms per block ⇒ every K_P preserves R ⇒ block test | Correct (lower-left block of the intertwining identity). |
| 140 to 144 | One term per block: Lagrangian frames; K_P swaps p(A_w) and q(B_w); K_P maps p(c) to q(c) | Correct. The swap comes from h_v d_v h_v = d_v^{-1}, and the reverse direction from preservation of ⟨z, α+β⟩. |
| 148 to 161 | Cross-pairing algebra: T = (T+T')L; T symmetric ⇒ D = 0 ⇒ GSC; otherwise L is a rank-1 projection, D has rank 1, and the intersection argument | Hand-checked. **Verified twice.** (a) The report's own equation set over all 8,192 (L, D) gives exactly 16 solutions with D = 0 and 6 with rank 1, as claimed. (b) A stronger, representation-free brute force: fix the p-frame, run over **all 22,680 ordered Lagrangian q-frames × all 16 L**, and require commutation of each swapped pair plus a well-defined ω-preserving partial label map K_w for every w. Of 362,880 configurations, 362,814 are refuted and the **66 survivors all have q-Lagrangian = p-Lagrangian**, which is the GSC branch. This subsumes the "36 kernel identifications". |
| 183 | Four-correction witness (labels 8, 152, 79, 109) | **Reproduced exactly** with my own exact Z[ζ_32] matrix arithmetic. For all 12 survivor representatives, G_4 has Pauli support of size 32, and the support sets equal the sprint log's label for label. The symplectic columns match `beta` (CX as control,target). This is not part of the proof (the report says so), so it is a sanity check only. |

**F(1,3) sub-cases asked about.**

- **Non-diagonal blocks.** After the pair normalization U commutes with Z, so it is block-diagonal
  by definition, and a block swap is absorbed by X_control.
- **Different block conductors.** Only the maximum m over all corrections enters, and flip
  corrections mix both blocks.
- **Clifford entanglement between the blocks.** Only Z-preserving Cliffords are used, and they
  remain block-diagonal.
- **Relative global phase between A and B.** This is exactly the phase-freedom lemma (order
  dividing 32) together with the phase removal of Section 2. A phase outside μ_32 cannot occur,
  because U is a scalar times a matrix over K_5.
- **A second pair, a Clifford block, or a 2- or 3-dimensional pair.** These route to Theorem E or
  Theorem F through the orbit test and the block test.

No sub-case slips through.

**Theorem F's finite core**, which both reports use: `audit_lemmaF.py` checks all 40,320 permutations
of F_2^3. The 10,752 with a constant nonzero derivative have all τ_a t_b of 2-power order. The 29,568
without one each have an order-3 witness. This matches F31_REPORT.

## 4. Notes (none blocks the verdict)

- **N1 (CASE2, line 47).** Insert the proof that D commutes with Z: d_z = I because h_z = Z.
- **N2 (CASE1, line 24).** Quote `conductor-plane` as the paper states it (max{2, r−1} ≤ m ≤ r and
  cond ≤ k), then derive m ≤ k−1.
- **N3 (CASE1, lines 69 and 115).** Name `tool-monomial`(2) explicitly as the source of the
  root-of-unity ratios. The phrase "monomial facts of Section 1" is correct but vague. The paper's
  `galois-normal-form` Step 1 uses the same route.
- **N4 (stale documents).** These still list classes (i) and (ii) as open, or call Conjecture 2 at
  n = 4 unsettled, contradicting CASE1 and CASE2:
  - REPORT.md lines 52 to 54, 441 to 450, 497 to 498 and 637;
  - F31_REPORT.md lines 37 to 46, 361 to 371 and 422.

  Add a single top-level theorem statement:
  "C_5(4) ⊆ GSC(4). Proof: CASE1 then CASE2, with Theorem E (level 5) and Theorem F as lemmas."
- **N5 (trust base, make it explicit in the integrating statement).** Theorem F at level 5 routes
  through Corollary E1 and Theorem E. So the whole result depends on the level-5 Theorem E
  enumeration as well as on the paper's Gaussian certificates. Both are external to CASE1 and CASE2.
- **N6 (scope wording).** CASE1 Section 1's general-k statement is correct but partial. Nothing
  about k ≥ 6 should be read as settled.

## 5. Lean 4 formalization on top of `lean-palomar-v2`

**What exists today.** The package uses Lean v4.36.0 with Mathlib and contains no `sorry`. It
already provides:

- Pauli labels, the symplectic form, the hierarchy and GSC definitions;
- Theorem B;
- the one-qubit CGK phase criterion (`diagPhase_mem_hierarchy_iff'`);
- Lemma P and pattern realizability;
- Lemma F by the conceptual proof (`LemmaF.lean`, `F31Core.lean`), which covers CASE1 Section 2's
  three-dimensional observation at the permutation level.

**Finite cores of CASE1 and CASE2: easy, about 1 to 2 weeks.** All are statements about F_2^4,
F_2^6 or F_2^8, or Z/4, with small domains.

| Core | Size | Route |
|---|---|---|
| Derivative ranks, triangular coordinates | 2^16 and 2^15 | Short hand proofs (leading-term derivatives; flag coordinates) beat `decide` |
| Moving-plane obstruction, normal form (2) | 3 × 2^16 mod-4 lifts | A hand proof is about a page (the alternating sum); or chunked `decide +kernel` as for Lemma F |
| E-span facts (quartic, cubic) | about 3 × 10^4 cases | By hand from iterated derivatives; `decide` is feasible but slow |
| Plane geometry in F_2^8 | 5,355 planes | The bivector argument by hand is cleaner |
| Cubic flip law | 1,024 cases | `decide` |
| Cross-pairing | 8,192 (L, D), or 362,880 frame configurations | `decide` on the (L, D) form plus the hand intersection lemma |
| r = 2 and r = 3 label algebra | tiny | by hand |

**Operator layers: hard, several person-months.** These are the real cost, roughly in order:

1. Galois action on matrices over Q(ζ_{2^M}), projective conductor, and `conductor-plane`. There is
   Mathlib cyclotomic infrastructure, but no matrix Galois layer.
2. `two-group-chamber`, `tool-flags`, `level-four-gsc`. These are Sylow and parity arguments and
   are feasible.
3. **`tool-monomial`**, which depends on the classification of hierarchy permutations and
   diagonals by Anderson and by Anderson and Chen. This is the hardest dependency.
4. The multi-qubit CGK criterion, at least the necessary direction for degree-3 coefficients at
   level 3.
5. The Clifford support and trace rule, and Walsh support of quadratic signs.
6. The black boxes: `thm:n4-gaussian` with its R_4 certificate (1,020 classes) and Theorem E's
   level-5 certificate (262,968 skeletons; an orbit-reduced certificate is still to be built).

A realistic first milestone is a Lean theorem "C_5(4) ⊆ GSC(4) assuming named axioms for (3) and
(6)". It needs about 1 to 2 months beyond the existing package. Discharging (3) and (6) without
`native_decide` is a multi-month project in its own right.

## 6. Reproduction

All runs are sequential and single-threaded, under `ulimit -v 512000`, from `audit_full_c5/`. The
largest peak RSS was 50 MB.

```
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
../.venv/bin/python -I -B audit_case1.py  > audit_case1.log        # about 9 min
../.venv/bin/python -I -B audit_case2.py cubic   > audit_case2_cubic.log
../.venv/bin/python -I -B audit_case2.py frames  > audit_case2_frames.log
../.venv/bin/python -I -B audit_case2.py witness ../results/f13_verify_survivor_cs.json > audit_case2_witness.log
../.venv/bin/python -I -B audit_lemmaF.py > audit_lemmaF.log
```

`audit_case1.log` records an initial, buggy good-direction test, in which I accepted a t-coefficient
of 1. The corrected run is in `audit_case1_Efix.log`. That is the result quoted above.
