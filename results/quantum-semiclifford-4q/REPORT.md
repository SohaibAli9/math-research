# Four-qubit generalized semi-Clifford conjecture at levels k ≥ 5: sprint report

Target: Wang and Zhang, "When is the Clifford hierarchy generalized semi-Clifford?", arXiv:2610.06402, Conjecture 2,
in its only open cell: C_k(4) ⊆ GSC(4) for every k ≥ 5.

Sprint directory: `/root/.local/share/vps-scratch/maths-sprints/quantum-semiclifford-4q/`.
All arithmetic is exact: integer coefficient vectors over Z[ζ_N][1/2] (N a power of two) and F_2 linear algebra.
No floating point is used anywhere in a proof step, a filter, or a verdict.

Paper numbering. arXiv labels are cited by their LaTeX keys from the source (`paper_src/x/WZ.tex`), for example
Lemma `tool-blocks`, Theorem `level-four-gsc`, Proposition `fib-sharp-small` (the paper's Proposition 10:
F_2(n_c, n_t) ⊆ GSC iff n_c ≤ 1 or n_t ≤ 2).

---

## 0. Bottom line

**Proved (new):**

1. **Theorem E (the F(2,2) case, every level, every conductor).** Every U ∈ C(4) that is 2-generalized
   semi-Clifford (equivalently, Clifford-equivalent to Σ_{x∈F_2^2} |x⟩⟨x| ⊗ B_x with two-qubit blocks B_x) is
   generalized semi-Clifford. In symbols: F(2,2) ∩ C(4) ⊆ GSC(4).
   - Most of the proof is by hand. The one case that needs a computer is the mixed case, where some blocks are
     Clifford and others are not. The Gaussian proof settles that case with a Galois step that needs conductor 2.
   - **Level 5:** the mixed case is closed by an exact finite computation: 262,968 symplectic skeletons and
     29,445,792 configurations. Two independent implementations (matrix-based and symbolic) both report zero
     configurations consistent with level 5.
   - **All levels k ≥ 6:** induction on k. Theorem B and the induction hypothesis make every correction GSC, so the
     same necessary conditions apply. Lemma P (proved by hand, checked by machine) shows that the conditions see the
     angles only through a coarse pattern, and every pattern at any level already occurs at level 6. The exact level-6
     computation over all 28 non-Gaussian angles in μ_32 checks 232,251,936 configurations and finds **zero**
     consistent with the level.
2. **Theorem A (2-group reformulation at n ≤ 4).** For n ≤ 4 and U of finite level, U ∈ GSC(n) iff
   Γ(U) = ⟨P̄, U P̄ U†⟩ is a finite 2-group. Consequently, Conjecture 2 is equivalent to a local-to-global
   statement: "if ⟨P̄, h⟩ is a finite 2-group for every correction h of U, then ⟨P̄, all h⟩ is a finite 2-group."
   The paper's E6 gate shows that this statement fails at n = 5. So any proof at n = 4 must use something
   specific to four qubits.
3. **Theorem B (closure).** For every n_c, the class F(n_c, n − n_c) ∩ C(n) is closed under taking corrections.
   This allows induction on the level inside one family.
4. **Theorem C (controlled gates).**
   - For every n, a controlled gate |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ V in C_5(n) is GSC: V normalizes a Pauli MASA.
   - Hence every gate in F(1, n − 1) ∩ C_5(n) that has a Clifford block is GSC.
5. **Theorem D.** For every n and every level, F(n − 1, 1) gates with an affine control permutation are GSC.
   This is an immediate generalization of the paper's three-qubit Lemma `tool-two-paulis`.
   - **Corollary E1.** F(3,1) gates with a Toffoli-type control permutation, or more generally any flag-type one,
     lie in F(2,2) and are therefore GSC.
   - **Net effect at level 5.** A counterexample in C_5(4) must be one of the following:
     - (i) a gate with no Pauli pair at all;
     - (ii) a gate in F(1,3) with two non-Clifford blocks and no second commuting Pauli pair;
     - (iii) a gate in F(3,1) whose control permutation is not of flag type.

**Refuted:** nothing. No counterexample was found.

**Isolated (the exact places where the Q(i) argument stops at conductor ≥ 3):**

- The Gaussian proof of the n = 4 case has three steps:
  1. "finite endpoint": U is GSC or has a Pauli pair, so U ∈ F(1,3);
  2. "return": F(1,3) leads to GSC or to F(2,2);
  3. "return-two": F(2,2) leads to GSC.
- Step 3 is now done at every level and every conductor (Theorem E).
- Steps 1 and 2 remain open beyond Q(i). Both rest on finite certificates over the Gaussian set R_4 (1,020 Clifford
  classes). The exact Gaussian-only lines are listed in Section 3.6.
- The level-4 Sylow argument fails at level 5 for two independent reasons (Section 3.1).
- The n = 3 descent uses a Galois normal form whose "deg q ≤ 2" step is three-qubit specific. At n = 4 the sign
  function q may be cubic. The correction ratios are then CZ-type diagonal Cliffords instead of Paulis Z^c, which
  removes the Pauli rotation axis that the descent rotates about (Section 3.6).

**Computation:**

- The exact toolchain was validated on the paper's five-qubit counterexample. It independently confirms
  U_E6 ∈ C_5(5) \ GSC(5): exact level 5, and the depth-first search over isotropic subspaces finds zero GSC pairs.
- Random structured four-qubit families (D·C·D, F(1,3), Toffoli-F(3,1), mixed F(2,2)) were also tested.
  The 9 sampled gates that lie in C_7(4) are all GSC. Every non-GSC sample has level > 7, or (4 gates) was left
  undecided by the exact-arithmetic overflow guard. Random sampling is not a viable search strategy.
  The exhaustive F(2,2) analysis is the substantive Prong B result.

---

## 1. Exact definitions and statement

- **Labels.** v = (x, z) ∈ F_2^{2n}, written as the integer x | z << n with qubit j = bit j.
  P_v = i^{x·z} X^x Z^z, and ω(v, w) = x_v·z_w + x_w·z_v.
- **Hierarchy.** C_1(n) is the set of Paulis up to phase. C_{k+1}(n) = {U : U P U† ∈ C_k(n) for every Pauli P}.
  C_2 is the Clifford group. C(n) = ∪_k C_k(n).
- **Lagrangians.** These are the n-dimensional isotropic subspaces L ≤ F_2^{2n}. There are N_n = Π_{j=1}^n (2^j + 1)
  of them, an odd number: 3, 15, 135 and 2295 for n = 1, 2, 3, 4. A_L = span{P_v : v ∈ L} is a Pauli MASA.
- **GSC.** U is GSC iff U A_L U† = A_M for some Lagrangians L, M (paper Lemma `lagrangian`). Equivalently,
  U = C_1 Π_π D C_2 with Cliffords C_i, a permutation matrix Π_π and a diagonal D.
  - 𝓛(U) is the set of such pairs (L, M).
  - P(U) = {v : U P_v U† is a Pauli up to scalar}.
  - Fix(U) = {L : (L, L) ∈ 𝓛(U)}.
- **F(n_c, n_t).** The gates C_1 (Σ_x |π(x)⟩⟨x| ⊗ V_x) C_2, with a permutation π of F_2^{n_c} and n_t-qubit blocks
  V_x. These are exactly the n_c-GSC gates: U A_S U† = A_T for some isotropic S, T of dimension n_c (paper Lemma
  `control-form`).
- **Corrections.** h_v = U P_v U†. **Conductor.** cond(U) is the least r ≥ 2 such that a scalar multiple of U is
  defined over K_r = Q(ζ_{2^r}).
- **Conjecture 2 (open cell).** For every k ≥ 5, C_k(4) ⊆ GSC(4).
  Known: k ≤ 4 holds for all n (Theorem `level-four-gsc`); n ≤ 3 holds for all k; n = 4 holds when U is Gaussian
  (Theorem `n4-gaussian`); k, n ≥ 5 fails (U_E6 and its extensions); and Proposition `n4-finite-cutoffs`
  reduces the problem to C_4290(4) with conductor ≤ 285.

## 2. How the paper's proofs work, and why k ≥ 5 at n = 4 was left open

- **Level 4 (all n).** H = U P̄ U† ⊆ C_3. Then G = ⟨h P̄ h† : h ∈ H⟩ consists of Cliffords, so P̄ ⊴ G.
  H normalizes G and, being a 2-group, fixes a Sylow 2-subgroup R of G. Since P̄ ⊴ G, P̄ ≤ R, hence
  h P̄ h† ≤ R for every h ∈ H, so G = R. Then Γ(U) = GH is a finite 2-group. A finite 2-group containing P̄
  fixes a Pauli MASA, by the parity count N_n ≡ 1 mod 2 (Theorem `two-group-chamber`). So U is GSC.
- **Gaussian n = 4 (any level).** By descent (Lemma `lem-ge-equiv`), the corrections may be assumed GSC and
  Gaussian, so they lie in the finite set R_4 (1,020 Clifford classes). Three steps follow:
  - finite endpoint: U is GSC or has a Pauli pair (Lemma `finite-endpoint`, certificate over R_4);
  - Pauli pair ⇒ U = diag(A, B) ∈ F(1,3), and then GSC or a second Pauli pair (Lemmas `return-block`,
    `return-single`, `return-balanced`, `return-multiple`; finite certificates and the Galois automorphism
    σ: ζ8 → −ζ8);
  - two Pauli pairs ⇒ U ∈ F(2,2) ⇒ GSC (Lemma `return-two`).
- **n = 3 descent (any conductor).** There is a Galois cocycle W^{-1}σ(W) ≐ diag i^{p·x}(−1)^{q(x)} with
  deg q ≤ 2. Lemma `m-M-1` then gives U Z^p U† ∈ P(3) and a descent U' = U·rot(Q, ζ_{2^M}^{-1}) of lower
  conductor. Conjecture 1 asks for the same descent at n = 4.
- **Why k ≥ 5, n = 4 is open.** Already at k = 5 the corrections lie in C_4(4). They are GSC, but their
  conductor can be up to 4: diag(1, ζ16) on one qubit is in C_4. So the Gaussian machinery (R_4 and the
  σ: ζ8 → −ζ8 step) does not apply, and the level-4 Sylow argument does not extend (Section 3.1).

## 3. Prong A: structural results

### 3.1 Theorem A (2-group reformulation) and where the Sylow argument breaks

**Theorem A.** Let n ≤ 4 and U ∈ C(n). Then U ∈ GSC(n) iff Γ(U) = ⟨P̄, U P̄ U†⟩ ⊆ PU(2^n) is a finite 2-group.

*Proof.*

- (⇐) This is Theorem `two-group-chamber`.
- (⇒) Let (L, M) ∈ 𝓛(U). By Proposition `tool-monomial` (n ≤ 4), U ≐ C_1 Π_π D C_2, where:
  - C_1, C_2 are Cliffords;
  - π preserves a complete affine flag F;
  - the entry ratios of D lie in μ_{2^s}.
- Since C_2 P̄ C_2† = P̄ and conjugation by C_1 preserves P̄, we get C_1† Γ(U) C_1 = ⟨P̄, M P̄ M†⟩ with M = Π_π D.
- Let 𝔐 = {Π_σ E : σ ∈ Stab(F), E diagonal with entries in μ_{2^t}}/scalars, where t = max(s, 2).
  - 𝔐 is a group, because Π_σ E Π_σ^{-1} is again diagonal.
  - Its order divides 2^{2^n − 1}·2^{t 2^n}, by Lemma `tool-flags`(1).
  - Every Pauli lies in 𝔐: translations preserve every flag, and the entries of P_v lie in μ_4. Also M ∈ 𝔐.
- Hence C_1† Γ(U) C_1 ≤ 𝔐 is a finite 2-group. ∎

**Corollary A1 (local form).** Let n ≤ 4 and U ∈ C(n), with every correction h_v GSC. Then:

- ⟨P̄, h_v⟩ is a finite 2-group for each v;
- U ∈ GSC(n) iff ⟨P̄, h_v : v ∈ F_2^{2n}⟩ is a finite 2-group.

*Proof.*

- By Theorem A, Γ(h_v) is a finite 2-group.
- h_v² is scalar, and h_v normalizes Γ(h_v), since h_v (h_v P̄ h_v†) h_v† = P̄.
- So ⟨P̄, h_v⟩ ≤ Γ(h_v)⟨h_v⟩.
- Finally, Γ(U) = ⟨P̄, h_v : v⟩. ∎

By induction on k (base k = 4), Conjecture 2 is therefore equivalent to:

> **(LG4)** For every U ∈ C(4): if every ⟨P̄, h_v⟩ is a finite 2-group, then so is ⟨P̄, h_v : v⟩.

**(LG) fails at n = 5.**

- For U_E6 ∈ C_5(5), every h_v ∈ C_4(5). So every ⟨P̄, h_v⟩ is a finite 2-group (Theorem `level-four-gsc`).
- But U_E6 ∉ GSC(5), so Γ(U_E6) is not a finite 2-group (Theorem `two-group-chamber`).
- We verified U_E6 ∈ C_5(5) \ GSC(5) independently (Section 5.2).
- Hence no argument that works uniformly in n can prove LG4. It must use four-qubit structure.

**The exact break points of the level-4 proof at level 5.**

- H = U P̄ U† now lies in C_4, so its elements h P̄ h† lie in C_3. They need not normalize P̄.
- (i) G = ⟨h P̄ h†⟩ need not be finite: products of third-level gates generate infinite groups.
- (ii) Even if G is finite, P̄ need not be normal in G, so P̄ need not lie in every Sylow 2-subgroup. The step
  "H fixes a Sylow subgroup R of G, hence h P̄ h† ≤ R" fails.
- The E6 example shows that the conclusion itself, not just this proof, fails at n = 5.

### 3.2 Theorem B (closure under corrections)

**Theorem B.** Suppose U A_S U† = A_T with S, T isotropic. Then every correction satisfies
h_v A_T h_v† = U P_v A_S P_v† U† = A_T, because P_v normalizes A_S. Hence:

- F(n_c, n_t) ∩ C_k(n) maps into F(n_c, n_t) ∩ C_{k−1}(n) under corrections;
- GSC ∩ C(n) is closed under corrections. ∎

So a statement "F(n_c, n_t) ∩ C_k(n) ⊆ GSC" can be proved by induction on k inside the family. Theorem E uses this.

### 3.3 Theorem C (controlled gates)

**Theorem C.** Let n ≥ 2 and W = diag(I, V) ∈ C_5(n), with control qubit 1 and V ∈ U(2^{n−1}). Then:

- V normalizes a Pauli MASA A_L;
- W normalizes A_{⟨z_1⟩ ⊕ L};
- so W ∈ GSC(n).

The same conclusion holds for diag(I, V) ∈ C_k(4) whenever C_{k−1}(4) ⊆ GSC(4).

*Proof.*

- h = W (X_1 ⊗ I) W† ∈ C_4(n) and h² = I. By Theorem `level-four-gsc`, ⟨Γ(h), h⟩ ⊇ ⟨P̄(n), h⟩ is a finite
  2-group. (For the second statement, use Corollary A1 instead.)
- Lemma `tool-blocks`(3) with j = 1, e = 1 and P = I gives (X_1 ⊗ I) h = diag(V, V†). Hence ⟨P̄(n−1), V⟩ is a
  finite 2-group.
- By Lemma `tool-two-group`(2), V normalizes some A_L.
- Then (L, L) is a common GSC pair of the blocks I and V. By Lemma `tool-blocks`(1), W ∈ GSC. ∎

**Corollary C1.** Every W ∈ F(1, n−1) ∩ C_5(n) with a Clifford block is GSC.

*Proof.* Write W ≐ C_1 diag(A, B) C_2 with A Clifford. Then diag(A, B) = diag(I, BA†)(I ⊗ A), and I ⊗ A is
Clifford. ∎

- The paper's Proposition `controlled-clifford` covers Clifford V.
- Theorem C covers arbitrary V at level 5 and every n.
- For F(1,3) at n = 4, the open subcase is now "both blocks non-Clifford".

### 3.4 Theorem D (one target qubit, affine control permutation)

**Theorem D.** Let n ≥ 2 and U = C_1 (Σ_x |π(x)⟩⟨x| ⊗ V_x) C_2 ∈ C(n), with π an affine permutation of
F_2^{n−1} and one-qubit blocks V_x. Then U ∈ GSC(n).

*Proof.*

- Absorb Π_π ⊗ I, which is Clifford, so that W = ⊕_x V_x.
- For x ≠ y, diag(V_x, V_y) ∈ C(2) by Lemma `tool-blocks`(2). Since C(2) ⊆ GSC(2), Lemma `tool-blocks`(1)
  gives 𝓛(V_x) ∩ 𝓛(V_y) ≠ ∅.
- Lemma `tool-one-qubit`(2) gives a common pair for all blocks, and Lemma `tool-blocks`(1) concludes. ∎

At n = 4 the remaining F(3,1) case is a control permutation that is affinely equivalent to a Toffoli
(x, y, z) ↦ (x, y, z + xy). Then the gate is not Clifford-equivalent to a block-diagonal gate.

### 3.5 Theorem E (the F(2,2) case)

**Setup.**

- Let W ∈ F(2,2) ∩ C_k(4). Every permutation of F_2^2 is affine, so after Cliffords W = ⊕_{x∈F_2^2} B_x.
- B_x ∈ C_k(2), and every pair is compatible: 𝓛(B_x) ∩ 𝓛(B_y) ≠ ∅. This uses Lemma `tool-blocks`(1,2) and
  C(3) ⊆ GSC(3). Unlike the paper's Gaussian argument, it needs no conductor hypothesis.
- By Lemma `tool-unique`(2), dim P(B_x) ∈ {2, 3, 4}, with 4 iff B_x is Clifford.

**Lemma N (non-Clifford two-qubit blocks with dim P = 3).**

- If B ∈ C(2) is not Clifford and dim P(B) = 3, then P(B) = p^⊥ for a unique p ≠ 0.
- B ≐ K rot(P_p, λ), where K is Clifford, rot(P, λ) = (I + P)/2 + λ(I − P)/2, and λ is a dyadic root of unity
  not in μ_4.
- 𝓛(B) = {(L, γ_K L) : p ∈ L}.

*Proof.*

- Move p to z_1 and its image to z_1 by Cliffords. Then B = diag(V_0, V_1) commutes with Z_1.
- B (I ⊗ Q) B† is a Pauli for every one-qubit Q, so V_0 is Clifford and V_0† V_1 ≐ Q'' is a Pauli.
- Therefore B = (I ⊗ V_0)·(controlled Q'')·(diag(1, λ) ⊗ I).
- λ ∈ μ_{2^∞} by the CGK criterion, and λ ∉ μ_4 because B is not Clifford.
- Conjugate the last factor back to obtain rot(P_p, λ). ∎

**Cases.**

- **(1a) Some block has dim P = 2.** That block has a unique pair (Lemma `tool-unique`(2)), and pairwise
  compatibility propagates it to every block. Conductor-free; this is the paper's argument.
- **(2) All blocks Clifford.** Proposition `fib-sharp-small` (the Sylow-coset argument in Sp(4,2) ≅ S_6, by
  induction on the level). Conductor-free.
- **(N) All blocks non-Clifford with dim P = 3,** with labels p_x and bijections φ_x = γ_{K_x}|_{𝓛_{p_x}}.
  Pairwise compatibility gives ω(p_x, p_y) = 0.
  - If all p_x are equal, the paper's Cases 1b and 1c apply verbatim. They are combinatorial: pairwise agreeing
    permutations of a 3-element set, and the "all q_x in one Lagrangian" argument.
  - Otherwise, take p_a ≠ p_b and L_0 = span(p_a, p_b). Every p_x ∈ {p_a, p_b}^⊥ = L_0.
    - For any x, y with p_x ≠ p_y, the only common input is L_0, so φ_x(L_0) = φ_y(L_0).
    - Every x has p_x different from p_a or from p_b, so all φ_x(L_0) equal φ_a(L_0) = φ_b(L_0).
    - Hence (L_0, φ_a(L_0)) is a common pair.
  Conductor-free.
- **(M) Mixed:** at least one Clifford block, at least one block with dim P = 3, and none with dim P = 2.
  - This is where the paper uses Galois. In the paper, σ(W) ≐ W P_a with σ ∈ Gal(K_3/Q(i)), so all blocks share
    the label p. Then "p = 0 ⇒ B_x Gaussian ⇒ Clifford or CS" excludes a mixed configuration.
  - At conductor ≥ 3 the step "p = 0 ⇒ Gaussian ⇒ dim P ∈ {2, 4}" fails: K rot(P_p, ζ_{2^m}) is defined over K_m
    and has dim P = 3.
  - We close (M) as follows.

**Normalization in (M).**

- Conjugate by X^c on the controls and right-multiply by I ⊗ B_c^{-1}. Both are Clifford, so a Clifford block
  becomes B_0 = I.
- Every N block is then Π_x K_x rot(P_{p_x}, λ_x), with a Pauli Π_x, a Clifford K_x with symplectic part g_x, and
  an arbitrary scalar.

**Lemma M (necessary conditions from the level).**

- Hypothesis: W ∈ F(2,2) ∩ C_k(4), every correction of W is GSC, and B_0 = I.
  - For k = 5 the corrections lie in C_4(4), so this holds automatically.
  - For k ≥ 6 it follows from the induction hypothesis F(2,2) ∩ C_{k−1}(4) ⊆ GSC(4) and Theorem B.
- Conclusions:
  - (a) For every e ≠ 0 and every two-qubit Pauli P, the group H_{e,P} = ⟨P̄(2), B_e, B_z P B_y†⟩ is a finite
    2-group, where {y, z} = F_2^2 \ {0, e}. In particular:

        (*)  Fix(B_e) ∩ Fix(B_z P B_y†) ≠ ∅.

  - (b) Every Clifford block has γ of 2-power order, and so does γ_y γ_x^{-1} for any two Clifford blocks.
  - (c) B_e ∈ C_{k−1}(2), so every N-block angle satisfies λ ∈ μ_{2^{k−1}} \ μ_4.

*Proof.*

- h = W(X^e ⊗ P)W† is GSC, so ⟨P̄(4), h⟩ is a finite 2-group by Theorem `level-four-gsc` or Corollary A1.
- It contains V = (X^e ⊗ I)h = ⊕_x B_{x+e} P B_x† and its X^f-translates, which are block-diagonal.
- Restriction to block 0 is a homomorphism from the block-diagonal subgroup. Its image contains:
  - P̄(2);
  - B_e P, from V itself;
  - B_z P B_y†, from the translate by f = y.
- So H_{e,P} lies in the image of a finite 2-group. By Theorem `two-group-chamber`, H_{e,P} fixes a common Pauli
  MASA, which gives (*).
- (b) is the case P = I applied to Clifford blocks.
- (c) The block at 0 of (X^e ⊗ I)h_{e,I} ∈ C_{k−1}(4) is B_e ∈ C_{k−1}(2), and diag(1, λ) ∈ C_{k−1}(1) forces
  λ ∈ μ_{2^{k−1}}. ∎

**Lemma P (angle dependence).** Let M = rot(P_{p_z}, λ_z) P rot(P_{p_y}, λ_y)†, where λ_z, λ_y are non-Gaussian and
p = 0 means "no rotation". Then 𝓛(M) depends on the angles only as follows:

- p_z = 0 or p_y = 0, or p_z ≠ p_y: 𝓛(M) does not depend on the angles. The pair sets are:
  - (pz, py) = (0, 0): all (L, L);
  - exactly one of them zero, with nonzero label p: {(L, L) : p ∈ L};
  - distinct commuting labels: {(S, S)} with S = span(p_z, p_y);
  - anticommuting labels: ∅.
- p_z = p_y = p ≠ 0: let ν = λ_z λ̄_y if P commutes with P_p, and ν = λ_z λ_y otherwise. Then:
  - ν ∈ μ_2: all (L, L);
  - ν ∈ μ_4 \ μ_2: (L, t_p L), with t_p the transvection v ↦ v + ω(v, p) p;
  - ν ∉ μ_4: {(L, L) : p ∈ L}.

*Proof.*

- rot(p, a) rot(p, b) = rot(p, ab).
- P rot(p, a) = rot(p, a) P if P commutes with P_p, and a·rot(p, ā) P if it anticommutes.
- A rotation rot(p, ν) with ν ∉ μ_4 has P(rot) = p^⊥ exactly. Indeed, for v anticommuting with p,
  rot P_v rot† ∝ P_v rot(p, ν̄²), which is a Pauli iff ν² = ±1.
- For distinct commuting labels, M is Clifford-conjugate to (R_λ ⊗ R_ν)·Pauli. A tensor product of two
  non-Cliffords sends no Pauli outside span(z_1, z_2) to a Pauli.
- For anticommuting labels, M is Clifford-conjugate to (R_λ H R_ν H ⊗ I)·Pauli. The Bloch rotation
  R_z(α) R_x(β) with α, β ∉ (π/2)Z maps no coordinate axis to a coordinate axis.
- Right multiplication by a Pauli does not change pair sets. ∎

Checks of Lemma P:

- Exhaustive at μ_16: the symbolic table equals the matrix table in all 132,710,400 entries
  (`f22_symbolic.py compare`, `results/lemmaP_compare_mu16.json`, `logs/lemmaP_compare.log`).
- Exact at μ_32 for every angle pair with p_z = p_y (all 15 labels, all 16 Paulis, all 28 × 28 angle pairs), and on
  400 random samples of 24 angle pairs otherwise: 197,760 middle factors, 1,089 distinct pattern keys, no violation
  (`tests/test_angle_patterns.py`, `logs/angle_patterns.log`).

**Consequence of Lemma P for higher levels.**

- Condition (*) depends on the angles only through their classes in μ_{2^{k−1}}/μ_2 ≅ Z/2^{k−2}. More precisely,
  it depends on which of λ_x λ̄_y and λ_x λ_y lie in μ_2, in μ_4 \ μ_2, or outside μ_4.
- **Pattern realizability.** Every pattern of at most three angles that occurs at any level k ≥ 6 already occurs
  at level 6, that is, among ζ32^a with a ∈ Z/32 \ 8Z.
  - *Proof.* Write λ_x = ζ_{2^{k−1}}^{a_x}, M = 2^{k−2}, h = M/2 and b_x = a_x mod M. Non-Gaussian means
    b_x ∉ {0, h}. Then λ_x λ̄_y ∈ μ_2 iff b_x = b_y, and λ_x λ̄_y ∈ μ_4 \ μ_2 iff b_x = b_y + h. Likewise
    λ_x λ_y ∈ μ_2 iff b_x = −b_y, and λ_x λ_y ∈ μ_4 \ μ_2 iff b_x = −b_y + h.
  - So the pattern of a tuple (b_x) records, for each pair, which elements g of the Klein group
    V = {b ↦ b, b ↦ b + h, b ↦ −b, b ↦ −b + h} satisfy b_x = g(b_y).
  - V acts on Z/M \ {0, h}. The only points with nontrivial stabilizer are those with 2b = h, namely the special
    orbit {M/4, 3M/4}. Every other orbit has size 4 and V acts on it freely.
  - Hence the pattern of a tuple is determined by which positions share an orbit, whether each orbit is special,
    and, inside each orbit, the relative elements g with b_x = g(b_y). Any V-equivariant injection of the occurring
    orbits into Z/16 \ {0, 8} that sends special to special and free to free preserves the pattern.
  - Z/16 \ {0, 8} has the special orbit {4, 12} and three free orbits {1, 7, 9, 15}, {2, 6, 10, 14}, {3, 5, 11, 13}.
    At most three positions carry angles, so at most three free orbits are needed and such an injection exists. ∎
  - Exact machine check: `tests/test_pattern_realizability.py` enumerates all tuples of length 1, 2, 3 at levels
    7, 8, 9. Every one of the 1, 7 and 39 patterns occurs at level 6 (`logs/pattern_realizability.log`).
- So one computation over μ_32 settles every level k ≥ 6. The reduction a ↦ −a also preserves every class, so
  the 14 angles a ∈ {1, ..., 15} \ {8} already suffice; the full 28-angle run was done anyway.

**The computation (Prong B core, `f22_skeleton.py`, `f22_exact.py`, `f22_symbolic.py`).**

- **Stage 1 (symplectic skeletons).** Each block is C(g) or N(g, p), with g ∈ Sp(4,2) (720 maps) and p a nonzero
  label. B_0 = C(id). We enumerate all triples (B_01, B_10, B_11), with B_01 up to simultaneous Sp(4,2)
  conjugation (20 orbit representatives), satisfying:
  - pairwise compatibility;
  - no common pair;
  - Lemma M(b);
  - at least one N block.
  - Result: **262,968 skeletons survive**, so symplectic data alone cannot close the mixed case.
- **Stage 2 (exact).** For every skeleton and every assignment of angles, we evaluate (*) for all e ∈ F_2^2 \ {0}
  and all 16 Paulis P.
  - The pair sets of the middle factors rot_z P rot_y† are computed exactly over Z[ζ_16] or Z[ζ_32] (`batch2q.py`).
    They are transported by the inverse symplectic permutations; Pauli parts and block scalars do not affect (*).
  - **Level 5 (angles in μ_16 \ μ_4, 12 values):** 29,445,792 configurations, **0 satisfy (*)** (`results/f22_exact_k5.json`).
    The symbolic implementation of Lemma P gives the same answer (`results/f22_symbolic_N16.json`).
  - **Level 6, hence every level ≥ 6 (angles ζ32^a, a ∈ Z/32 \ 8Z, 28 values):** symbolic filter
    (`f22_symbolic.py run 32`): 232,251,936 configurations, **0 satisfy (*)** (`results/f22_symbolic_N32.json`,
    344 s). The ±-reduced run over 14 angles gives 42,166,544 configurations, also 0
    (`results/f22_symbolic_N32_reduced.json`).
    - The matrix pipeline at μ_32 (`f22_exact.py 6 --reduced`) was started and stopped because of machine load.
      The proof does not need it: the symbolic table rests on Lemma P, which is proved by hand, matches the matrix
      table exactly at μ_16, and matches exact μ_32 matrices on 197,760 middle factors.
  - **Cross-check (`tests/test_f22_crosscheck.py`):** independent of the transport-by-permutation shortcut. It builds
    explicit Clifford matrices for all 720 symplectic maps (breadth-first search over H, S, CNOT), forms actual
    blocks B_x = K_{g_x} rot(P_{p_x}, ζ16^{a_x}), and recomputes (*) from exact pair sets of the full products B_e
    and B_z P B_y†. On 80 random configurations from the skeleton list (pipeline verdict: (*) fails) and 80 random
    configurations whose blocks share a fixed Lagrangian (where (*) must hold), all 160 verdicts agree
    (`logs/f22_crosscheck.log`).

**Theorem E.**

- F(2,2) ∩ C_k(4) ⊆ GSC(4) for every k. Hence F(2,2) ∩ C(4) ⊆ GSC(4).

*Proof.* Induction on k.

- k ≤ 4: Theorem `level-four-gsc` (C_4(n) ⊆ GSC(n)).
- k ≥ 5: let W ∈ F(2,2) ∩ C_k(4). Its corrections lie in F(2,2) ∩ C_{k−1}(4) by Theorem B, so they are GSC by the
  induction hypothesis. Cases (1a), (2) and (N) give GSC directly; they hold at every level and every conductor.
- In case (M), Lemma M applies. Its conditions are angle-free in Stage 1, so the 262,968 skeletons cover every level.
  Lemma M(c) puts the angles in μ_{2^{k−1}} \ μ_4.
  - k = 5: the μ_16 computation leaves no configuration.
  - k ≥ 6: by Lemma P, (*) depends only on the skeleton, the Paulis and the angle pattern. By pattern
    realizability, that pattern occurs at level 6, where the μ_32 computation leaves no configuration.
  - So case (M) never occurs for a W whose corrections are GSC, and W falls in a case already shown to be GSC. ∎

Trust base for the computational part: the Stage-1 enumeration (`f22_skeleton.py`), the exact pair sets of
two-qubit middle factors (`batch2q.py`, cross-checked against the general `cyclo`/`pauli` code), the symplectic
transport (cross-checked against explicit Clifford matrices), and Lemma P (proof by hand plus the machine checks
above). No floating point enters any step.

**Corollary E1 (F(3,1) with a flag-type control permutation).** Let
U = C_1 (Σ_{x∈F_2^3} |π(x)⟩⟨x| ⊗ V_x) C_2 ∈ C(4), with π = α ∘ ρ ∘ β, α and β affine, and ρ preserving a complete
affine flag 0 < W_1 < W_2 < F_2^3. Toffoli-type permutations (x, y, z) ↦ (x, y, z + xy) are of this form. Then
U ∈ F(2,2), so U is GSC by Theorem E.

*Proof.*

- Absorb α and β, which are Clifford.
- Let f ∈ W_1^⊥, a 2-dimensional space of functionals. ρ^{-1} induces a permutation of F_2^3/W_1 ≅ F_2^2, and
  every permutation of F_2^2 is affine, so f ∘ ρ^{-1} is affine.
- Hence W (Z^f ⊗ I) W† = Σ_y (−1)^{f(ρ^{-1} y)} |y⟩⟨y| ⊗ I = ±Z^{f'} ⊗ I.
- Two independent such f give two independent commuting Pauli pairs, so U A_S U† = A_T with dim S = 2. ∎

With Theorem D, the only F(3,1) gates not yet known to be GSC are those whose control permutation is not
affinely equivalent to a flag-preserving permutation of F_2^3.

**Coverage at level 5.** Sort the gates of C_5(4) by the largest n_c for which they are n_c-GSC:

- n_c = 4: GSC by definition.
- n_c = 3: GSC (Theorem D, Corollary E1), except for non-flag-type control permutations.
- n_c = 2: GSC (Theorem E).
- n_c = 1: GSC if a block is Clifford (Corollary C1).

A level-5 counterexample would therefore have to be one of the following:

- (i) a gate with no Pauli pair at all;
- (ii) a gate in F(1,3) with two non-Clifford blocks and no second independent commuting Pauli pair;
- (iii) a gate in F(3,1) with a control permutation that is not of flag type.

- In the paper's architecture, this is the "return-two" endpoint, now at every conductor.
- At level 5 the remaining open steps are therefore:
  1. a non-GSC U ∈ C_5(4) has a Pauli pair (equivalently, lies in F(1,3));
  2. F(1,3) ∩ C_5(4) with two non-Clifford blocks leads to GSC or to a second Pauli pair.

### 3.6 Where the Q(i) proof is Gaussian-specific (the structural lemmas that break at conductor ≥ 3)

1. **Lemma `finite-endpoint`** (GSC or Pauli pair). The proof is a certificate over R_4, the Gaussian GSC
   involutions: 1,020 Clifford classes, with Proposition `lem-R_n` giving entries in μ_4.
   - At conductor m the analogous set R_4^{(m)} (entries in μ_{2^m}) is still finite.
   - But it is much larger, and the certificate (`plane-meeting-fixed-pauli-labels`) would have to be recomputed.
     This is the main missing piece for Q(ζ_8).
2. **F(1,3) lemmas** (`return-single`, `return-balanced`, `return-multiple`). These use:
   - the Galois automorphism σ: ζ8 → −ζ8, together with "every h'_v has entries in Q(ζ8)", which holds because the
     corrections are Gaussian;
   - the statement "the mixed block K_v is Gaussian, since σ(K_v) ≐ K_v";
   - certificates (`mixed-blocks-with-two-input-lagrangians`, `block-pair-domains`, and others) over Gaussian blocks.
   At conductor ≥ 3 the right automorphism is σ_m: ζ_{2^{m+1}} → −ζ_{2^{m+1}}. It fixes the corrections, so
   Proposition `tool-galois`(3) still gives σ_m(W) ≐ W P_a. But "fixed by σ_m" now means "over K_m", not Gaussian,
   so the finite lists no longer cover the blocks.
3. **Lemma `return-two`, Case 1.** As explained in 3.5, the step "p = 0 ⇒ B_x over Q(i) ⇒ I or CS" fails at
   conductor ≥ 3. **Theorem E replaces it** at every level and every conductor.
4. **Descent (`galois-normal-form`, `m-M-1`).**
   - Steps 1 to 3 give A = W^{-1}σ(W) ≐ diag i^{p·x}(−1)^{q(x)} for any Boolean function q. These steps work for
     n ≤ 4.
   - Step 4 proves deg q ≤ 2 using three-qubit facts:
     - on F_2^3, the Boolean functions of degree ≤ 2 are exactly the even-weight ones;
     - so every sign involution U F_a U† in a Pauli MASA is Clifford;
     - the seven derivatives e_a span these functions, and products of the U F_a U† yield the Cliffords
       I − 2(E_x + E_y), which leads to a contradiction.
   - On F_2^4, the derivatives of a cubic q are quadratic, but even weight no longer forces degree ≤ 2. For example,
     the sign function of CCZ ⊗ I has even weight. So the U F_a U† need not be Clifford, and the contradiction is
     not available.
   - With deg q ≥ 3, Step 5's identity F_a = ±Z^{Ta} also fails: F_a is a CZ-type diagonal Clifford, not a Pauli.
     Then no Pauli Z^p exists whose conjugate U Z^p U† can serve as the rotation axis of the descent
     U' = U·rot(Q, ζ_{2^M}^{-1}).
   - This is exactly the gap that Conjecture 1 asks to fill.

## 4. What is proved, refuted, isolated (summary table)

| Item | Status | Where |
|---|---|---|
| U ∈ GSC ⇔ Γ(U) finite 2-group (n ≤ 4) | proved | 3.1 |
| Conjecture 2 ⇔ local-to-global (LG4); LG fails at n = 5 | proved | 3.1 |
| F(n_c, n_t) ∩ C closed under corrections | proved | 3.2 |
| Controlled diag(I, V) ∈ C_5(n) is GSC, all n | proved | 3.3 |
| F(n−1, 1) with affine π is GSC, all n, all levels | proved | 3.4 |
| F(2,2) ∩ C_k(4), cases 1a, 2, N (all k, all conductors) | proved | 3.5 |
| F(2,2) ∩ C_5(4), mixed case | proved (exact computation, two implementations) | 3.5 |
| F(2,2) ∩ C_k(4), mixed case, all k ≥ 6 | proved (induction, Lemma P, pattern realizability, exact μ_32 run: 0 of 232,251,936) | 3.5 |
| Non-GSC U ∈ C_5(4) has a Pauli pair | open (Gaussian-only certificate) | 3.6 |
| F(1,3) ∩ C_5(4), both blocks non-Clifford | open | 3.3, 3.6 |
| F(3,1) with Toffoli-type (flag-type) control permutation | proved: lies in F(2,2) (Corollary E1) | 3.5 |
| F(3,1) with a control permutation not affinely equivalent to a flag-preserving one | open | 3.4, 3.5 |
| Counterexample to Conjecture 2 | none found | 5 |

## 5. Prong B: code, validation, searches

### 5.1 Code (all in the sprint directory, run with `uv run python ...`)

- `cyclo.py`: exact matrices over Z[ζ_N][1/2] (int64 coefficients, exact float64 BLAS path only while all partial sums stay below 2^52, otherwise an int64 path with overflow guards).
- `pauli.py`: labels, symplectic form, all Lagrangians (asserts 3/15/135/2295), exact Pauli supports via Walsh-Hadamard transforms, exact corrections, GSC pairs by DFS over isotropic subspaces (`gsc_pairs`) and by brute force over all Lagrangians (`gsc_pairs_bruteforce`).
- `gates.py`, `reduce.py`: exact gate constructors; Clifford synthesis of A_L → A_Z; exact monomial cores of GSC gates; `GeneralLevel` (exact level of any gate: GSC gates through their monomial core, non-GSC gates by exact recursion over all 4^n − 1 corrections, recording any non-GSC hierarchy gate met).
- `level.py`, `monolevel.c`: exact level of monomial gates (pure integer arithmetic mod 2^20), a Python oracle and a C kernel with memo table; cross-checked on 950 random monomials (`tests/test_fast_level.py`) and against the CGK criterion and the generic recursion (`tests/test_basic.py`).
- `sp4.py`, `batch2q.py`: Sp(4,2) (720 maps), the 15 two-qubit Lagrangians, exact batched Z[ζ_N] arithmetic for 4 × 4 matrices and exact two-qubit pair sets (`tests/test_batch2q.py` cross-checks against `cyclo`/`pauli`).
- `f22_skeleton.py`, `f22_exact.py`, `f22_symbolic.py`: the Theorem E computation. `tests/test_f22_crosscheck.py` recomputes (*) from explicit Clifford matrices; `tests/test_angle_patterns.py` checks Lemma P at μ_32.
- `search_lagrangians.py`: writes the 2295 Lagrangians (`results/lagrangians_n4.json`) and runs structured random searches.
- `verify.py`: independent verification of a claimed gate (unitarity; GSC by DFS and by brute force over all 2295 Lagrangians, which must agree; exact level, with `--paranoid` re-deriving every monomial-core level with the pure Python oracle).

### 5.2 Validation

- Known levels: T, CCZ, CS = 3; diag(1, ζ16) = 4; CT (controlled-T) = 4; the H_* example of the paper has level 4 and one stationary GSC pair.
- **U_E6** (paper Theorem `exact-cells` with k = n = 5): built exactly over Z[ζ_8] as Σ |x⟩⟨x| ⊗ {I, A, B, AB} with A = R_1R_2R_3R_4R_5, B = R_0R_2. Our DFS finds 0 GSC pairs, and `GeneralLevel` returns exact level 5 (786,624 monomial-kernel calls, 394 s; `logs/e6_level.log`). This reproduces the paper's five-qubit counterexample with independent code.

### 5.3 Searches

- Theorem E computation: Section 3.5 (exhaustive within its scope).
- Random structured families (`results/search_*.json`, exact arithmetic over Z[ζ_16][1/2], level cap 7). No
  family produced a non-GSC gate of level ≤ 7, and `GeneralLevel` met no non-GSC hierarchy gate in any recursion:

  | Family, seed | Samples | GSC (level) | non-GSC, level > 7 | undecided (int64 guard) |
  |---|---|---|---|---|
  | twolayer, 1 | 40 | 7 (level 4: 5, level 5: 1, level 6: 1) | 30 | 3 |
  | f13, 0 and 1 | 6 + 40 | 1 (level > 7) | 44 | 1 |
  | f31tof, 0 and 1 | 6 + 40 | 0 | 46 | 0 |
  | f22mix, 0 and 1 | 4 + 40 | 2 (level 7) | 42 | 0 |

  - "Undecided" means the exact int64 path refused a product whose coefficients could overflow. The script then
    records the gate as undecided instead of risking an inexact answer. Every undecided gate is non-GSC by the exact
    DFS, so none of them is a counterexample unless its level is ≤ 7, which was not decided.
  Honest assessment: random sampling essentially never lands in C_7(4); the hierarchy is a thin set, and a counterexample (if any) must have rigid structure (Theorem A: every correction must generate a finite 2-group with the Paulis). Exhaustive structured analyses of the type of Section 3.5 are the productive route.

## 6. Lean 4 + Palomar formalization plan

### 6.1 Challenge statement

```lean
import Mathlib

open Matrix

/-- Pauli label for `n` qubits: for each qubit, the pair (x, z) ∈ Bool × Bool. -/
abbrev PLabel (n : ℕ) := Fin n → Bool × Bool

/-- `P_v = i^{x·z} X^x Z^z` as a `2^n × 2^n` complex matrix (computational basis indexed by `Fin n → Bool`). -/
noncomputable def pauli (n : ℕ) (v : PLabel n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun a b => if (∀ j, a j = xor (b j) (v j).1) then
      (Complex.I) ^ (Finset.univ.filter (fun j => (v j).1 && (v j).2)).card *
      (-1) ^ (Finset.univ.filter (fun j => (v j).2 && b j)).card
    else 0

def IsPauliUpToPhase (n : ℕ) (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ (c : ℂ) (v : PLabel n), ‖c‖ = 1 ∧ U = c • pauli n v

/-- The Clifford hierarchy, `C 1 = Paulis`, `C (k+1) = {U unitary | U P U† ∈ C k for all Paulis P}`. -/
def hierarchy (n : ℕ) : ℕ → Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  | 0 => ∅
  | 1 => {U | IsPauliUpToPhase n U}
  | k + 2 => {U | U ∈ unitary _ ∧ ∀ v, U * pauli n v * star U ∈ hierarchy n (k + 1)}

/-- Symplectic form and Lagrangians on labels. -/
def omega {n : ℕ} (v w : PLabel n) : Bool :=
  (Finset.univ.filter (fun j => xor ((v j).1 && (w j).2) ((w j).1 && (v j).2))).card % 2 == 1

def IsLagrangian {n : ℕ} (L : Finset (PLabel n)) : Prop :=
  (∀ v ∈ L, ∀ w ∈ L, omega v w = false) ∧ L.card = 2 ^ n ∧
  (∀ v ∈ L, ∀ w ∈ L, (fun j => ((v j).1 ^^ (w j).1, (v j).2 ^^ (w j).2)) ∈ L)

def pauliAlgebra {n : ℕ} (L : Finset (PLabel n)) : Submodule ℂ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Submodule.span ℂ ((fun v => pauli n v) '' (L : Set (PLabel n)))

def IsGSC (n : ℕ) (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ L M, IsLagrangian L ∧ IsLagrangian M ∧
    (pauliAlgebra L).map (LinearMap.mulLeft ℂ U ∘ₗ LinearMap.mulRight ℂ (star U)) = pauliAlgebra M

/-- Wang-Zhang Conjecture 2, open cell. -/
theorem challenge_four_qubit_gsc : ∀ k ≥ 5, hierarchy 4 k ⊆ {U | IsGSC 4 U} := by sorry

/-- Partial result of this sprint (Theorem E, every level). -/
theorem f22_gsc : ∀ k, ∀ U ∈ hierarchy 4 k, IsNcGSC 4 2 U → IsGSC 4 U := by sorry

/-- The level-5 instance, the first formalization milestone. -/
theorem f22_level5_gsc (U) (hU : U ∈ hierarchy 4 5) (hF : IsNcGSC 4 2 U) : IsGSC 4 U :=
  f22_gsc 5 U hU hF
```

(`IsNcGSC n c U`: `U` maps the algebra of some isotropic `S` of dimension `c` onto that of some isotropic `T`.)

### 6.2 Architecture

1. **F_2 layer (kernel `decide`, no `native_decide`).** Labels as bit-vectors `Fin (4^n)` with `omega` by popcount; enumeration of the 15 two-qubit and 2295 four-qubit Lagrangians as explicit `Finset`s with `decide`-checked counts; Sp(4,2) as an explicit list of 720 maps with a decided group law; transvections; the action on Lagrangians as permutations of `Fin 15`.
2. **Finite-group layer (Mathlib).** Parity of fixed points of p-group actions (`MulAction.card_modEq_card_fixedPoints`) gives Theorem `two-group-chamber`; Sylow theorems give Theorem `level-four-gsc` and the Sylow-coset Proposition `fib-sharp-small`; Lemma `tool-flags` (flag stabilizers are Sylow 2-subgroups of Sym(F_2^n)).
3. **Cyclotomic layer (only where needed).** Z[ζ_{2^r}] as `Fin (2^(r-1)) → ℤ` with negacyclic multiplication, a proved ring isomorphism to `𝓞 (CyclotomicField (2^r) ℚ)` (or the subring generated by a primitive root via `IsPrimitiveRoot`), and matrices over it. Thanks to Lemma P, **Theorem E needs no cyclotomic certificate**: the angle dependence is a symbolic lemma about `rot p ν` (three algebraic identities plus the one-qubit Bloch-rotation fact), and the computation becomes pure F_2 combinatorics.
4. **Hierarchy layer.** Corrections lemma; Clifford invariance of levels; Lemma `tool-blocks` (restriction to joint eigenspaces of commuting Paulis); Lemma `tool-unique`(2) for two qubits; Lemma N; Lemma M.
5. **Certificate layer for Theorem E.** Data: the 262,968 skeletons (or, better, their orbits under Sp(4,2) × S_3 acting on positions, to be computed) and, for each skeleton and each angle-class pattern, a refutation witness (e, P) with Fix(B_e) ∩ Fix(B_z P B_y†) = ∅, all as 15-bit masks. The kernel checks each witness by bit operations. The completeness of the skeleton enumeration is itself a decidable statement over `Fin 720 × Fin 16` triples; to keep kernel time manageable, replace the brute enumeration by the orbit decomposition and a per-orbit witness, exported from `f22_symbolic.py`. For all levels, add the pattern-realizability lemma (the Klein-group orbit argument on Z/2^{k−2}, a short general proof) and index the witnesses by the 39 level-6 patterns instead of by angles.
6. **Palomar packaging.** Challenge file with the statement above (and `f22_level5_gsc` as the first deliverable), solution file importing the certificate as a generated Lean module; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); no `native_decide`, no `sorry`.

### 6.3 Effort estimate

- F_2 and finite-group layers: about 2 weeks (Timeroot/quantumLib has Pauli and Clifford groundwork).
- Lemmas N, M, P and `tool-blocks`: about 2 to 3 weeks.
- Certificate generation and kernel checking for Theorem E: about 1 week after orbit reduction.
- A full proof of Conjecture 2 is not in reach; the formalizable deliverable is Theorem E plus Theorems A to D.

## 7. Reproduction

```
cd /root/.local/share/vps-scratch/maths-sprints/quantum-semiclifford-4q
gcc -O2 -march=native -shared -fPIC -o libmonolevel.so monolevel.c
uv run python tests/test_basic.py && uv run python tests/test_fast_level.py && uv run python tests/test_batch2q.py
uv run python tests/test_e6.py level                 # U_E6: 0 GSC pairs, level 5 (about 7 min)
uv run python f22_skeleton.py results/f22_skeletons.json
uv run python f22_exact.py 5                          # level 5, matrix-based (about 7 min)
uv run python f22_symbolic.py run 16                  # level 5, symbolic (about 1 min)
uv run python f22_symbolic.py compare                 # Lemma P exhaustive at mu_16
uv run python f22_symbolic.py run 32 --reduced        # level 6, 14 angles (about 1.5 min)
uv run python f22_symbolic.py run 32                  # level 6, all 28 angles (about 6 min)
uv run python tests/test_f22_crosscheck.py
uv run python tests/test_angle_patterns.py            # Lemma P against exact mu_32 matrices
uv run python tests/test_pattern_realizability.py     # levels 7..9 patterns occur at level 6
# optional, not needed for the proof and not completed here (slow under load):
# uv run python f22_exact.py 6 results/f22_skeletons.json results/f22_exact_k6_reduced.json --reduced
uv run python search_lagrangians.py lagrangians
uv run python search_lagrangians.py search f22mix 100 1
uv run python verify.py --selftest
```

## 8. Limitations and next steps

- Theorem E's mixed case rests on an exact computer enumeration. At level 5 it has been run by two independent implementations and cross-checked against explicit matrices. At levels ≥ 6 it uses the symbolic implementation, which rests on Lemma P (proved by hand, matched exactly against the matrix table at μ_16 and against μ_32 matrices on 197,760 factors); the matrix run at μ_32 was not completed. None of it is formalized yet. Section 6 is the plan.
- The level-5 open steps are now sharply delimited: (1) "non-GSC ⇒ Pauli pair" at conductor ≤ 4 (the corrections of a level-5 gate lie in C_4(4), whose conductor is at most 4), and (2) F(1,3) with two non-Clifford blocks. For (2) the analog of Lemma M holds verbatim (with three-qubit blocks and ⟨P̄(3), B P A†⟩ finite 2-groups), but three-qubit blocks are not classified by a symbolic lemma like Lemma N, so the next step is a classification of three-qubit hierarchy gates whose Pauli-normalizing behavior is compatible with Lemma M, starting with conductor 3.
- The most promising route to the full level-5 case is a conductor-4 version of the paper's R_4 certificate pipeline (Lemma `finite-endpoint`), now that its last stage (F(2,2)) is available at every conductor.
