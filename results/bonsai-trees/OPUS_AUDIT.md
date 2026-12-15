# Independent referee audit: the disproof of Conjecture 6.9

**Verdict: PASS WITH MINOR NOTES.**

The disproof is correct. The two rootings of the 134-vertex tree in [witness.json](verification/witness.json) are nonisomorphic rooted trees with identical expected bonsai counts at every order $1\le m\le 134$. This refutes Conjecture 6.9 of Lillo and Rosas, [arXiv:2612.18870v1](https://arxiv.org/abs/2612.18870v1), as worded. Every step of [PROOF.md](PROOF.md) checks out, by hand and in exact arithmetic, including the two infinite families and the residue count in the corollary. I found no mathematical or computational defect. The notes in §6 are presentation polish.

Reviewer: Claude Opus 5.5, acting as a fresh-context review sub-agent, 2026-12-15. I wrote my verification program before reading `verify.py`, `audit.py` or `identity.py`. I created only this report and [verification/opus_independent_audit.py](verification/opus_independent_audit.py), modified no other file, and ran no git commands. Temporary logs stayed in the session scratchpad.

## 1. Statement and definitions, checked against the source

I read the TeX source at `/root/data/math-research/bonsai-trees/paper.tex` (SHA-256 digests of the PDF and the source archive match [SCREENING.md](SCREENING.md)).

- **Verbatim statement** (line 1449): "The sequence whose $m$-th term is the expected number of bonsai trees of order $m$ in a uniformly random labeling is a complete invariant of rooted trees."
- **Numbering.** All environments in a section share the `thm` counter (lines 58 to 70). In Section 6 the order is rem, prop, prop, thm, cor, rem, rem, conj, **conj**, rem, prop, prop, conj, so `conj:cumulant-hooks` is 6.9. The PDF text prints "Conjecture 6.9." with this wording. Corollary 7.7 (cited in AUDIT.md) and Remark 7.8 (used in my script) are also numbered correctly.
- **Definitions** (lines 263 to 276):
  - The ancestors of $v$ are "the *other* vertices on the path from $v$ to the root", so they are strict ancestors.
  - The depth is $d(v)=1+\#\text{ancestors}$.
  - A record satisfies $L(v)>L(u)$ for every ancestor $u$. The source states explicitly that "every root is a record".
  - Each edge joining a record to its parent is deleted, and the components are the bonsai trees.
  - A labeling is a bijection to $[n]$, uniformly random.
  - An isomorphism is a bijection preserving the parent relation, "and hence the roots". Children are unordered.

The checklist items, one by one:

| Question | Finding |
|---|---|
| Strict or non-strict ancestors? | Strict. The proof uses $p^{d-1}$ for the $d-1$ strict ancestors. |
| Strictly larger or larger? | Strictly. Labels are distinct, so the distinction is moot. |
| Is the root always a record? | Yes, stated at line 275. In the proof the root's weight is $p^0=1$. |
| Simultaneous or sequential cutting? | Simultaneous, with records of the original labeling. The two readings agree anyway. If $v$ is a record and $w$ is below it, then $L(v)$ exceeds everything above $v$, so $w$'s record status is unchanged by cutting above $v$. My brute force confirms this on all 37 trees with $n\le6$, cutting topmost-first and deepest-first and recomputing records after each cut. |
| Uniform random bijective labeling? | Yes. Ranks of i.i.d. uniform labels are uniform over bijections, even when the tree has automorphisms. |
| Rooted or unrooted? | Rooted ("All trees in this paper are rooted", line 263). Isomorphisms preserve roots. |
| Was any hypothesis dropped? | No. The conjecture has no hypothesis beyond "rooted trees": no binary, degree or size restriction. |

**Do two rootings of one unrooted tree refute it verbatim?** Yes. Two nonisomorphic rootings are two distinct unlabeled rooted trees. A complete invariant must separate them, and here it does not. That the two share an unrooted tree is an extra property, not a loophole. The pair is also nonisomorphic as plane trees, a fortiori.

**Consistency with the authors' evidence.** Section 8(a) (lines 1768 to 1773, also line 1443) verifies the conjecture for all 8,991,343,381 rooted trees with at most 26 vertices. The counterexample has 134 vertices, so there is no conflict. My code reproduces the authors' Remark 6.10 values (4, 1, 2/3, 1/2) for both order-10 forests and confirms that adjoining a root separates them.

**Freshness** (unauthenticated public reads, 2026-12-15). arXiv still lists only v1: the API reports published = updated = 2026-12-11T17:22:39Z. The authors' repository has 0 issues or pull requests, and its last commit is dated 2026-12-11. The conjecture's wording is therefore unchanged.

## 2. Line-by-line audit of PROOF.md

### §1, formula (1)

**Derivation, redone independently.** Condition on the label $p$ of $v$:

- The $d-1$ strict ancestors are all below $p$ with probability $p^{d-1}$.
- A descendant $w$ is in $v$'s bonsai exactly when every vertex on the path from $v$ (excluded) to $w$ (included) has label below $p$.
- These two events involve disjoint vertex sets, so they are conditionally independent.
- The cluster is root-anchored site percolation. Each child is excluded with probability $1-p$, which is the $y$ term, or included, which contributes $pz$ and recurses: the $x$ term.

So the conditional generating function is $zP_{F_v}(pz,1-p)$, as claimed.

**The step left implicit.** An induction on $D_{B(F)}=xP_F+pD_F$ gives
$$D_F(x,y)=\sum_{v}p^{\,d_F(v)-1}\,x\,P_{F_v}(x,y),\qquad p=1-y .$$
The root gets weight $p^0$, and the recursion pushes everything else down one level with a factor $p$. Hence $D_F(pz,1-p)/p=\sum_v p^{d(v)-1}zP_{F_v}(pz,1-p)$, and integrating gives $E_F(z)$. Checking the specific worries from the brief:

- There is no off-by-one between $d$ and $d-1$.
- There is no swap between $p$ and $1-p$: $x=pz$ marks an included vertex with label below $p$, and $y=1-p$ marks a boundary vertex.
- Every monomial of $D$ contains $x$ (by induction), so $D(pz,1-p)/p$ is a polynomial. The "removable singularity" is real and harmless.

**A discrete equivalent.** For a fixed root-containing subtree $S$ of $\mathrm{sub}(v)$ with $|S|=m$ and $b$ boundary children, $\Pr(\text{bonsai}(v)=S)=\frac{(d+m-2)!\,b!}{(d+m-1+b)!}$. The event is that $L(v)$ beats the $d-1$ ancestors and the $m-1$ other members of $S$, and loses to the $b$ boundary vertices. This is my method (a). Formula (1) exactly as written is my method (c). Both equal literal brute force on all 200 rooted trees with $n\le8$.

### §2

- **The key identity.** $P_S-P_T=y(\ell^2-P_Q)$, and $\ell^2-y-x\ell=\ell(\ell-x)-y=y(\ell-1)$, so $P_S-P_T=y^2(\ell-1)$.
- **The three seeds.** Write $\beta=P_{B(QK)}$. Then $a_1=y+x\ell^2\beta$, $a_2=\ell(y+x\ell\beta)$ and $a_3=y+xP_T$. All three differences in (2) follow, with no dependence on $K$. I confirmed this symbolically with $P_K$ a free variable.
- **Orders.** $|S|=|T|=5+k$ and $|F_j|=6+k$. $F_2$ really has two components.

### §3

- **The two vanishing differences.** $\det M=0$, since its rows lie in the span of $(1,1,1)$ and $(a_j)$. Each of the 9 cells is used once by $\{123,231,312\}$ and once by $\{132,213,321\}$ (each parity class forms a Latin square), so $\Delta e_3=0$.
- **Equal lower terms.** $D_{V_+}=D_{V_-}$.
- **Equation (3).** Expanding $\prod(y+xu_\sigma)=y^3+xy^2e_1+x^2ye_2+x^3e_3$ gives $\Delta P_U=x^3y\,\Delta e_2$. Also $\Delta D_U=x\Delta P_V+p\Delta D_V=\Delta P_U$.
- **The lemma $\Delta e_2=\det N$.** I checked it for a fully generic $3\times3$ matrix with nine free entries.
- **Factorization and determinant.** Column $j$ of $N$ equals the coefficient matrix times $(1,a_j,a_j^2)^T$. The coefficient matrix has determinant $y^2(xy\ell-xy)=xy^3(\ell-1)$.
- **Sign.** The two negative differences $(a_3-a_1)(a_3-a_2)$ multiply to a positive, giving $\Delta e_2=x^2y^7(\ell-1)^4(1+xy)$ and then (4).
- **No overlap or order mismatch between $U_\pm$.** Each side uses all nine cells once and differs only in how the cells are grouped into branches. All six $R_\sigma$ have order $3s+4$, because the three $F_j$ have the same order $s$.

### §4

- **Orders.** $18s+26=134+18k$.
- **The $P$ difference.** $\Delta P_W=xy\,\Delta P_V=y\,\Delta P_U$.
- **The $D$ difference, signs written out:**
$$D_{W_+}-D_{W_-}=x\big(P_{V_+}P_{U_-}-P_{V_-}P_{U_+}\big)+p\big(\Delta D_V-\Delta D_U\big)=\Delta P_W-p\,\Delta D_U=(y-p)\,\Delta P_U .$$
- **Substitution.** Put $x=pz$, $y=1-p$:
  - $x^5\mapsto p^5z^5$
  - $y^8\mapsto(1-p)^8$
  - $(x+y-1)^4\mapsto p^4(z-1)^4$
  - $1+xy\mapsto1+p(1-p)z$
  - $y-p\mapsto1-2p$

  Dividing by $p$ leaves $p^8$. Matching coefficients of $z$, the integrand is $z^5(z-1)^4\big[p^8(1-p)^8+z\,p^9(1-p)^9\big](1-2p)$. Both brackets are odd about $p=\tfrac12$, so every coefficient of $z$ integrates to 0.
- **Nonisomorphism.** $P$ is a rooted-isomorphism invariant: its recursion is symmetric in the children. $\Delta P_W=x^5y^9(x+y-1)^4(1+xy)\ne0$.
- **The structural certificate, derived.**
  - $R_\sigma$ has four root children exactly when $\sigma(1)=2$, because $F_2=L\,B(H)$ contributes two. That is $231$ on the even side and $213$ on the odd side.
  - The order-7 child is then $B(F_{\sigma(3)})$: $B(F_1)$ in $W_+$ and $B(F_3)$ in $W_-$.
  - Its unique child $F_1=B(L\,L\,B(Q))$ has 3 children, while $F_3=B(Q\,B(LL))$ has 2.
  - Every selection is forced (the subtree orders $1,5,7,8$ are distinct), so the certificate is valid.

### §5, corollary

- **The new determinant.** The new rows give coefficient determinant $y^2(xy\,P_C-xy\,P_E)=xy^3(P_C-P_E)$.
- **The new seed difference.** $P_C-P_E=x[\ell(y+xP_J)-(y+x\ell P_J)]=xy(\ell-1)$ for every $J$. This gives $\Delta P_U=x^6y^9(\ell-1)^4(1+xy)$ and integrand $z^6(z-1)^4p^9(1-p)^9(1+p(1-p)z)(1-2p)$, again odd.
- **Orders.** $2(9s+10+3(|C|+|E|))=164+18k+12j$.
- **Residues.** Write $n=164+6t$. Then $t=3k+2j$ is solvable for every $t\ne1$, and $t=1$ gives $n=170=134+18\cdot2$. So every $n\ge164$ with $n\equiv2\pmod 6$ is covered. Below 164, the families give only 134 and 152.

## 3. Independent computation

**The program.** [verification/opus_independent_audit.py](verification/opus_independent_audit.py) (SHA-256 `b20d78237f546d91f5eecafe8910a772bd8cf2d613a42ecece5775d501f10170`) uses only the standard library and exact `Fraction` and integer arithmetic. The final run was

```sh
python3 -I verification/opus_independent_audit.py --n8 --all-rootings --deep --crosscheck-tsv --mutants
```

on Python 3.13.5. Result: **74 PASS, 0 FAIL**, 80 s wall time, 36 MB peak memory, one core.

**Part 1: brute force.**
- I enumerated all 200 rooted trees with $n\le8$; the counts match A000081.
- All 4,894,311 labelings were processed by the literal definition: strict-ancestor records, union-find over the surviving edges, and a check that each component holds exactly one record.
- Three exact methods match brute force coordinate by coordinate:
  - (a) subtree and boundary enumeration;
  - (b) the hook sums of Corollary 7.7 followed by triangular inversion;
  - (c) formula (1) as written.
- The hook sums $H_j$ themselves also match.

**Part 1b: definitional controls.**
- Remark 6.10's forest values are reproduced.
- Remark 7.8's leaf identity holds on all trees with $3\le n\le7$.
- Sequential cutting gives the same vector as simultaneous cutting.
- The misreading "label exceeds the parent only" changes the vector for 31 of 37 trees.

**Part 2: the witness.** This part loads only `witness.json`.
- It is a valid tree: 134 vertices, $0\le$ `parent[i]` $<i$, 133 edges, and vertices 0 and 67 are adjacent.
- The AHU canonical codes of the two rootings differ.
- The structural certificate holds: (size 6, 3 children) for root 0 versus (6, 2) for root 67.
- The rooting at 0 equals $W_+$ and the rooting at 67 equals $W_-$, both built from PROOF.md's recipe with $K$ empty.
- Methods (a), (b) and (c) agree on each rooting, and **$E_m(T_0)=E_m(T_{67})$ for all 134 coordinates**.
- Sanity checks:
  - $\sum mE_m=134$ and $\sum E_m=\sum_v1/d(v)=1039/35$.
  - $E_1=1831/140$ and $E_{134}=1/134$.
  - All 134 entries are positive.
  - The vector equals `expectations.tsv`, which was read only after the independent equality was established.
- The polynomial differences on the actual trees:
  - $P(T_0)-P(T_{67})=x^5y^9(x+y-1)^4(1+xy)$
  - $D(T_0)-D(T_{67})=(y-p)\,x^5y^8(x+y-1)^4(1+xy)$
  - Splitting at the joining edge, the seeds differ by exactly $z^5(z-1)^4\big(\tfrac{8!8!}{17!}+z\tfrac{9!9!}{19!}\big)\ne0$. The join is essential.
- Negative controls:
  - Eight other roots give different vectors.
  - Four single-leaf moves each break the equality.
  - A perturbed $E_1$ is detected.
  - Over all 134 rootings there are 120 rooted-isomorphism classes but only 119 vectors, and the only collision is $\{0,67\}$.
- Monte Carlo with the literal definition, 20,000 labelings per rooting with fixed seeds, agrees with the exact values: max $|z|=1.56$.
- Record-count moments: $\mathbb E\binom R3$ differs by $-1/360360$ (root 0 minus root 67), while $j=1,2$ agree. This confirms README's claim that the pair says nothing about Conjectures 6.8 and 6.13.

**Part 3: symbolic algebra for §§2 to 5.**
- The generic lemma ($\Delta e_1=\det M$, $\Delta e_3=0$, $\Delta e_2=\det N$).
- The column factorization and the determinant $xy^3(P_C-P_E)$.
- The whole construction with five free input forests (both $P$ and $D$ free): $D_{V_+}=D_{V_-}$; $\Delta P_U=\Delta D_U=x^4y^4(P_C-P_E)\prod(a_j-a_i)$; $\Delta P_W=y\Delta P_U$; $\Delta D_W=(y-p)\Delta P_U$.
- Specialization with $P_K,D_K,P_J,D_J$ free gives (2), (4) and the §5 gap, all independent of $K$ and $J$.
- The exact integrands, their oddness, and the zero integrals.
- A direct expansion with free $P_K,D_K$ that skips the generic stage (5155 terms).

**Part 4: explicit family members.** I computed exact vectors for:
- the first family at $n=134,152,170,170,188$, using $K=\varnothing$, a leaf, two leaves, a 2-path and a cherry;
- the second family at $n=164,176,182,188,194$.

Every member has equal vectors, is nonisomorphic, and has adjacent roots.

**Part 5: RESULT.md claims.**
- $P$ is injective on all 486 rooted trees with $n\le9$.
- The three-coordinate family for $d=1..4$ ($n=22,38,66,118$) has equal depth profiles and gap $c_dz^d(z-1)^2$.
- The two-coordinate family for $k=0..4$ has gap $(2z-z^2)/((k+2)(k+3))$.
- The cyclic identity $\Delta D=\Delta P=\pm x^4y^2(a-b)(b-c)(c-a)$ holds.

**Part 6: self-mutation.** Six seeded bugs (off-by-ones in each method, a wrong Beta integral, a parent-only record test, deleting the wrong edges) are each rejected by the $n\le6$ brute-force validation.

## 4. The existing verification code

**Close reading.** I found no bugs.
- `verify.py`:
  - Its brute force walks strict ancestors and merges non-records into the parent component.
  - `root_law` uses $1/(a\binom{a+b}{b})$ with $a=d+m-1$, the correct Beta weight.
  - `build_pair` builds the rows, row/column choices and parity exactly as in PROOF.md.
- `audit.py`:
  - Its hook DP's `depth[u] + h` correctly counts vertices strictly below $u$.
  - Its "maximal chosen vertex" rule for record moments is correct.
- `identity.py`:
  - Its six explicit branch lists match one-line notation $123,231,312$ / $132,213,321$.
  - It joins each $U$ to the other side.

**Receipt.** Running the three scripts reproduces [receipt.txt](verification/receipt.txt) byte for byte, both with and without `-O`.

**Mutation testing.** I ran this in memory (patched source passed to `exec`, no files written). Of 10 mutants, **9 were killed**. They include AUDIT.md's three corruptions: second root 67 to 68, parent of vertex 5 from 3 to 1, and $E_1$ numerator 1831 to 1832. The one survivor, flipping `labels[u] < labels[v]` to `>` in `verify.py`'s brute force, is an **equivalent mutant**. Min-records under $L$ are max-records under $n+1-L$, and that map preserves the uniform law, so every $E_m$ is unchanged. It is not a defect.

## 5. The other files

- **[README.md](README.md):** every claim and number is confirmed, including the gap formula, the orders, $E_1$, $E_{134}$, $\sum E_m$ and the $-1/360360$ moment.
- **[SCREENING.md](SCREENING.md):** the digests, line references and statement of conventions are accurate.
- **[AUDIT.md](AUDIT.md):** its claims are confirmed. Its sentence that there was no fresh-context review is now superseded by this report (see P6).
- **[RESULT.md](RESULT.md):** not needed for the disproof. I re-derived the two operations ($\Delta P'=y\Delta P$, $\Delta D'=y\Delta D-p\Delta P$), the four-forest formulas, both near-collision families, and the two reconstruction arguments, including the $w^{s+1}$ coefficient step and the equality case $S=0$, $r=2$. They read correctly, and their computational claims pass Part 5.
- **[PROOF.pdf](PROOF.pdf):** 3 pages; the text matches PROOF.md. I rendered the permutation diagram, and each grid highlights the cells $(i,\sigma(i))$ of its label, with the even/odd split correct.

## 6. Findings

There are no mathematical defects and no code defects. Polish items, all optional:

- **P1 (PROOF.md §1).** State the closed form $D_F=\sum_v p^{d(v)-1}xP_{F_v}$ with its one-line induction. Also mention the conditional independence of the ancestor event and the descendant cluster given the label. At present "The recursion for $D$ gives exactly (1)" leaves the reader to reconstruct both.
- **P2 (PROOF.md §1 and §4).** The letter $p$ is both the polynomial $1-y$ and the integration variable. This is consistent once $y=1-p$ is substituted, but deserves a sentence or a different integration variable.
- **P3 (PROOF.md §3).** "Therefore $\Delta D_U=\Delta P_U$" silently uses $P_{U_\pm}=y+xP_{V_\pm}$ and $D_{U_\pm}=xP_{V_\pm}+pD_{V_\pm}$. One clause would fix it.
- **P4 (PROOF.md §5).** Only "the first determinant still vanishes" is restated. Add that $\Delta e_3=0$ and $D_{V_+}=D_{V_-}$ carry over, because the once-per-parity cell count never looks at the row contents.
- **P5 (PROOF.md theorem).** "Some tree of order $134+18k$ has two nonisomorphic rootings" uses "tree" for an unrooted tree, while the source's convention is that every tree is rooted. Say "some unrooted tree", as README already does.
- **P6 (README.md and AUDIT.md).** "No proof assistant or external reviewer has certified it" and "There was no separate fresh-context human or agent review" are now partly outdated. An independent AI review exists; a human referee and formal verification still do not. Updating the verification tier is the owner's call.
- **P7 (informational, verify.py).** Its brute force cannot distinguish max-records from min-records, as the equivalent mutant in §4 shows. This is harmless for $E_m$. The record orientation is pinned by the definition, and the parent-only misreading is caught by my brute force and by `audit.py`'s literal subset check.

## 7. Limits

- **Independence.** Our disproof (`PROOF.md`) was originally discovered by GPT-6.3 Astra, and this audit was conducted in a fresh context with independently written code by Claude Opus 5.5 (cross-provider relative to our disproof). Note that Lillo and Rosas's cited arXiv preprint (`arXiv:2612.18870v1`) separately disclosed Claude Opus 5.5 in its own AI disclosure; this audit is independent in context and implementation from both.
- **Scope at audit time.** At the time this informal audit was written, no human referee or proof assistant had checked the proof yet; the complete Lean 4 (`v4.36.0`) kernel-checked formalization in `lean/Bonsai69/` was added subsequently (see [FORMALIZATION.md](FORMALIZATION.md)). No external human mathematician has refereed it yet.
- **Range of brute force.** Brute force reaches $n=8$. On the 134-vertex witness, the evidence is three exact methods that agree with each other and with brute force on small trees, plus a literal Monte Carlo check.
- **Prior art.** The prior-art check covered arXiv versions and the authors' repository only.

None of these limits weakens the verdict. The proof is short, every identity in it was verified symbolically for arbitrary inputs, and the witness was verified exactly.
