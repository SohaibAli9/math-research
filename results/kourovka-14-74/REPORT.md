# Kourovka 14.74 (L. Pyber): sprint report

Date: 15 December 2026. Sprint folder: `/root/.local/share/vps-scratch/maths-sprints/kourovka-14-74/` (written below as `./`).
`/root/hobby/math-research` was not modified. Its Lean oleans were read only; `main` is still at `db7207f`.

> **Question (FC `Kourovka.«14.74».kourovka_14_74`).** For every finite group `G` and every choice of
> one Sylow `p`-subgroup `P_p` for each prime `p ∣ |G|`, is `k(G) ≤ ∏_p k(P_p)`?
> Here `k` is the number of conjugacy classes.

Write `R(G) = k(G) / ∏_p k(P_p)`. The question asks whether `R(G) ≤ 1` always holds.

## 0. Verdict

1. **No counterexample was found.** No group anywhere in the search has `R(G) > 1`. The search covered all
   SmallGroups up to order 2000, 2,320 ctbllib tables, S_n and A_n for n ≤ 300, 90 wreath products and affine
   groups, and every primitive (degree < 4096) and transitive (degree ≤ 23) group not skipped by the size limits
   in §3.5.
2. **Every group of order ≤ 2000 satisfies 14.74.** This rests on two parts:
   * a theorem (T1 below) covering every order except eleven;
   * an exhaustive GAP check of all **64,587** groups of those eleven orders.

   The largest ratio among non-nilpotent groups is `17/19 ≈ 0.895`, at `SmallGroup(1728,11813)`. Among groups with no
   Sylow tower and two nonabelian Sylow subgroups, it is only `71/119 ≈ 0.597`, at `SmallGroup(1296,670)`.
   The extremal values were rechecked three independent ways.
3. **Elementary theory.** Everything below follows from the subgroup inequality `k(G) ≤ k(H)[G:H]` and Gallagher's
   quotient inequality. Gallagher's inequality and the normal-Hall closure are folklore (FRONTIER_SCOUT_REPORT.md
   says so). The rest was not found in the sources checked (§1). T1 and the equality theorem E are the statements
   most likely to be useful.
   * **(T1)** The inequality holds whenever at most one Sylow subgroup is nonabelian. Hence it holds when
     `p³ ∣ |G|` for at most one prime `p`, in particular for all `|G| < 216`.
   * **Reductions.** The inequality is preserved by four constructions: normal Hall extensions, passing up from a
     subgroup of full order at the nonabelian primes, quotients by normal subgroups built from abelian-Sylow primes,
     and direct products.
   * **Minimal counterexample.** A minimal counterexample has order > 2000. It has at least two nonabelian Sylow
     subgroups and no normal Hall subgroup. If solvable, *every* Sylow subgroup is nonabelian.
   * **(E) Equality.** For groups with a Sylow tower, and for groups with at most one nonabelian Sylow subgroup,
     `k(G) = ∏ k(P_p)` holds **iff G is nilpotent**. Among all 64,587 groups, no non-nilpotent group reaches
     `R(G) = 1`.
4. **Lean 4 v4.36.0, compiled, zero `sorry`, standard axioms only** (`lean/Gallagher.lean`, 589 lines).
   It contains:
   * Gallagher's inequality `k(G) ≤ k(N)·k(G/N)`, built on the `Kourovka2052/Section1.lean` commuting-pair library;
   * T1 and the `|G| < 216` corollary;
   * normal-Hall closure;
   * **14.74 for every finite group with a Sylow tower**, stated in exactly the FC shape;
   * the subgroup reduction SUB: 14.74 for `G` follows from 14.74 for any subgroup containing a full Sylow
     subgroup at every prime where `G` has nonabelian Sylow subgroups.

   See `LEAN_PLAN.md`.
5. **Side result (Navarro, Publ. Mat. 2023, Problem 2.3).** Problem 2.3 asks whether `k(G) ≤ l(G)·k(P)` for
   p-solvable G with `O_{p'}(G) = 1`, where `l(G)` counts p-regular classes. No violation was found among the groups
   scanned: 2,965 qualifying (group, p) pairs, maximum ratio `17/26` (§3.6). Without `O_{p'}(G) = 1` the
   inequality `k(G) ≤ k_{p'}(G)·k(P)` fails for 2,565 of the 64,587 groups of §3.1 at some prime (e.g.
   `SmallGroup(1728,12057)`, ratio 1.635), so that hypothesis is essential.

## 1. Statement, scope and prior art

* **FC statement** (fetched with `gh api`, 15 Dec 2026), `FormalConjectures/Kourovka/14_74.lean`:
  `∀ (G : Type) (_ : Group G), Finite G → ∀ P : (p : (Nat.card G).primeFactors) → Sylow (p : ℕ) G, Nat.card (ConjClasses G) ≤ ∏ p, Nat.card (ConjClasses (P p))`.
  The tag is `@[category research open]`.
* **Folklore.** Gallagher (1970) proved `k(G) ≤ k(N) k(G/N)`. For subgroups, `k(G) ≤ k(H)·[G:H]`
  (commuting probability does not drop on passing to a subgroup). Itô: if all class sizes are powers of one prime
  p, then `G = P × A` with A abelian. Glauberman's lemma for coprime actions.
* **Closest recent work.** T. Correia, "A Sylow and prime-to-p conjugacy class bound ...", 9 Dec 2026
  (https://www.tomdco.com/research/pyber-kourovka-14-74-sylow-classes, Zenodo DOI 10.5281/zenodo.24997954).
  The page credits OpenAI Codex with the proof, code and exposition, and a separate Codex session with reviewing
  them. It links source code and Lean.
  * It proves `k(G) ≤ k_{p'}(G) k(P)` when `O_p(G)` is abelian with a p-group centralizer and small Sylow index.
  * It deduces 14.74 for solvable groups under that hypothesis whenever 14.74 holds for a Hall p'-subgroup, in
    particular when `|G|` has exactly two prime divisors.
  * Our T1, reductions, equality theorem and the order-2000 verification do not appear there. Our Lean development
    is independent of it.
* **Navarro, "Problems on characters: solvable groups", Publ. Mat. 67 (2023) 173-198**, Problem 2.3, quoted:
  "If G is p-solvable and O_{p'}(G) = 1, is it true that k(G) ≤ l(G) k(P)?"
  * For solvable G with `O_{p'}(G) = 1`, a positive answer to 2.3 combined with 14.74 for a Hall p'-subgroup H
    gives 14.74 for G, because every p-regular class meets H, so `l(G) ≤ k(H)`.
  * This is the bridge Correia uses.
* **Kourovka 14.44**, as summarized in `FRONTIER_SCOUT_REPORT.md` (is `k(AB) ≤ k(A)k(B)` when `|A|` and `|B|` are
  coprime?), is the solvable core. A positive answer for Sylow-basis factorizations would imply 14.74 for solvable
  groups.

## 2. Theory (all proofs elementary; Lean status in brackets)

Notation: `π(G)` is the set of primes p whose Sylow p-subgroups are nonabelian. Each `P_p` is a Sylow p-subgroup.
Two facts are used throughout:
* `|G| = ∏_p |P_p|`;
* `k(A) = |A|` iff A is abelian.

**Lemma S (subgroup bound) [Lean: `classNum_le_mul_index`].** `k(G) ≤ k(H)·[G:H]` for every subgroup `H ≤ G`.
*Proof.* `Section1.classNum_mul_le_of_subgroup`. It uses `|C_G(x)| ≤ [G:H]·|C_H(x)|` and counts commuting pairs twice.

**Lemma G (Gallagher) [Lean: `classNum_le_mul_quotient`].** `k(G) ≤ k(N)·k(G/N)` for every `N ⊴ G`.
*Proof.* Let `b` be a coset of N and `g ∈ G`. If some `y₀ ∈ b` commutes with g, then `y ↦ y₀⁻¹y` injects
`{y ∈ b : gy = yg}` into `C_N(g)`. Hence `|{y ∈ b : gy = yg}| ≤ |C_N(g)|`. Summing over pairs of cosets gives
`#{commuting pairs of G} ≤ #{commuting pairs of G/N} · #{commuting pairs of N}`. Divide by `|G| = |N||G/N|`. ∎

**Theorem T1 [Lean: `pyber_of_atMostOneNonabelian`].** If at most one Sylow subgroup of G is nonabelian, then
14.74 holds for G.
*Proof.* If all Sylow subgroups are abelian, then `k(G) ≤ |G| = ∏|P_p| = ∏k(P_p)`. Otherwise let `P = P_{p₀}` be the
nonabelian one. Lemma S gives `k(G) ≤ k(P)·[G:P] = k(P)·∏_{q≠p₀}|P_q| = ∏_p k(P_p)`. ∎

**Corollary T1' [Lean: `pyber_of_cube_condition`, `pyber_of_card_lt_216`].** A group of order `p` or `p²` is
abelian. So 14.74 holds whenever `p³ ∣ |G|` for at most one prime p. This covers every cube-free order, every
order `p^a·m` with m cube-free and coprime to p, and every `|G| < 216 = 2³·3³`.

**Theorem H (normal Hall closure) [Lean: `pyber_of_normalHall`].** Let `N ⊴ G` with `gcd(|N|, [G:N]) = 1`. If
14.74 holds for N and for G/N, then it holds for G.
*Proof.*
* For `p ∣ |N|`, `P_p ≤ N`, since the image of `P_p` in G/N is a p-group of order dividing `[G:N]`. So `P_p` is a
  Sylow subgroup of N.
* For `p ∤ |N|`, `P_p ∩ N = 1`, so `P_p ≅ P_pN/N`, which is a Sylow subgroup of G/N.
* Now apply Lemma G. The primes split disjointly between N and G/N. ∎

**Corollary H' [Lean: `SylowTower.pyber`, `kourovka_14_74_of_sylowTower`].** 14.74 holds for every group with a
Sylow tower. Induct, peeling off a normal Sylow subgroup (a normal Hall subgroup) each time; p-groups are trivial
cases. Covered classes:
* supersolvable groups;
* groups of squarefree order;
* `p^a q^b`-groups with a normal Sylow subgroup;
* more generally, every group that can be broken down completely by normal Hall subgroups, since H applies at every
  step.

**Theorem SUB [Lean: `pyber_of_subgroup`, `kourovka_14_74_of_subgroup`].** Let `H ≤ G` with `|G|_π ∣ |H|`, where `π = π(G)`. If 14.74 holds for H, it holds for G.
*Proof.*
* For `p ∈ π`, a Sylow subgroup of H is a Sylow subgroup of G.
* For `p ∉ π`, Sylow subgroups of H are abelian, so their class number is `|H|_p`.
* By Lemma S, `k(G) ≤ k(H)[G:H] ≤ ∏_{p∈π}k(P_p)·∏_{p∉π}|H|_p·∏_{p∉π}|G|_p/|H|_p = ∏_p k(P_p)`. ∎

The Lean proof states the hypothesis one prime at a time (`p ∣ [G:H]` forces the Sylow p-subgroups of G to be
abelian), so no set `π` has to be built.

For solvable G, take H to be a Hall π-subgroup. **14.74 for solvable groups thus reduces to solvable groups all of
whose Sylow subgroups are nonabelian.**

**Theorem QUOT.** Let `N ⊴ G` be a normal subgroup whose order involves only primes outside π. If 14.74 holds for
G/N, it holds for G.
*Proof.*
* `k(G) ≤ k(N)k(G/N) ≤ |N|·k(G/N)`.
* Sylow subgroups of G/N are `≅ P_p` for `p ∈ π`, and abelian of order `|G|_p/|N|_p` for `p ∉ π`.
* Multiply out. ∎

**Theorem DIRPROD.** 14.74 is closed under direct products, because `k(A × B) = k(A)k(B)` and
`Syl_p(A×B) ≅ Syl_p(A) × Syl_p(B)`.

**Corollary M (a minimal counterexample).** Let G be a counterexample of least order. Then:
* **(M1)** `|G| > 2000`, and `p³q³ ∣ |G|` for two distinct primes p, q (by §3.1 and T1').
* **(M2)** `|π(G)| ≥ 2` (by T1).
* **(M3)** No proper subgroup contains a full Sylow p-subgroup of G for every `p ∈ π(G)` (by SUB). In particular, if
  G is solvable then *all* its Sylow subgroups are nonabelian.
* **(M4)** `O_{π'}(G) = 1` (by QUOT).
* **(M5)** G has no nontrivial proper normal Hall subgroup (by H). So no Sylow subgroup is normal, and G is not
  p-nilpotent for any p.
* **(M6)** G is not a nontrivial direct product (by DIRPROD).

**Theorem E (equality).** Suppose G has a Sylow tower, or at most one nonabelian Sylow subgroup. Then
`k(G) = ∏ k(P_p)` iff G is nilpotent. (Nilpotent ⇒ equality is clear, since `G ≅ ∏ P_p`.)
*Proof of ⇒.*
* **T1 case.** Equality in Lemma S for `H = P_{p₀}` forces `|C_G(x)| = [G:H]|C_H(x)|` for **every** `x ∈ G`, since
  every term of the counting sum must be tight. Then `|x^G| = |P : C_P(x)|` is a power of `p₀` for all x. By Itô,
  `G = P × A` with A abelian, so G is nilpotent. If all Sylow subgroups are abelian, `k(G) = |G|` forces G abelian.
* **Sylow-tower case.** Induct on `|G|` with P a normal Sylow p-subgroup. Equality forces equality in Lemma G and
  for G/P. By induction G/P is nilpotent.
  * Tracing the proof of Lemma G: equality forces every coset of P to meet `C_G(y)` for every `y ∈ P`. That is,
    `G = P·C_G(y)`, so every G-class inside P is a single P-class.
  * Let K be a complement (Schur-Zassenhaus). K acts coprimely on P and fixes every P-class. By Glauberman's lemma,
    each class meets `C_P(K)`.
  * A proper subgroup cannot meet every conjugacy class, so `C_P(K) = P`. Hence `G = P × K`, which is nilpotent. ∎

  This is consistent with the data: among the 62,137 non-nilpotent groups of §3.1, none has `R = 1`. The equality
  question for the FRONTIER class remains open.

## 3. Computation (Prong A)

GAP 4.14.0. The Debian `gap-smallgrp` package lacks the orders above 1000 that this search needs: a probe of
order 1728 failed. The full **SmallGrp 1.7.0** was therefore installed *inside the sprint folder*: `gaproot/pkg`, SHA-256
`1bac5dd020d6ce38ec0879495424c964491437991961a5bb82b97f28dd734442` (`downloads/SmallGrp-1.7.0.tar.gz`). It is loaded via `gap/gaprun.sh`, which prepends the sprint GAP root; the
system GAP was not modified.

### 3.1 Exhaustive SmallGroups search (`gap/run_smallgroups.sh`, `gap/sg_worker.g`, `gap/lib.g`)
Only orders `n ≤ 2000` with `p³q³ ∣ n` for two distinct primes can carry two nonabelian Sylow subgroups. Every other
order is settled by T1'. There are eleven such orders: the multiples of 216 up to 1944, plus 1000 and 2000.
For **every** group of these orders the search computed:
* `k(G)` and every `k(P_p)`;
* the ratio as an exact rational;
* normality of each Sylow subgroup and whether G has a Sylow tower;
* the first theory rule of §2 that proves the group (`lib.g: ReductionStatus`).

The rules are: NIL (nilpotent); T1; HALLEXT (Theorem H, recursively); SUB and QUOT (recursively); DIRPROD; otherwise
**FRONTIER** (proved only by this computation). A rule counts only if the smaller groups it needs are themselves
decided by a rule, never by FRONTIER. SUB and QUOT need a prime with abelian Sylow subgroups next to two nonabelian
ones. In this range that happens only at orders 1080 and 1512, and there every group was either HALLEXT (checked
first) or had a FRONTIER Hall π-subgroup. So SUB and QUOT never decided a group here, and the table has no column
for them.
Coverage was checked against `NrSmallGroups` (`analysis/summarize_sg.py`, output in `analysis/sg_summary.txt`).

| order | groups | NIL | T1 | HALLEXT | DIRPROD | FRONTIER | max R (non-nilpotent) | max R (FRONTIER) |
|---|---|---|---|---|---|---|---|---|
| 216 = 2^3·3^3 | 177 | 25 | 131 | 17 | 0 | 4 | 3/5 ≈ 0.600 (#44) | 19/55 ≈ 0.345 (#90) |
| 432 = 2^4·3^3 | 775 | 70 | 576 | 110 | 0 | 19 | 5/7 ≈ 0.714 (#111) | 29/77 ≈ 0.377 (#243) |
| 648 = 2^3·3^4 | 757 | 75 | 490 | 147 | 2 | 43 | 61/85 ≈ 0.718 (#93) | 49/85 ≈ 0.576 (#259) |
| 864 = 2^5·3^3 | 4725 | 255 | 3565 | 798 | 0 | 107 | 9/11 ≈ 0.818 (#315) | 49/121 ≈ 0.405 (#2312) |
| 1000 = 2^3·5^3 | 199 | 25 | 160 | 14 | 0 | 0 | 13/25 ≈ 0.520 (#48) | none |
| 1080 = 2^3·3^3·5 | 583 | 25 | 496 | 54 | 0 | 8 | 3/5 ≈ 0.600 (#184) | 19/55 ≈ 0.345 (#290) |
| 1296 = 2^4·3^4 | 3609 | 210 | 2060 | 1099 | 17 | 223 | 95/119 ≈ 0.798 (#273) | 71/119 ≈ 0.597 (#670) |
| 1512 = 2^3·3^3·7 | 889 | 25 | 736 | 114 | 0 | 14 | 3/5 ≈ 0.600 (#355) | 19/55 ≈ 0.345 (#492) |
| 1728 = 2^6·3^3 | 47937 | 1335 | 38400 | 7574 | 4 | 624 | 17/19 ≈ 0.895 (#11813) | 5/11 ≈ 0.455 (#12914) |
| 1944 = 2^3·3^5 | 3973 | 335 | 2212 | 1121 | 14 | 291 | 151/175 ≈ 0.863 (#225) | 49/85 ≈ 0.576 (#832) |
| 2000 = 2^4·5^3 | 963 | 70 | 765 | 128 | 0 | 0 | 23/35 ≈ 0.657 (#121) | none |
| **total** | **64,587** | 2,450 | 49,591 | 11,176 | 37 | **1,333** | **17/19** | **71/119** |

**Result: R(G) ≤ 1 for all 64,587 groups. Every group of order ≤ 2000 satisfies 14.74.**
* No non-nilpotent group has `R = 1`.
* 4,676 of the groups have no Sylow tower: 3,306 T1, 1,333 FRONTIER and 37 DIRPROD. Their maximum ratio is `71/119`.
* The 18 nonsolvable groups (orders 1080 and 1512) have `R ≤ 3/25`.

Maximum ratio by class (`analysis/`):

| class | max R | witness |
|---|---|---|
| T1, non-nilpotent | 17/19 ≈ 0.895 | SmallGroup(1728,11813), k = 459, k(P₂)k(P₃) = 19·27 |
| HALLEXT (two nonabelian Sylow subgroups, tower) | 185/209 ≈ 0.885 | SmallGroup(1728,1307), k = 185, 19·11 |
| no Sylow tower, two nonabelian Sylow subgroups (= FRONTIER here) | 71/119 ≈ 0.597 | SmallGroup(1296,670) = (C9×C3):(SL(2,3).C2), 7·17 |
| DIRPROD | 8/21 ≈ 0.381 | SmallGroup(1296,2080) |
| nonsolvable | 3/25 = 0.12 | SmallGroup(1080,63) |

### 3.2 Three-way verification of the extremal groups (`gap/verify_top.g`, `logs/verify_top.tsv`)
For the 11 extremal groups (the top of each class and each order's FRONTIER maximum), `k(G)` and each `k(P_p)`
were recomputed three ways:
* (A) the pc-group class algorithm;
* (B) the class algorithm on an isomorphic permutation group;
* (C) Burnside's count `k = |G|⁻¹ Σ_{x∈G} |C_G(x)|`, element by element, with no class list.

All three agree for all 11 groups (`ok = true`).

### 3.3 Shape of the FRONTIER
* All 1,333 FRONTIER groups have no Sylow tower, and their Sylow 2- and 3-subgroups are both nonabelian.
  * 1,311 are solvable `{2,3}`-groups.
  * 21 are solvable `{2,3,5}`- or `{2,3,7}`-groups.
  * One is nonsolvable: `SmallGroup(1080,260) = 3.A6`, with `R = 17/275`.
* The top FRONTIER group is `SmallGroup(1296,670) = (C9×C3):(SL(2,3).C2)`, with `k = 71` and `k(P_2)k(P_3) = 7·17`.
* The four FRONTIER groups of order 216 are `SmallGroup(216,90) = (C2×C2):(C9:C6)` and
  `SmallGroup(216,92)`, `SmallGroup(216,95)` (both `(C3×C3):S4`), each with `R = 19/55`, and
  `SmallGroup(216,153) = (C3×C3):SL(2,3) = ASL(2,3)`, with `R = 2/11`.
* Structure descriptions are from `StructureDescription` in GAP and describe isomorphism type only loosely.

### 3.4 Targeted families (`gap/fam_*.g`, `logs/fam/`)
* **ctbllib, all 2,320 non-duplicate ordinary tables.** This includes all 156 simple tables (every sporadic, many
  Lie-type groups, `A_n`), their automorphic extensions and many maximal subgroups. Each was certified by the
  *proved* bound `∏_p k(P_p) ≥ ∏_p max(k_p(G), n_p(p−1)+1)`:
  * `k_p(G) ≤ k(P)`, because every p-class meets P;
  * `k(P) ≥ n(p−1)+1` for `|P| = p^n`, by a chief-series count.

  All 2,320 satisfy `k(G) ≤` this bound, up to the Monster. The only table where `k(G)` equals the bound is the
  2-group `2.D16`, which is nilpotent. Among nonabelian simple groups the largest `k(G)/bound` is `1/9`, for A5.
  The sporadic groups are far from extremal, e.g. `k(M)/bound ≈ 1.8e−21` and `k(J4)/bound ≈ 1.1e−11`.
* **S_n, A_n for n ≤ 300 by exact formulas** (`analysis/symmetric.py`). The formulas are `k(S_n) = p(n)`, the
  Sylow structure `∏ (C_p≀…≀C_p)^{a_i}` with `k(H≀C_p) = (k^p − k)/p + pk`, and `k(A_n)` from parity and
  distinct-odd-part counts. For A_n's Sylow 2-subgroup the bound `k(Q) ≥ k(P)/2` was used.
  * The largest ratios are `R(S_3) = 1/2` and `R(S_4) = 1/3`.
  * For A_n the bound peaks at `2/15` at n = 5, where the true value is `R(A_5) = 5/60 = 1/12`.
  * R decays superexponentially, e.g. `R(S_300) ≈ 5.9e−475`.
  * The formulas match GAP exactly for n ≤ 13 (`logs/fam/misc.tsv`).
* **Wreath products `H ≀ K`** with `H ∈ {S3, A4, S4, D8, Q8, SL(2,3), GL(2,3), 3^{1+2}, C3, ASL(2,3), SmallGroup(216,90)}`
  and `K ∈ {C2, C3, S3, C4, V4, D8, A4, S4}`, order ≤ 10⁹: 78 groups (41 T1, 25 FRONTIER, 10 NIL, 2 HALLEXT).
  * The largest non-nilpotent ratio is `R(C3 ≀ S3) = 11/17 ≈ 0.647`, a T1 group.
  * The FRONTIER maximum is `R(C3 ≀ S4) = 1/5`.
* **Affine groups** `AGL/ASL(d,q)` for `q^d ∈ {9, 25, 49, 27, 81, 125}`, plus `ASL(2,3) ≀ {C2, C3, S3}`: 15 groups,
  all with `R ≤ 2/11`, the maximum at ASL(2,3). The 12 small enough for the classifier are all FRONTIER.
* **Primitive groups of degree < 4096 and transitive groups of degree ≤ 23**: see §3.5. No ratio exceeds 1;
  the maxima are 1/5 and 49/85.

### 3.5 Primitive and transitive groups (`logs/fam/prim_*.tsv`, `logs/fam/trans_*.tsv`)
Every group in both libraries was visited: all **24,558** primitive groups of degree 2 to 4095 and all **4,952**
transitive groups of degree 2 to 23. Coverage was checked per degree against `NrPrimitiveGroups` and
`NrTransitiveGroups` (`analysis/lib_counts.tsv`, `analysis/summarize_families.py`, `analysis/families_summary.txt`).
Each group falls into exactly one class:
* **T1_SKIP:** at most one nonabelian Sylow subgroup, so T1 proves it.
* **computed:** `k(G)` and every `k(P_p)` computed. The reduction classifier ran up to order 10⁵; above that the
  status is `NA`, but the ratio is still exact.
* **SKIP_NONSOLV:** nonsolvable of order > 10⁶, not computed. The almost simple ones are covered by the ctbllib
  screen in §3.4.
* **SKIP_ORDER:** order > 10⁹, not computed.

| library | groups | T1_SKIP | computed | SKIP_NONSOLV | SKIP_ORDER | ratio > 1 | max R (computed) |
|---|---|---|---|---|---|---|---|
| primitive, degree < 4096 | 24,558 | 11,705 | 699 (490 FRONTIER, 21 HALLEXT, 188 NA) | 1,696 | 10,458 | 0 | 1/5, `Prim(27,5) = 3^3:S4`, order 648 |
| transitive, degree ≤ 23 | 4,952 | 4,161 | 525 (443 FRONTIER, 53 HALLEXT, 29 NA) | 199 | 67 | 0 | 49/85 ≈ 0.576, `Trans(18,284)`, order 1296 |

Both maxima are FRONTIER groups without a Sylow tower. The transitive maximum equals the order-1296 FRONTIER ratio
`49/85` from §3.1. Primitive groups sit far below the SmallGroups extremes: their Sylow subgroups are large
compared with `k(G)`.

The first pass crashed on primitive groups that have no stored `Name` (rc = 1 in the first `.done` files). The
scripts now fall back to `?`. `gap/resume_prim.sh` restarted each stopped range at the group after its last written
row, appending to the same TSV, and every range finished with rc = 0. Each row is keyed by `Prim(d,i)`, so the
per-degree coverage check would catch a gap or a duplicate.

### 3.6 Navarro Problem 2.3 scan (side result; `gap/navarro_worker.g`, `logs/nav/`)
**Scope.** The scan covers every solvable, non-nilpotent SmallGroup of order `n ≤ 2000` such that:
* n is not a prime power;
* `p³ ∣ n` for some prime p, since otherwise every Sylow subgroup is abelian and 2.3 is automatic (see below);
* n is not 768, 1152, 1280, 1536, 1792 or 1920 (too many groups).

That is 375 jobs over 271,721 SmallGroups ids. All 375 finished with their `#END` marker (`analysis/summarize_navarro.py`).

**What was tested.** For each group G and each prime p with `P ∈ Syl_p(G)` nonabelian and `O_{p'}(G) = 1`, the
scan checked three inequalities. For solvable G, `O_{p'}(G) = 1` is equivalent to `O_q(G) = 1` for all q ≠ p, since
a minimal normal subgroup is a q-group. Abelian P is skipped because then 2.3 holds automatically:
`k(G) = Σ_y k_p(C_G(y)) ≤ l(G)·|P|`, where y runs over the p-regular classes.

| inequality | max ratio | at | violations |
|---|---|---|---|
| Problem 2.3: `k(G) ≤ l(G)·k(P)` | 17/26 ≈ 0.654 | SmallGroup(384,5616), p = 2 | 0 |
| Navarro's stronger remark: `k(G) ≤ l(G)·k_p(G)` | 17/18 ≈ 0.944 | SmallGroup(384,5616), p = 2 | 0 |
| Problem 2.4: `k(G) ≤ k(N_G(P)/P')·k(P')` | 8/9 ≈ 0.889 | SmallGroup(216,88), p = 3 | 0 |

There were **2,965 qualifying (G, p) pairs**: 1,116 at p = 2, 1,790 at p = 3, 50 at p = 5 and 9 at p = 7. Each
group qualifies for at most one prime: `O_{p'} = O_{q'} = 1` would force `F(G) = 1`.

**Without the hypothesis.** Dropping `O_{p'}(G) = 1` breaks `k(G) ≤ k_{p'}(G)·k(P)` in the §3.1 run. For example
`SmallGroup(1728,12057)` at p = 2 reaches 1.635; its abelian Sylow 3-subgroup is normal, so `O_{2'}(G) ≠ 1`. So the hypothesis is doing real work.
The stronger `k_p(G)` form survives in this range with ratio up to 0.944, which is the closest any tested
inequality came to failing.

## 4. Lean (Prong B)
`lean/Gallagher.lean` compiles against the existing `Kourovka2052` oleans with `lean/check.sh` (read-only). It has
zero `sorry` and its `#print axioms` output is `[propext, Classical.choice, Quot.sound]`.
* **Compiled:** Lemma S, Lemma G (Gallagher), `|G| = ∏|P_p|`, T1, T1' (`|G| < 216`), Theorem H, p-groups,
  Corollary H' (`kourovka_14_74_of_sylowTower`, in FC shape) and Theorem SUB (`kourovka_14_74_of_subgroup`).
* `statement_iff_fc` checks that the local `Kourovka1474Statement` is the FC statement verbatim (`Iff.rfl`).
* **Planned:** QUOT, DIRPROD, and the equality theorem. The solvable Hall reduction is SUB applied to a Hall
  subgroup, so it is blocked only on the existence of Hall subgroups, which is not in Mathlib.

Full design and v4.36.0 notes are in `LEAN_PLAN.md`.

## 5. What this does and does not establish
* **Established (proof):** T1, T1', H, H', SUB, QUOT, DIRPROD, M, E. Lean already covers T1, T1', H, H' and SUB.
* **Established (computation, GAP):**
  * 14.74 for every group of order ≤ 2000;
  * for every group with a ctbllib table;
  * for S_n and A_n with n ≤ 300;
  * for the tested wreath and affine families;
  * for every primitive group of degree < 4096 and transitive group of degree ≤ 23, except the skipped large ones.
* **Not established:**
  * the general conjecture, in particular the solvable case with every Sylow subgroup nonabelian and no normal Hall
    subgroup. The computed ratios there stay below `0.6`. This is evidence, not proof;
  * the primitive and transitive groups skipped by size: 12,154 primitive (1,696 nonsolvable of order > 10⁶, 10,458
    of order > 10⁹) and 266 transitive (199 and 67). Only their almost simple members are covered, by ctbllib;
  * the FRONTIER groups have numerical verification only, with no structural proof. The top 11 extremal groups were
    rechecked three ways (§3.2).
* A finite counterexample, if one exists, must have order > 2000 (Corollary M).

## 6. Reproduce
```bash
S=/root/.local/share/vps-scratch/maths-sprints/kourovka-14-74
$S/gap/run_smallgroups.sh 4                          # 64,587 groups, about 25 min with 4 parallel jobs
python3 $S/analysis/summarize_sg.py $S                # coverage + tables
echo "SPRINT:=\"$S\"; IDS:=[[1296,670],[1728,11813]]; OUT:=\"/dev/stdout\"; Read(\"$S/gap/verify_top.g\");" | $S/gap/gaprun.sh
echo "SPRINT:=\"$S\"; OUT:=\"$S/logs/fam/ctbllib.tsv\"; Read(\"$S/gap/fam_ctbllib.g\");" | $S/gap/gaprun.sh
echo "SPRINT:=\"$S\"; OUT:=\"$S/logs/fam/misc.tsv\"; Read(\"$S/gap/fam_misc.g\");" | $S/gap/gaprun.sh   # appends to OUT
python3 $S/analysis/symmetric.py
$S/gap/run_families.sh 3                             # primitive / transitive
$S/gap/resume_prim.sh 5                              # restarts any primitive range that stopped early
python3 $S/analysis/summarize_families.py $S        # coverage per degree, maxima
$S/gap/run_navarro.sh $S/logs/nav_jobs_all.txt 3     # Navarro 2.3 / 2.4
python3 $S/analysis/summarize_navarro.py $S
cd $S/lean && ./check.sh Gallagher.lean              # Lean, read-only against math-research oleans
```

## 7. Files
* `REPORT.md` (this file) and `LEAN_PLAN.md`.
* `gap/`:
  * `lib.g`: ratio, reduction rules, Sylow tower test;
  * `sg_worker.g`, `run_smallgroups.sh`;
  * `verify_top.g`;
  * `fam_lib.g`, `fam_ctbllib.g`, `fam_misc.g`, `fam_primitive.g`, `fam_transitive.g`, `run_families.sh`,
    `resume_prim.sh`;
  * `navarro_worker.g`, `run_navarro.sh`;
  * `gaprun.sh`.
* `analysis/`: `summarize_sg.py`, `sg_summary.txt`, `symmetric.py`, `symmetric_summary.txt`,
  `summarize_families.py`, `families_summary.txt`, `summarize_navarro.py`, `lib_counts.tsv` (library sizes per
  degree, for coverage checks).
* `logs/`:
  * `sg/` (one TSV row per group, 64,587 rows) and `sg_driver.log`;
  * `fam/` (`ctbllib.tsv`, `misc.tsv`, `prim_*.tsv`, `trans_*.tsv`; `attempt1/` holds the outputs of a superseded
    first attempt), `fam_driver.log`, `fam_resume.log`;
  * `nav/`, `nav_driver.log`, `nav_jobs_all.txt`;
  * `verify_top.tsv`.
* `lean/`: `Gallagher.lean`, `check.sh`, `compile.log`.
* `gaproot/pkg/SmallGrp-1.7.0` (full library) and `downloads/SmallGrp-1.7.0.tar.gz`.
