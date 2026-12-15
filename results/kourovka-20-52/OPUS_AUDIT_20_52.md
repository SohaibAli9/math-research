# Referee report: the claimed exclusion of m = 16384 in Kourovka 20.52

Referee: fresh-context review agent (Claude Opus 5.5), 15 December 2026.
I am an AI referee, not a human expert, and this is not a formal proof.

Brief: try to break the exclusion of $|G|-k(G)=2^{18}=262144$ for groups
of odd order. Then check the statement, the solvability appendix,
minimality, and the POWERS.md cases $j=34$ and $j=64$.

Material read: SCREENING.md, README.md, PROOF.md (all 628 lines),
SOLVABILITY.md, LOW.md, P_GROUPS.md, POWERS.md (the matching
construction and the $j=34,64$ section), AUDIT.md (opening sections),
verification/verify.py, replay.py, compare.py, solvability.py,
low_multipliers.py, extensions.json. I also read the live Kourovka
entry (arXiv:1401.0300v51) and the current FormalConjectures file
`FormalConjectures/Kourovka/20_52.lean`.

New files: this report and
[verification/opus_audit_20_52.py](verification/opus_audit_20_52.py).
No existing file was edited and no git write command was run. All
computation ran single-threaded with peak memory below 300 MB.

## Verdict: PASS WITH MINOR NOTES

I could not break the exclusion. I re-derived every inequality and
class-count formula in PROOF.md Sections 1 to 3 by hand. Each one is
correct and uses no hypothesis beyond those stated. My own sieve was
written from the Section 4 specification and imports none of the
authors' code. It reproduces 30,037 orders, then 1,727, then the same 8
residual orders. It also gives the same first exclusion reason as
compare.py for all 30,037 orders (identical SHA256). I checked each of the
eight residual arguments in Sections 5 and 6 line by line, and every
number in them. Two residual orders have complements in the Small Groups
library. There a complete GAP enumeration lists every class number near
the target, and the target never occurs. SOLVABILITY.md is a valid
substitute for the odd-order theorem. Minimality holds. The POWERS.md
witnesses for $j=34$ and $j=64$ check out in GAP. The nine notes in
Section 8 concern presentation, citation currency and scope. None
affects correctness.

## 1. Statement and prior art

**Kourovka.** The live entry is arXiv:1401.0300v51 (30 November 2026),
problem 20.52 (D. MacHale): "Is it true that for every integer $m>0$
there exists a finite non-abelian group $G(m)$ of odd order such that
$|G(m)|-k(G(m))=16m$?" Version 51 carries a "Comment of 2026" crediting
M. Martí Salvador (preprint, Palomar 2026-11-27-000085) with existence
for every odd $m$ and for every $m$ in which 2 occurs to an odd power.
The problem remains open there.

**Lean.** The current `kourovka_20_52` states, under
`@[category research open]`,

```lean
∀ m > 0, ∃ (G : Type) (_ : Group G), Finite G ∧ (∃ a b : G, a * b ≠ b * a) ∧
  Odd (Nat.card G) ∧ Nat.card G = Nat.card (ConjClasses G) + 16 * m
```

**Does the exclusion refute 20.52 verbatim?** Yes. At $m=16384$ both
versions demand an odd-order group with $|G|-k(G)=262144$. PROOF.md
excludes every odd-order group with this difference, abelian or not.
Abelian groups have difference 0, so the noncommutativity clause plays
no role. Quantifying over `Type` loses nothing, since every finite group
has an isomorphic copy there. The answer is therefore "no", though only
on paper: no Lean proof is claimed or supplied.

**Consistency with partial results.** $v_2(16384)=14$ is even and
nonzero, so the Martí Salvador comment does not reach it. The Lean
variant `two_pow_three_pow` (marked solved) covers differences
$16\cdot2^{3^r-1}$, that is $j\in\{0,2,8,26,80,\dots\}$, which skips 14.
SCREENING.md summarizes Ferudun (27 October 2026) as reporting every
valuation up to 120 except 14, 34 and 64, and as excluding some families
at 14. None of these sources claims a group at $j=14$, and nothing in
them contradicts the claim.

## 2. Sections 1 to 3: every inequality and formula re-derived

I wrote out each derivation myself before comparing it with the text.

* **Burnside congruences.** Nontrivial irreducible characters come in
  conjugate pairs of odd degree $b$. Each pair contributes
  $2(b^2-1)\equiv0\bmod16$, and also $\equiv0\bmod 48$ when $3\nmid t$.
  The inversion trace argument for "only the trivial character is real"
  and the degree divisibility proof are both correct. Hence $3\mid n$
  (since $3\nmid2^{18}$) and $\gcd(n,k)=\gcd(n,2^{18})=1$.
* **Central-factor exclusion.** $zx\sim x$ forces $z\in G'$, so $Z_0$
  acts freely on the classes. Then $|Z_0|$ divides both $k$ and $n$, so
  $Z_0=1$. Every later use checks $Z_0\cap G'=1$ explicitly, by
  projecting onto an abelian quotient (5.4, 5.5, 6.1). Centres inside
  $G'$, as in the Heisenberg group, are never excluded.
* **Bound (1) and the range.** $|Z|\le t/p^2$ and noncentral classes of
  size at least $p$ give $a\le t(p^2+p-1)/p^3$. With $p=3$, $k\le11n/27$
  gives $n\le27D/16=442368$. The orders run from 262149 to 442365 with
  $n\equiv3\bmod 6$: 30,037 of them. The boundary $442368$ is even.
* **Monotonicity of $c(X)$.** The quotient case follows by projection.
  In the subgroup chain, both steps use
  $[C_X(x):C_Y(x)]\le[X:Y]$, and the middle equality counts commuting
  pairs in $X\times Y$ two ways. Correct, and it extends to sections.
* **Arrow lemma.** The Frobenius section $V\rtimes C_p$ has class number
  $p+(q^i-1)/p$, and condition (2) is exactly
  $c(V\rtimes C_p)\ge a/t$. The induction through a minimal normal
  subgroup is correct for solvable $X$. So are the incoming-arrow
  argument through the Frattini quotient and the fact that the kernel of
  $\operatorname{Aut}(Q)\to\operatorname{GL}(Q/\Phi(Q))$ is a $q$-group.
  See notes 2 and 3 for wording.
* **Isolated primes.** No outgoing arrow makes $P$ normal. No incoming
  arrow makes an abelian $P$ central, hence a direct factor, which is
  excluded. So $P$ is nonabelian, which needs $b\ge3$ and
  $k\le B(n,p)$. Correct.
* **(3) and (4).** The Euclidean-algorithm bijection on commuting lifts
  is valid without splitting. The lift count $|C_Y(y)|$ or 0 is right
  (some lift of $w$ centralizes $y$ exactly when $w$ fixes the
  $Y$-class of $y$), and $J_2$ counts the generating pairs.
  In (4), $f\equiv b\bmod r$ holds by orbits and $f$ is odd by inversion.
* **Coprime fixed classes.** For a cyclic group of order prime to
  $|Y|$, fixed classes correspond to classes of $C_Y(A)$ (Glauberman's
  lemma in the cyclic case, with no solvability needed), and
  $|C_Y(g)|\equiv|Y|\bmod r$. This justifies the refinement in
  $L(h,d,c)$.
* **(5) to (8).** In (5), Schur-Zassenhaus conjugacy is used only inside
  $P\rtimes\langle u\rangle$, where the complement is cyclic. The
  decomposition of $Pu$ and the count $|P|/|C_P(u)|$ are right. I
  derived (6) by splitting the pairs into those inside $K$ and those
  generating the prime-order image. For (7) and (8),
  $C_P(u,v)=\prod C_{P_i}(u,v)$ and each factor is $P_i$ or trivial.
  The constraints $d\mid\gcd(|H|,x-1)$, $d,e\mid z\mid\gcd(|H|,de)$ and
  $A/C\cong C_{z/d}$ are correct.
* **Section 3.3.** For odd $|L|>1$, the identity
  $\sum(1-1/s_i)=2-2/|L|$ forces exactly two orbits with full
  stabilizers, hence two common eigenlines. Frobenius either fixes them
  (giving (8) with $x=y=p$) or swaps them (giving (7) through
  $\mathbb F_{p^2}^\times$, where both eigencharacters have the same
  kernel). Scalar actions give (7). Cyclic $P$ of order $p$ or $p^2$
  gives (7), since the $p'$-part of $(\mathbb Z/p^2)^\times$ reduces
  isomorphically to $\mathbb F_p^\times$. So (7) and (8) are exhaustive.

## 3. Section 4: the sieve, re-implemented independently

`opus_audit_20_52.py` implements $V$, $L$, $S$ and the main loop from
the prose of Section 4 alone, using only the Python standard library.
Arrows are drawn with $q^{\operatorname{ord}_p(q)}$, which is
equivalent to (2) (note 3).

| Check | Result |
|---|---|
| Orders in range | 30,037 |
| After the isolated-prime test | 1,727 |
| Survivors | 263169, 263655, 264627, 266625, 268119, 269325, 273375, 299475 |
| Per-order first reason, hashed as compare.py does | `2d50e080...65164eb`, identical |
| Variant: intersect $S(t,p)$ over every forced small Sylow prime in $V(t)$ | same 8 survivors |
| Variant: drop the coprime refinement in $L$ (weaker) | 10 survivors: the 8 plus 262521 and 266511 |

No order slipped through. The identical digest means the two
implementations agree on every order, not just on the totals.

The weaker variant shows the coprime refinement doing real work, so I
hand-checked both extra orders. At $262521=3^4\cdot7\cdot463$
($k=377$), the single extra row needs $k(H)=135$ for the complement
$H$ of order 567. That requires a $C_7$ quotient of $H$ to fix 19 of
the 33 classes of a normal subgroup of order 81, so to act on it
nontrivially. This is impossible, since the only divisor $u$ of 81 with
$u\equiv81\bmod7$ is 81 itself. The forced trivial action gives
$k(H)\in\{119,231\}$, never 135. At
$266511=3\cdot7^4\cdot37$ ($k=4367$), the rows need a coprime $C_3$
action on a group of order $7^4$ with $f\in\{227,153,79,5\}$ fixed
classes. Since $f=k(C_A(g))$ is the class number of a 7-group, it must
be $\equiv1$ or $7\bmod16$, and none of the four is. The refinement
is applied correctly in both places.

**Soundness against actual groups (GAP 4.14.0, SmallGrp 1.5.4).** I ran
all 3,159 groups of the 1,000 odd orders up to 1999, and no test
failed. Each class number lies in $V(t)$ and satisfies Burnside's
congruences. There were 13,612 tests $k\in L(t,d,c)$, one for each
distinct pair $(d,c)$ coming from a cyclic quotient of a group, and
3,766 tests $k\in S(t,p)$, one for every normal Sylow subgroup of order
at most $p^2$. The arrow lemma was
tested in both directions: 1,019 nonnormal Sylow subgroups (each has an
outgoing arrow at $a=k$) and 1,067 abelian noncentral normal Sylow
subgroups (each has an incoming arrow).

Caveat: my sieve shares the specification with verify.py and replay.py.
The digest match proves faithful implementation, not soundness of the
specification. Soundness rests on the derivations in Section 2 of this
report, on the GAP tests above (which stop at order 1999) and on the two
complete enumerations below.

## 4. The eight residual orders

I recomputed the candidate rows quoted in PROOF.md: exactly the seven
(8)-rows of 5.1, the single (8)-rows for 263655 and 269325, and the
single (7)-row $(3,191,165)$ for 266625. All match.

**263169 $=3^6\,19^2$, $k=1025$ (5.1).** Rows 1 to 3 fail (9) on
$H/B$. With $b=17$ only $f=17$ is possible, giving $g=7$ and
$3\nmid10$. With $b=33$, $f=15$ gives $g=27>f$, and $f=33$ gives
$g=25$ with $3\nmid8$. Rows 4 and 5 need $(3\cdot41-a)/8=5$ or $3$
fixed classes. But $A/C\cong C_9$ is central in the abelian $H/C$, so
its nine inflated linear characters are invariant, and Brauer's
permutation lemma then forces at least nine fixed classes. Row 6 fails
(9) on $A/C$, since $f\in\{9,27\}$ gives $g=7$ or 5 with the wrong
residue mod 3. In row 7 the only solution is $(f,g)=(9,9)$, so
$(\sigma-1)C$ has order 3 and is fixed pointwise. Then $(\sigma-1)^2=0$
and $\sigma^3=1+3(\sigma-1)=1$ on $C$, forcing $f=27$. Correct.

*Independent enumeration.* The Sylow 19-subgroup is normal for every
group of this order ($\operatorname{ord}_{19}3=18>6$), so
$G=P\rtimes H$ with $|H|=729$. By Section 3.3, $k(G)$ is given by (7)
with $x=361$ or by (8) with $x=y=19$, using kernels of surjections of
$H$ onto $C_1,C_3,C_9$. Every such kernel pair is realized by an
actual action, since $9\mid18$ and $9\mid342$. So enumerating all 504
groups of order 729 gives every class number of a group of order
263169. The ones up to 1200 are

273, 305, 321, 353, 369, 417, 449, 465, 497, 513, 545, 561, 577, 609,
625, 657, 705, 721, 737, 753, 769, 785, 801, 817, 833, 849, 865, 881,
897, 913, 945, 977, 1009, 1041, 1057, 1073, 1089, 1105, 1137, 1185.

1025 is absent. The neighbours 1009 and 1041 are $1025\mp16$. All 194
actual (8)-tuples with partial sum at most 1200, and all 53
(7)-tuples, lie inside the sieve's superset.

**263655 $=3^5\,5\,7\,31$, $k=1511$ (5.2).** Neither 7 nor 31 has an
outgoing arrow even at $a=0$, so $C_{217}$ is normal. The single row
$(d,e,z;w,a,b,c)=(3,3,9;31,85,21,55)$ gives $|C|=135$, and order 135
has no arrows at $a=0$, so $C$ is nilpotent. Its central Sylow
5-subgroup is centralized by $B$, since $3\nmid4$, which gives at least
5 fixed classes. But (4) gives $(63-55)/8=1$. Correct.
*Enumeration:* running (8) over all 69 groups of order 1215 gives these
values up to 1700:

407, 423, 439, 455, 487, 503, 519, 535, 567, 583, 615, 647, 663, 679,
695, 759, 855, 887, 903, 919, 935, 967, 999, 1047, 1095, 1111, 1127,
1207, 1239, 1287, 1463, 1479, 1575, 1639, 1687.

These are all the class numbers up to 1700 of groups of order 263655,
since every kernel pair with $d\mid6$ and $e\mid30$ is realized.
1511 is absent (the nearest are 1479 and 1575). All values lie in
$S(n,7)\cap S(n,31)$.

**269325 $=3^4\,5^2\,7\,19$, $k=7181$ (5.2).** In the row
$(3,3,9;233,99,675,225)$, $B$ and $C$ are abelian. $AB=H$ because
$|A||B|/|C|=2025$, so $g\in A\setminus C$ generates $H/B$. Then
$C_C(g)\le C_B(g)$, yet (4) gives $|C_C(g)|=(297-225)/8=9$ and
$|C_B(g)|=(699-675)/8=3$. Correct.

**266625 $=3^3\,5^3\,79$, $k=4481$ (5.3).** $S\trianglelefteq H$ (no
$5\to3$ at order 3375). The 3-part of $|\operatorname{GL}_3(5)|$ is 3,
and the fixed order must be 5, since among 1, 5, 25 only
$5\equiv125\bmod3$. Formula (6) then gives
$k(H)\in\{127,207,415,495\}$, and trivial action gives
$\{319,783,1375,3375\}$. None is 191. Correct. *Strengthening:* the
argument does not even need the sieve's row. With $d=3$ in (7),
$k(H)\equiv4481\equiv9\bmod26$, and none of the eight values is
$\equiv9\bmod26$. With $d=1$, $79\nmid4481$.

**268119 $=3^2\,31^3$, $k=5975$ (5.4).** $H$ acts faithfully; any
kernel would be central and disjoint from $G'\le P$. Every proper
$C_P(U)$ is abelian. Since $9k\equiv21\bmod31$, the other terms of (5)
must be $\equiv21$ or $22$. The possible residues are
$\{0,8,10,18\}$ for $C_9$ and $\{0,1,2,8,10,16,17,18,24,25\}$ for
$C_3^2$, and neither contains 21 or 22. Correct. (The case
$(a,b)=(1,0)$ for $C_9$ cannot occur, but including it is harmless.)

**299475 $=3^2\,5^2\,11^3$, $k=37331$ (5.5).** $B(n,11)=29475$
exactly, so $P$ is abelian. There is no arrow $3\to11$, since
$37331\cdot1089=40{,}653{,}459>299475\cdot129=38{,}632{,}275$. So $T$
is trivial on $P$. The kernel of $T$ on $S$ has order at least 3, is
central, and is disjoint from $G'\le PS$. Correct (see note 5 for
cyclic $S$).

**264627 $=3^7\,11^2$, $k=2483$ (6.1).** If $S$ is normal, $T$ acts
nontrivially (otherwise $S$ is a central factor), its image has order 3,
and it fixes only the identity, since $11\not\equiv1\bmod3$.
So $k=k(T)+40b$ with $b/3\le k(T)\le3b$, which gives $58\le b\le61$.
None of these is $\equiv729\equiv9\bmod16$. If $S$ is not normal: a
normal $C_{11}$ is central, which forces $T\trianglelefteq G$ and a
central factor off $G'$. So $O_{11}=1$, and $S$ embeds in
$\operatorname{GL}_7(3)$, whose 11-part is $121$ (from $3^5-1=2\cdot121$
only). The Sylow subgroup there contains an element of order 121, so it
is cyclic. Every 11-section is then cyclic, so $T$ is normal and the
action of $C_{121}$ is faithful. The order-11 subgroup fixes exactly
9 points, since 9 is the only proper divisor of $3^7$ congruent to it
mod 11. Then
$121k\le2187+14640\cdot9=133947<300443=121\cdot2483$. Correct.

**273375 $=3^7\,5^3$, $k=11231$ (6.2).** I checked all four branches.
(i) $S$ normal: trivial action fails, since neither 29 nor 125 divides
$k$. Abelian $S$ makes the (6) value divisible by 5. Nonabelian $S$
gives $16767$ for abelian $T$ and at most $10287$ otherwise.
(ii) $S$ not normal: the centralizer observation gives $|B|=25$, since
the 5-part of $|\operatorname{GL}_7(3)|$ is 5.
(iii) $T$ normal: the fixed order is 27, and
$5k(T)+(k(S)-5)f\not\equiv1\bmod5$ for $k(S)\in\{29,125\}$,
$f\in\{11,27\}$.
(iv) $T$ not normal: $U=O_3(TB)$ has order $3^6$, $N=U\times B$, and
$G/N\cong C_{15}$. Then (3) gives
$15k\le18225+5832+5400+1728=31185<168465$. Correct.

The centralizer observation (Hall-Higman 1.2.3) is proved correctly. In
both two-prime orders, every inference that a subgroup is normal or
characteristic holds.

## 5. SOLVABILITY.md

The argument is valid and avoids the odd-order theorem.

* The class-size lemma (Burnside) is proved correctly, including the
  $-1/p$ integrality step and the norm argument. It forces at least
  three prime divisors and class sizes $\ge\max(15,q)$, hence (1).
* The transfer argument is correct: for abelian $P$ with
  $N_S(P)=C_S(P)$, fusion is trivial and the transfer restricts to
  $g\mapsto g^{[S:P]}$. Condition (2) follows: $d\equiv1\bmod p$ by
  Sylow, $d\ge q$ by the faithful action on the Sylow subgroups, and the
  $\gcd$ condition by the Frattini remark.
* My independent code finds the same 101 candidate orders $r$ and the
  same five pairs. The four pairs with $p=n/r$ prime have fixed-order
  lists $\{5\},\varnothing,\{25,99\},\{1\}$. The bound
  $pk\le r+99(p^2-1)$ fails in all four, for example
  $981229>349245$ at $(4725,59)$.
* $(4725,57)$: the Sylow 19 count is 1 or 14175. In the latter case
  there are at most $18+1+4724=4743<7181$ classes. In the former,
  $k\le9\cdot315=2835<7181$.

Only subgroups and sections of $G$ are visited afterwards, and complement
conjugacy is needed only for cyclic complements, so solvability of $G$
suffices for PROOF.md. See note 6 for one sentence that should change.

## 6. Minimality, Section 7.1 and the POWERS.md spot checks

* **$j=0,\dots,13$.** $x=1+6\cdot2^j$ factors as 7, 13, $5^2$, $7^2$,
  97, 193, 769, $7\cdot439$, 12289, $7\cdot3511$ and
  $13\cdot19\cdot199$, and each prime power is $\equiv1\bmod3$. The
  cases $j=6,8,10$ (where $x=385,1537,6145$ fail this test) use the
  three special groups,
  with $(|G|,k)=(1161,137)$, $(4221,125)$ and $(16605,221)$. All
  differences are exact. A direct product with $C_d$ multiplies the
  difference by $d$, so every $m<16384$ occurs, and 16384 is the
  least missing multiplier.
* **Section 7.1 table.** $X_1=98305=5\cdot19661$ and
  $X_3=32769=3^2\cdot11\cdot331$ at $j=14$, and similarly at 34 and 64.
  Each listed prime is $\equiv2\bmod3$ to the first power. Correct.
* **POWERS $j=34,64$.** I re-derived the fiber-product formula (1): each
  factor contributes $n_rt_r$ or $n_rf_r$ commuting lifts. GAP confirms
  the profiles of SmallGroup(2187,7537), $(123,121,41,51)$, and of
  SmallGroup(2187,2261), $(75,73,121,51)$. It also confirms
  SmallGroup(243,28) ($k=19$, an index-3 kernel with 33 classes) and the
  Eisenstein factor $\mathbb Z[\omega]/(9)$, realized as the affine group
  $(\mathbb Z/9)^2\rtimes C_3$. I built the matched groups of order $3^{11}$ in GAP;
  their class numbers are exactly $(779,873)$ and $(3371,1545)$. The
  final orders 275330193309 and 296008458030293579577 give differences
  $2^{38}$ and $2^{68}$.
* **LOW.md.** All 27 certificates give deficiency $2^{18}r$, and GAP
  confirms the 8 base profiles they use in the named SmallGroups.

Outside my audit: the other even exponents from 16 to 626 (I only ran
all_powers.py, which passes) and the asymptotic argument for
$j\ge627$ (LARGE.md, CHAIN.md, SKEW.md). Neither bears on the
disproof.

## 7. Attacks attempted

None succeeded.

1. **A missed order.** I checked the range endpoints, parity and the
   strict inequality at $n=442368$. My sieve and compare.py give
   identical per-order reasons for all 30,037 orders.
2. **Nonsplit extensions.** (3) and (4) need no splitting, and (5) to
   (8) concern normal Hall subgroups, which always split.
3. **Nonabelian normal Sylow subgroups of order $p^3$ or more.** $S(t,p)$
   is used only for exponent at most 2. Larger Sylow subgroups never
   exclude an order, which is why 268119 and 299475 are residual.
4. **Central subgroups inside $G'$.** These are never excluded (Section 2
   above).
5. **Nonfaithful or composite cyclic actions.** These are handled by the
   kernels $A,B,C$ and by the recursion over every prime $r\mid d$ in $L$.
6. **The arrow condition at higher $i$, or a section other than
   $V\rtimes C_p$.** Only $i=\operatorname{ord}_p(q)$ occurs, and the
   section's class number is forced.
7. **A nonabelian action on $\mathbb F_p^2$.** Ruled out by Section 3.3.
8. **The coprime refinement used where it does not apply.** Its
   condition $r\nmid t$ is checked. Dropping it lets only two extra
   orders through, and both are correctly excluded (Section 3 above).
9. **The sieve sets failing on real groups.** No failure in 3,159 groups
   and 22,623 membership and arrow tests.
10. **The structural reductions at the residual orders.** At 263169 and
    263655 the complete enumerations agree with the hand arguments.
11. **Arithmetic in the residual arguments.** Every number in Sections 5
    and 6 was recomputed, including the GL $r$-parts, the
    divisor-congruence fixed orders and all bounds.
12. **Hidden use of Feit-Thompson.** SOLVABILITY.md removes it, and the
    only Schur-Zassenhaus conjugacy used has a cyclic complement.
13. **The statement itself.** It is quantified exactly as in Kourovka
    and in Lean (Section 1).

## 8. Minor notes

None of these affects correctness.

1. **Citation currency.** SCREENING.md, PROOF.md and README.md cite
   Kourovka v50. v51 (30 November 2026) is current and carries MacHale's
   2026 comment crediting M. Martí Salvador with odd $m$ and odd
   valuations. The repository credits the same result through Palomar
   2026-11-27-000085, but should cite v51 and name the author.
2. **Statement of the Lemma.** It should say that $X$ has order dividing
   $t$, that every section of $X$ has commuting probability at least
   $a/t$, and that arrows are drawn for the fixed pair $(t,a)$ throughout
   the induction. The proof uses exactly this, since sections of $X/A$
   are sections of $X$.
3. **The index $i$ in (2).** (2) quantifies over every $i\ge1$, but only
   $i=\operatorname{ord}_p(q)$ is realizable (the dimension of a
   nontrivial irreducible $\mathbb F_qC_p$-module), and that $i$ is the
   most permissive. The arrow sets coincide, and a sentence would say so.
4. **Section 5.3.** The factor 9 in $5k(T)+9(k(S)-5)/3$ is $k(K)$ for
   the abelian kernel of order 9, and the text should say so. The mod
   26 observation in Section 4 above makes this order independent of
   the $L$ sets.
5. **Section 5.5.** When $S\cong C_{25}$, the group $\operatorname{Aut}(S)$
   has order 20 and $T$ acts trivially. The text cites only
   $\operatorname{GL}_2(5)$, although the Frattini remark covers the
   cyclic case.
6. **SOLVABILITY.md.** Without Feit-Thompson the arrow lemma is proved
   only for solvable groups. The sets $V(t)$ should then be described as
   supersets of class numbers of solvable groups of order $t$, not of
   arbitrary groups as PROOF.md Section 4 says. Nothing else changes.
7. **Independence of the computations.** Three implementations
   (verify.py, replay.py and mine) follow one specification. Their
   agreement shows correct implementation, not a sound specification.
   Actual-group checks reach only orders up to 1999 and the two
   enumerations at 263169 and 263655. The written derivations carry the
   rest, and I found them correct.
8. **Scope of POWERS.md.** Its Theorem ("if and only if $j\ne14$")
   depends on the large tables and on LARGE.md, CHAIN.md and SKEW.md
   for $j\ge627$. I audited only $j=34,64$. The answer to 20.52 needs
   only the exclusion.
9. **AUDIT.md.** It states that a fresh-context review is outstanding.
   This report is one, but by an AI agent. A human referee or a formal
   proof would still add assurance.

## 9. Reproduction

From this directory:

```
python3 -B verification/opus_audit_20_52.py
python3 -B verification/opus_audit_20_52.py --variants \
    --gap "bash /root/data/math-research/kourovka-20-52/gap-extra.sh"
```

The first command needs no GAP. It prints 18 PASS lines in about 31
seconds (126 MB). The second runs GAP through a local wrapper (GAP 4.14.0, SmallGrp 1.5.4, memory
capped at 450 MB). Its final run printed the 24 PASS lines summarized
above and ended with

```
ALL 24 CHECKS PASSED
626.17 s, 280576 KB
EXIT 0
```

that is, 626 seconds on one thread with peak resident memory of about
280 MB.
