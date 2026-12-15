# Erdős Problem 137 for k = 3: no product of three consecutive integers is powerful (conditional on two EMW theorems)

Sprint record, 15 Dec 2026. Directory: `/root/.local/share/vps-scratch/maths-sprints/erdos-137-k3/`.

**Status line (read this first).**

* **The computation is complete.** The search to $N b^3 \le 2^{132}$ finished all 1415 jobs, and every check in `python3 verify.py all` passes (`logs/verify-all.log`).
* **Theorem B is established.** It does not depend on EMW. It rests on the lemmas of Sections 6 and 7 and on the correctness of our program.
* **Theorem A, the case $k = 3$ of Erdős 137, holds conditionally on EMW Theorems 1.1 and 15.3.** EMW is an unrefereed preprint.
* **The deduction is kernel-checked in Lean.** `lean/Erdos137K3.lean` proves that EMW 1.1, EMW 15.3 and Theorem B together imply $k = 3$. It has no `sorry` and uses only the standard axioms. See `LEAN_PLAN.md`.

## 0. Summary

**Theorem A (conditional).** Assume Theorems I:main (1.1) and A:progression (15.3) of the EMW preprint (Section 2). Then for every integer $N \ge 2$ the product $(N-1)N(N+1)$ is not powerful. In the notation of Formal Conjectures,
$$\forall n \in \mathbb N,\quad \neg\,\mathrm{Powerful}\Big(\prod_{x \in (n,\,n+3]} x\Big).$$

**Theorem B (computational, no EMW input).** Let $N \ge 3$ be odd and powerful, and let $b$ be the product of the primes dividing $N$ to an odd power. If $N b^3 \le 2^{132}$, then $(N-1)N(N+1)$ is not powerful. Since $b^3 \le N$ for powerful $N$, this covers in particular every odd $N \le 2^{66} \approx 7.4 \cdot 10^{19}$.

Theorem A follows from Theorem B and the two EMW theorems:

* even $N$: EMW Theorem 1.1 with step $d = 1$ (Lemma 3.2);
* odd $N$: EMW Theorem 15.3 with $D = 1$ gives $N b^3 < 2^{131.28}$ (Proposition 4.1), and Theorem B covers that range.

Theorem B rests on a reduction to an enumeration of pairs of ideal lattices in imaginary quadratic orders. It is the EMW Section 16 method, adapted to three sub-cases forced by the prime 2 (Sections 5 to 7). We ran the enumeration with exact, overflow-checked integer arithmetic and certified every surviving candidate individually (Sections 8 and 9).

What is **not** claimed:

* An unconditional proof. EMW is an unrefereed preprint (OpenAI, 14 Dec 2026), and none of its analytic part is formalized.
* The full `erdos_137` (all $k \ge 3$). This document settles only $k = 3$, conditionally.
* A Lean proof of Theorem B or of the EMW theorems. The Lean file checks only the deduction from these three hypotheses to $k = 3$; see `LEAN_PLAN.md`.

## 1. Notation and conventions

A positive integer is *powerful* if every prime divisor occurs to exponent at least 2; $1$ is powerful. This agrees with Formal Conjectures, where `Nat.Powerful := (2).Full` and `Nat.Full k n := ∀ p ∈ n.primeFactors, p ^ k ∣ n`. (FC also counts $0$ as powerful, but the products below are at least $6$.)

Other notation:

* $v_p$ is the $p$-adic valuation.
* $\mathrm{odd}(m) = m / 2^{v_2(m)}$.
* $P(m) = \prod_{p \,\|\, m} p$ is the product of the simple prime factors, as in EMW.
* $N(\cdot)$ and $\mathrm{Tr}(\cdot)$ are the norm and trace from an imaginary quadratic field to $\mathbb Q$. Context distinguishes the norm $N(u)$ from the integer $N$.
* For an odd powerful $N$, $b = b(N)$ denotes the product of the primes with odd exponent in $N$.

## 2. The EMW inputs, stated exactly

Source: the TeX file of the EMW preprint from `github.com/openai/math`, saved as `refs/EMW.tex` (sha256 `a6ae72988f22b0873eb662d173e20f0e939a14cfc46873d2794f2cd01e0a2a9a`). Labels are the TeX labels. The theorem numbers 1.1 and 15.3 are the ones the compiled preprint uses for these labels.

**EMW Theorem 1.1** (`I:main`, line 238). *Let $n > d > 0$ be integers. If $n-d, n, n+d$ are powerful, then $d \ge 3$.*

**EMW Definition** (Definition 15.2, `def:weight`, line 12985). For a positive integer $j$:
$$T(j) = \prod_{p^3 \mid j} p, \qquad E_+(j) = \prod_{p^m \| j,\ m \ge 4} p^{m-3}, \qquad W_*(j) = j\,T(j)^{3.09} E_+(j)^{1.801}.$$
For $p^m \,\|\, j$ the exponent of $p$ in $W_*(j)/j$ is $0$ if $m \le 2$ and $3.09 + 1.801(m-3)$ if $m \ge 3$.

**EMW Theorem 15.3** (`A:progression`, line 13015). *For coprime integers $N > D > 0$ and either quadratic interval,*
$$A \log N + A_0 \log\frac{W_*(N)}{N} < C_2(N,D) + Y \log P(N) + \frac R2 \log P(N^2 - D^2) + \frac{5R}{6}\log D.$$

We use only the interval $b = \sqrt 3$. There (equation `A:constants`):

* $R = 8b/3 - 1/b = 7/\sqrt3$;
* $Y = 2 - 2/b$;
* $A = Y - R/6 = 2 - 19/(6\sqrt 3)$, and $A_0 = A|_{b=\sqrt3}$, so $A = A_0$.

We use only one entry of the table for $C_2$: **$D$ odd and $v_2(N) = 0$, row $b = \sqrt3$: $C_2 = 15.625$.**

Two facts about this input:

* EMW itself uses this column. It deduces Theorem 1.2(ii), $P(N)P(N^2-1) > N^\chi/2345$ for every $N \ge 2$, from Theorem 15.3 (Section `app:deductions`, row $b = b_*$, constant $16.35881$). The odd-centre, $D = 1$ case is therefore within the stated scope of the theorem and is exercised by EMW's own deductions.
* EMW's steps 1 and 2 used other columns. Step 1 ($d = 1$, $4 \mid n$) uses $v_2(N) \ge 2$, constant at most $13.3491$, giving $2^{112.15}$. Step 2 ($d = 2$, $n$ odd, so $D = 2$) uses the even-$D$ column $12.823642 + \frac{5R}{6}\log 2$, giving $2^{127.35}$. Our case uses the largest constant in the $\sqrt3$ row, $15.625$, and hence a larger range. See Remark 4.2.

## 3. Elementary reductions

**Lemma 3.1.** Let $N \ge 2$.

1. If $N$ is even, then $(N-1)N(N+1)$ is powerful if and only if $N-1$, $N$ and $N+1$ are all powerful.
2. If $N$ is odd, then $(N-1)N(N+1)$ is powerful if and only if $N$, $\mathrm{odd}(N-1)$ and $\mathrm{odd}(N+1)$ are all powerful. In that case $N^2 - 1$ is powerful.

*Proof.* We have $\gcd(N, N\pm1) = 1$ and $\gcd(N-1, N+1) \mid 2$. Hence an odd prime divides at most one of the three factors, and its exponent in the product equals its exponent in that factor.

1. For even $N$ the three factors are pairwise coprime, and the same holds for $p = 2$.
2. For odd $N$, the prime 2 divides only $N-1$ and $N+1$. Their exponents of 2 are $1$ and at least $2$ in some order (one of $N\pm1$ is $2 \bmod 4$), so $v_2((N-1)(N+1)) \ge 3$, and $p = 2$ never obstructs. The odd primes give the stated conditions. For the last claim, $v_2(N^2-1) \ge 3$ and every odd prime factor of $N^2-1$ divides exactly one of $N\pm1$ to exponent at least 2. $\square$

**Lemma 3.2 (even $N$; uses EMW Theorem 1.1).** If $N \ge 2$ is even, $(N-1)N(N+1)$ is not powerful.

*Proof.* By Lemma 3.1, $N-1, N, N+1$ would be powerful. With $n = N$ and $d = 1$ we have $n > d > 0$, and EMW Theorem 1.1 gives $d \ge 3$, a contradiction. $\square$

**Lemma 3.3 (shape of odd powerful numbers).** An odd integer $N \ge 1$ is powerful if and only if $N = b h^2$ with $b$ odd and squarefree, $h$ odd and $b \mid h$. In that case $b = b(N)$ and $b^3 \mid N$.

*Proof.* Write $N = b h^2$ with $b$ the squarefree part; then $b$ is the product of the primes of odd exponent. For $p \mid b$ we have $v_p(N) = 1 + 2v_p(h)$, which is at least $3$ if and only if $p \mid h$. Primes not dividing $b$ have even exponent, which is $0$ or at least $2$. $\square$

**Lemma 3.4 (the 2-adic table).** Let $N = b h^2$ be odd, with $b$ odd squarefree and $h$ odd. Then $h^2 \equiv 1 \pmod 8$, so $N \equiv b \pmod 8$ and:

| $b \bmod 8$ | $v_2(N+1)$ | $v_2(N-1)$ |
|---|---|---|
| 1, 5 | $= 1$ | $\ge 2$ |
| 3 | $= 2$ | $= 1$ |
| 7 | $\ge 3$ | $= 1$ |

**Definition 3.5 (the three pair types).** Let $N \ge 3$ be odd and powerful with $b = b(N)$. We say $N$ is

* an **S1 pair** if $b \equiv 1 \pmod 4$ and $M = (N+1)/2$ is powerful; here $M$ is odd.
* an **S2a pair** if $b \equiv 3 \pmod 4$ and $M = (N+1)/4$ is powerful; here $M$ may be even.
* an **S2b pair** if $b \equiv 7 \pmod 8$, $v_2(N+1) = 3$ and $M = (N+1)/8$ is powerful; here $M$ is odd.

Write $\kappa = 2, 4, 8$ respectively, so $N = \kappa M - 1$.

**Lemma 3.6.** If $N \ge 3$ is odd and $(N-1)N(N+1)$ is powerful, then $N$ is an S1, S2a or S2b pair, and $\mathrm{odd}(N-1)$ is powerful.

*Proof.* By Lemma 3.1, $N$ and $\mathrm{odd}(N\pm1)$ are powerful. Use Lemma 3.4.

* If $b \equiv 1 \pmod 4$, then $(N+1)/2 = \mathrm{odd}(N+1)$, which is odd and powerful: an S1 pair.
* If $b \equiv 3 \pmod 4$, put $e = v_2(N+1) \ge 2$.
  * If $e = 2$ or $e \ge 4$, then $(N+1)/4 = 2^{e-2}\,\mathrm{odd}(N+1)$ with $e - 2 \in \{0\} \cup [2, \infty)$, which is powerful: an S2a pair.
  * If $e = 3$, then $(N+1)/8 = \mathrm{odd}(N+1)$ is odd and powerful, and $b \equiv 7 \pmod 8$: an S2b pair. $\square$

These are necessary conditions on $N$ and $N+1$ only. The third term $N-1$ is tested separately for each candidate.

## 4. The height bound (uses EMW Theorem 15.3)

**Proposition 4.1.** If $N \ge 3$ is odd and $(N-1)N(N+1)$ is powerful, then
$$N\,b(N)^3 \le W_*(N) < e^{15.625/A_0} < 2^{131.28} < 2^{132}.$$

*Proof.* Apply EMW Theorem 15.3 with $D = 1$ on the interval $b = \sqrt3$. The integers $N > 1 > 0$ are coprime, $D$ is odd and $v_2(N) = 0$, so $C_2 = 15.625$. The right side simplifies as follows:

* $P(N) = 1$, since $N$ is powerful;
* $P(N^2 - 1) = 1$, since $N^2-1$ is powerful by Lemma 3.1. In particular the prime 2 is not simple in $N^2 - 1$ because $v_2(N^2-1) \ge 3$. EMW's proof of Proposition `A:contradict` makes the same remark;
* $\log D = 0$.

Since $A = A_0$, the left side is $A_0 \log W_*(N)$. Hence $A_0 \log W_*(N) < 15.625$.

Next, $A_0 = 2 - 19/(6\sqrt3) = 2 - 19\sqrt3/18 \in (0.17172414756,\ 0.17172414757)$. Then $15.625/(A_0 \log 2) < 131.28$. `verify.py constants` proves both inequalities with exact rational arithmetic, using a rational lower bound for $\sqrt 3$ and a truncated positive series for $\log 2$.

Finally, $N b^3 \le W_*(N)$: every $p \mid b$ has odd exponent $m \ge 3$ in $N$, and its exponent in $W_*(N)/N$ is $3.09 + 1.801(m-3) \ge 3$. All other exponents in $W_*(N)/N$ are nonnegative. $\square$

**Remark 4.2 (the "step 4" view and the choice of column).** The scout report packages odd $N$ as the progression $4N-4,\ 4N,\ 4N+4$ with step $d = 4$. In EMW's normalization ($n/d = N/D$ in lowest terms) this is $n/d = 4N/4 = N/1$, that is, $D = 1$ and $v_2(N) = 0$. That is exactly the column used above, so the step-4 view and the direct $D = 1$ view give the same bound. There is no discrepancy with EMW's steps 1 and 2, because those are different columns of the same table (Section 2). Our column has the largest constant in its row, which is why our range ($2^{132}$) exceeds EMW's $H_1 = 2^{114}$ and $H_2 = 3\cdot 2^{126}$.

**Remark 4.3 (comparison with Theorem 1.2(ii)).** The scout report proposed EMW Theorem 1.2(ii) as the input. For a solution, $P(N)P(N^2-1) = 1$, so Theorem 1.2(ii) gives $N < 2345^{1/\chi} = 2^{130.897}$. That bounds $N$ alone. It allows $b$ up to $N^{1/3} \approx 2^{43.6}$, far too many lattice families to enumerate. The weighted bound $N b^3 < 2^{131.28}$ of Proposition 4.1 limits $b$ to $b^6 \le N b^3 < 2^{132}$, so $b \le 2^{22}$. That makes the search feasible. Since Theorem 1.2(ii) is itself deduced from Theorem 15.3, using 15.3 adds no new dependency.

## 5. Theorem B reduces to a finite search

Put $H = 2^{K}$ with $K = 132$. By Lemma 3.6 and Proposition 4.1, Theorem A for odd $N$ follows from:

**Proposition 5.1.** Every S1, S2a or S2b pair $N$ with $N b^3 \le H$ has $\mathrm{odd}(N-1)$ not powerful.

Proposition 5.1 is the content of Theorem B. It is proved by an enumeration that finds **every** pair with $N b^3 \le H$ (Sections 6 and 7), followed by a check of $N - 1$ for each one found (Section 9). For a pair, $b^6 \le N b^3 \le H$, so $b \le \lfloor H^{1/6} \rfloor = 2^{22}$.

## 6. From a pair to two lattices (adapting EMW Section 16.1)

Fix an odd squarefree $b$ and put $\omega = \sqrt{-b}$, $K_b = \mathbb Q(\omega)$. In every case below we work in the **maximal** order $O$ of $K_b$, which is a Dedekind domain. For a nonzero ideal $\mathfrak a \subseteq O$ we have $\mathfrak a \bar{\mathfrak a} = N(\mathfrak a) O$, with $N(\mathfrak a) = [O : \mathfrak a]$. Ideals are lattices in $\mathbb C$. For an ideal $\Lambda$ of index $e$ the **normalized norm** is $q(u) = N(u)/e$. It is a positive definite integral quadratic form on $\Lambda$, with $\mathrm{Tr}(u \bar v)/e \in \mathbb Z$ for $u, v \in \Lambda$.

### 6.1 The three cases

Let $N = b h^2$ be a pair, with $M = (N+1)/\kappa$.

| | S1 | S2a | S2b |
|---|---|---|---|
| $b$ | $\equiv 1 \bmod 4$ | $\equiv 3 \bmod 4$ | $\equiv 7 \bmod 8$ |
| $O$ | $\mathbb Z[\omega]$ | $\mathbb Z[\theta]$, $\theta = \frac{1+\omega}2$ | $\mathbb Z[\theta]$ |
| element | $\alpha = 1 + h\omega$ | $\gamma = \frac{1 + h\omega}2$ | $\gamma = \frac{1 + h\omega}2$, sign of $h$ chosen with $h \equiv 1 \bmod 4$ |
| norm, trace | $N(\alpha) = 2M$, $\mathrm{Tr}\,\alpha = 2$ | $N(\gamma) = M$, $\mathrm{Tr}\,\gamma = 1$ | $N(\gamma) = 2M$, $\mathrm{Tr}\,\gamma = 1$ |
| ideal at 2 | $I = (2, 1+\omega)$, $I = \bar I$, $I^2 = 2O$ | none | $\mathfrak q = (2, \theta)$, $\mathfrak q\bar{\mathfrak q} = 2O$, $\gamma \in \mathfrak q$ |
| $\kappa$ | 2 | 4 | 8 |

Checks:

* **S1.** $-b \equiv 3 \pmod 4$, so $\mathbb Z[\omega]$ is maximal. As a lattice, $I = \mathbb Z 2 + \mathbb Z(1+\omega)$ has index 2; it is an ideal because $\omega(1+\omega) = (1+\omega) - (1+b)$ and $1 + b \equiv 2 \pmod 4$. Further, $(1+\omega)^2 = (1-b) + 2\omega \in 2O$ since $4 \mid 1 - b$, and $I^2 \ni 4,\ 2+2\omega,\ (1-b)+2\omega$. Dividing by 2, the ideal $I^2/2$ contains $2$, $1+\omega$ and $(1-b)/2 + \omega$, hence also $1 - (1-b)/2 = (1+b)/2$, which is odd; so $I^2/2 = O$. Finally $\alpha = (1+\omega) + (h-1)\omega \in I$ because $h$ is odd.
* **S2a and S2b.** $\theta^2 = \theta - (1+b)/4$. We have $\gamma = \frac{1-h}2 + h\theta \in O$ because $h$ is odd, and $N(\gamma) = (1 + bh^2)/4 = (N+1)/4$.
* **S2b, the prime 2.** $(1+b)/4$ is even, so $\mathfrak q = \mathbb Z2 + \mathbb Z\theta$ is an ideal of index 2 and 2 splits as $\mathfrak q \bar{\mathfrak q}$, with $\bar{\mathfrak q} = \mathbb Z 2 + \mathbb Z(1-\theta)$. Modulo $\mathfrak q$ we have $\theta \equiv 0$, so $\gamma \equiv (1-h)/2$, and $\gamma \in \mathfrak q$ if and only if $h \equiv 1 \pmod 4$. Replacing $h$ by $-h$ does not change $N$, so we may assume $h \equiv 1 \pmod 4$. Then $\gamma \in \mathfrak q$, and $\gamma \notin \bar{\mathfrak q}$ because $v_2(N(\gamma)) = 1$.

### 6.2 Divisor ideals

Let $\eta \in \{\alpha, \gamma\}$ be the element of the case and $M$ as above. For a positive divisor $u$ of $M$ (odd in S1 and S2b, arbitrary in S2a) put $K_u = (u, \eta)$.

**Lemma 6.1.** For $u, v$ with $uv \mid M$:

1. $K_u \bar K_u = uO$;
2. $K_u K_v = K_{uv}$;
3. S1: $I K_M = \alpha O$. S2a: $K_M = \gamma O$. S2b: $\mathfrak q K_M = \gamma O$.

*Proof.*

1. $K_u \bar K_u$ is generated by $u^2$, $u\eta$, $u\bar\eta$ and $\eta\bar\eta = N(\eta)$, all in $uO$ because $u \mid M \mid N(\eta)$. It contains $u^2$ and $u\,\mathrm{Tr}\,\eta$. In S1, $\mathrm{Tr}\,\eta = 2$ and $u$ is odd, so it contains $\gcd(u^2, 2u) = u$. In S2, $\mathrm{Tr}\,\eta = 1$, so it contains $u$ directly.
2. The product lies in $K_{uv}$. It contains $uv$, $u\eta$, $v\eta$ and $\eta^2 = \mathrm{Tr}(\eta)\eta - N(\eta)$. Since $uv \mid N(\eta)$, it contains $\mathrm{Tr}(\eta)\eta$ and $uv\eta$. In S1, $\gcd(2, uv) = 1$; in S2, $\mathrm{Tr}\,\eta = 1$. Either way it contains $\eta$, hence $K_{uv}$.
3. **S1.** $IK_M$ contains $2\alpha$ (as $2 \in I$) and $M\alpha$ (as $\alpha \in I$). With $M$ odd it contains $\alpha$, so $IK_M \supseteq \alpha O$. Both ideals have norm $2M$, so they are equal. **S2a.** $M = \gamma\bar\gamma \in \gamma O$, so $K_M = \gamma O$. **S2b.** $\mathfrak q K_M$ contains $2\gamma$ and $M\gamma$ ($\gamma \in \mathfrak q$), hence $\gamma$ since $M$ is odd. Both sides have norm $2M$. $\square$

### 6.3 Two lattices

**Lemma 6.2 (general two-lattice lemma; EMW Lemma `V:two`).** Let $X, Y \subseteq O$ be nonzero ideals and $\beta \in O \setminus \{0\}$ with $X^2 Y^3 = \beta O$. Put $L = XY$ and $w = N(L)$, so $L\bar L = wO$. Let $z \in L$ be a nonzero element of least norm, and put $J = z\bar L/w$ and $a = N(z)/w$. Then:

1. $a$ is a positive integer, $J \subseteq O$ is an ideal with $J \bar J = aO$, and $J \not\subseteq kO$ for every integer $k > 1$;
2. every nonzero $g \in J$ has $N(g) \ge a^2$;
3. $t = z^3/\beta$ and $s = \bar z^2 \beta / w^2$ satisfy $XJ^3 = tO$, $Y\bar J^2 = sO$ and $t^2 s^3 = a^6\beta$.

*Proof.*

1. $z\bar z \in L\bar L = wO$, so $w \mid N(z)$. Also $z \bar L \subseteq L\bar L = wO$, so $J \subseteq O$. Next, $LJ = z L\bar L/w = zO$ and $J\bar J = z\bar z\, L\bar L / w^2 = aO$. If $J \subseteq kO$, then $zO = LJ \subseteq kL$, so $z/k \in L$ has smaller norm, a contradiction.
2. Any $g \in J$ has the form $z\bar u/w$ with $u \in L$, so $N(g) = N(z)N(u)/w^2 \ge N(z)^2/w^2 = a^2$.
3. We have $L^3 = X \cdot X^2Y^3 = \beta X$ and $YL^2 = X^2Y^3 = \beta O$. Hence $XJ^3 = (LJ)^3/\beta = tO$ and $Y\bar J^2 = \bar z^2\, YL^2/w^2 = sO$. Finally, $t^2s^3 = z^6\bar z^6\beta^3/(\beta^2 w^6) = a^6\beta$. $\square$

Choose $M = D^2E^3$ with $D, E \ge 1$; this is possible because $M$ is powerful. Apply Lemma 6.2 with:

| | $X$ | $Y$ | $\beta$ | $X^2Y^3$ by Lemma 6.1 |
|---|---|---|---|---|
| S1 | $K_D$ | $IK_E$ | $2\alpha$ | $I^3 K_M = I^2 \cdot IK_M = 2\alpha O$ |
| S2a | $K_D$ | $K_E$ | $\gamma$ | $K_M = \gamma O$ |
| S2b | $\bar{\mathfrak q} K_D$ | $\mathfrak q K_E$ | $4\gamma$ | $\bar{\mathfrak q}^2\mathfrak q^3K_M = 4\,\mathfrak qK_M = 4\gamma O$ |

Since $X \subseteq O$, $I$ or $\bar{\mathfrak q}$ and $Y \subseteq O$, $I$ or $\mathfrak q$ respectively, Lemma 6.2(3) puts $t$ and $s$ in the following **search lattices**:

| | $\Lambda_t \ni t$ | index $e_t$ | $\Lambda_s \ni s$ | index $e_s$ | $t^2s^3$ |
|---|---|---|---|---|---|
| S1 | $J^3$ | $a^3$ | $I\bar J^2$ | $2a^2$ | $2a^6\alpha$ |
| S2a | $J^3$ | $a^3$ | $\bar J^2$ | $a^2$ | $a^6\gamma$ |
| S2b | $\bar{\mathfrak q}J^3$ | $2a^3$ | $\mathfrak q\bar J^2$ | $2a^2$ | $4a^6\gamma$ |

The indices follow from $\Lambda\bar\Lambda = e\,O$ (for example $(I\bar J^2)(\bar I J^2) = I^2 a^2 = 2a^2 O$). Taking norms of $t^2 s^3$ in each row gives
$$q(t)^2\,q(s)^3 = M = \frac{N+1}{\kappa} \qquad\text{in all three cases.}$$
For example, in S2b: $N(t)^2N(s)^3 = 16a^{12}\cdot 2M$ and $e_t^2e_s^3 = 4a^6\cdot 8a^6$.

### 6.4 Normal form of $J$

**Lemma 6.3.** Let $J \subseteq O$ be an ideal with $J\bar J = aO$ and $J \not\subseteq kO$ for every integer $k > 1$.

* In S1, $J = \mathbb Z a + \mathbb Z(x + \omega)$ for an integer $x$.
* In S2, $J = \mathbb Z a + \mathbb Z(x + \theta)$ for an integer $x$.

In both cases $x$ is determined modulo $a$.

*Proof.* $[O:J] = a$. The map sending an element to its $\omega$-coefficient (resp. $\theta$-coefficient) has image $k\mathbb Z$ for some $k \ge 1$. Suppose every $u = r + s\omega \in J$ has $k \mid s$. Then $\omega u = -bs + r\omega \in J$ gives $k \mid r$, so $J \subseteq kO$. In S2, $\theta(r + s\theta) = -s\frac{1+b}4 + (r+s)\theta$ gives $k \mid r + s$ and again $k \mid r$. Hence $k = 1$, and the Hermite normal form has the stated shape with horizontal generator $[O:J] = a$. $\square$

Let $g$ be the second generator. Put $c = N(g)/a$, an integer because $g\bar g \in aO$; Lemma 6.2(2) gives $c \ge a$. The integer points of the $\mathbb Z$-span of $a, g, \bar g, c$, which is $J\bar J/a = O$, form $\gcd(a, \mathrm{Tr}\,g, c)\mathbb Z$, so this gcd is 1.

* **S1.** Here $ac = x^2 + b$. Reduce $x$ so that $|2x| \le a$. If $x < 0$, conjugate the whole configuration. This replaces $h$ by $-h$, $\alpha$ by $\bar\alpha$, and $J$ by $\bar J$ with generator $-\bar g = -x + \omega$; it fixes $I = \bar I$ and $N$. So we may assume $0 \le 2x \le a$. Parameters:
  $$1 \le a \le c,\quad 0 \le 2x \le a,\quad b = ac - x^2,\quad \gcd(a, 2x, c) = 1. \tag{F_A}$$
* **S2.** Put $B = \mathrm{Tr}\,g = 2x + 1$, which is odd. Then $4ac = B^2 + b$. Reduce $x$ so that $|B| \le a$. Parameters:
  $$1 \le a \le c,\quad B \text{ odd},\ |B| \le a,\quad b = 4ac - B^2,\quad \gcd(a, B, c) = 1. \tag{F_B}$$
  * **S2a:** conjugation maps $B$ to $-B$ and fixes everything else in S2a, so we may take $B > 0$.
  * **S2b:** conjugation would swap $\mathfrak q$ and $\bar{\mathfrak q}$, which our convention $\gamma \in \mathfrak q$ forbids. **Both signs of $B$ are searched.**

Consequences: $b \ge a^2 - a^2/4$ in (F_A), so $3a^2 \le 4b$; and $b \ge 4a^2 - a^2$ in (F_B), so $3a^2 \le b$.

**Converse.** Conversely, any parameters satisfying (F_A) or (F_B) give an ideal $J = \mathbb Za + \mathbb Zg$ with $J\bar J = aO$:

* $\omega g = xg - ac$ in S1, and $\theta g = (x+1)g - ac$ in S2 (using $x^2 + x + \frac{1+b}4 = \frac{B^2+b}4 = ac$);
* the gcd condition puts $1$ in $J\bar J/a$.

The program checks this at run time: it computes the index of every lattice it builds and aborts unless the index is the expected $a^3$, $2a^2$, and so on.

### 6.5 The search equations and their converse

For $t_1, t_2 \in \Lambda_t$ and $s_1, s_2, s_3 \in \Lambda_s$ put
$$F(t_1, t_2; s_1, s_2, s_3) = \frac{\mathrm{Tr}(t_1t_2s_1s_2s_3)}{\delta}, \qquad \delta = 4a^6 \text{ (S1)},\quad a^6 \text{ (S2a)},\quad 4a^6 \text{ (S2b)}.$$

**Lemma 6.4 (integrality).** $F$ is an integer-valued symmetric multilinear form in the $t$'s and the $s$'s separately.

*Proof.* The product $t_1t_2s_1s_2s_3$ lies in:

* S1: $J^6\bar J^6 I^3 = 2a^6 I$, and $\mathrm{Tr}(I) \subseteq 2\mathbb Z$ (as $\mathrm{Tr}\,2 = 4$ and $\mathrm{Tr}(1+\omega) = 2$);
* S2a: $a^6 O$, and $\mathrm{Tr}(O) \subseteq \mathbb Z$;
* S2b: $\bar{\mathfrak q}^2\mathfrak q^3 J^6\bar J^6 = 4a^6\mathfrak q \subseteq 4a^6 O$. $\square$

The program also checks this at run time: every division by $\delta$ is an exact-division routine that aborts on a nonzero remainder.

**Search conditions.** A pair $N$ gives $t \in \Lambda_t$, $s \in \Lambda_s$ with
$$F(t,t;s,s,s) = \pm 1, \qquad q(t)^2 q(s)^3 \le L_b := \Big\lfloor \frac{\lfloor H/b^3\rfloor + 1}{\kappa}\Big\rfloor.$$
The value is $+1$ for the vectors of Lemma 6.2, because $\mathrm{Tr}(t^2s^3) = \delta$ in each row of the table. The bound holds because $N \le \lfloor H/b^3 \rfloor$. Allowing both signs lets us replace $t$ or $s$ by its negative. Since $F$ is integral, both $t$ and $s$ must be primitive in their lattices.

**Lemma 6.5 (converse).** Let $t \in \Lambda_t$ and $s \in \Lambda_s$ satisfy $F(t,t;s,s,s) = \pm1$, and put $N' = \kappa\,q(t)^2q(s)^3 - 1$. Then $N' = b h'^2$ for an odd integer $h'$. If moreover $N' \ge 3$ and $b^3 \mid N'$, then $N'$ is odd and powerful with $b(N') = b$, and $(N'+1)/\kappa$ is powerful.

*Proof.* Put $y = t^2s^3/(\delta/2)$ in S1 and $y = t^2s^3/\delta$ in S2. By the proof of Lemma 6.4, $y \in O$, with $\mathrm{Tr}\,y = \pm 2$ in S1 and $\pm1$ in S2.

* **S1.** $y = \pm1 + h'\omega$ and $N(y) = 1 + bh'^2$. Since $N(t^2s^3) = 4a^{12}N(y)$ and also $N(t)^2N(s)^3 = 8a^{12}q(t)^2q(s)^3$, we get $1 + bh'^2 = 2q(t)^2q(s)^3$.
* **S2.** Elements of $O$ have the form $(u + v\omega)/2$ with $u \equiv v \pmod 2$. So $y = (\pm1 + h'\omega)/2$ with $h'$ odd, and $N(y) = (1+bh'^2)/4$. Comparing norms as in S1 gives $1 + bh'^2 = \kappa\, q(t)^2q(s)^3$, with $\kappa = 4$ (S2a) or $8$ (S2b).

In every case $bh'^2 = N'$ is odd, so $h'$ is odd. If $b^3 \mid N'$, Lemma 3.3 applies. $(N'+1)/\kappa = q(t)^2q(s)^3$ is a square times a cube, hence powerful. $\square$

So the solutions of the search conditions that pass the final tests ($N' \ge 3$, $b^3 \mid N'$, $N' b^3 \le H$) are exactly the pairs of Definition 3.5, up to repetition, with one exception. An S2b solution may have $q(t)q(s)$ even, giving $v_2(N'+1) \ge 4$. Such an $N'$ is still a genuine S2a pair, because $(N'+1)/4 = 2M'$ with $M'$ powerful and even, and it is harmless. `verify.py` accepts these rows and checks that the S2a search found the same $N'$.

## 7. Enumerating the vectors (EMW Section 16.2, unchanged in substance)

We enumerate:

* the parameters (F_A) for $b \equiv 1 \pmod 4$ (family A, sub-search S1);
* the parameters (F_B) for $b \equiv 3 \pmod 4$ (family B, sub-searches S2a with $B > 0$, and S2b when $b \equiv 7 \pmod 8$ with both signs of $B$);

over odd squarefree $b$ with $b^6 \le H$, using $3a^2 \le 4b$ (A) or $3a^2 \le b$ (B). For each lattice pair:

1. **Reduced basis and three cones.** Gauss-reduce each lattice ($q(u) \le q(v)$, $-q(u)/2 \le q(u,v) \le 0$). The rays $u, u+v, v, -u$ cut a half-plane into three unimodular cones whose consecutive generators have $q(\cdot,\cdot) \ge 0$. On the closed positive quadrant of each cone, $q$ is then nondecreasing in each coordinate. The sign freedom in $F = \pm1$ makes one half-plane sufficient for each vector: $F$ has degree 2 in $t$ and degree 3 in $s$.
2. **Short vector.** Since $q(t)^2q(s)^3 \le L_b$, either $q(t) \le \lfloor L_b^{1/5}\rfloor$ or $q(s) \le \lfloor L_b^{1/5}\rfloor$. For each lattice in turn, enumerate all primitive $ju + kv$ ($j \ge 1$, $k \ge 0$, $\gcd(j,k) = 1$) in each cone with $m = q(ju+kv) \le \mathrm{cut}$, where $\mathrm{cut} \ge \lfloor L_b^{1/5}\rfloor$.
   * **Discard** $m$ with $\gcd(m, 2b) > 1$ in S1 and S2b, or $\gcd(m, b) > 1$ in S2a. This is valid because $m$ divides $M$, and $M$ is odd in S1 and S2b and coprime to $b$ in all cases, since $\kappa M = 1 + bh^2$.
3. **Long vector.** With the short vector fixed (exponent $5-r$, so $r = 3$ if $t$ is short and $r = 2$ if $s$ is short), find all primitive $w$ in the other lattice with $q(w) \le \mathrm{stop}$ and $f(w) = \pm 1$. Here $\mathrm{stop} \ge \lfloor (L_b/m^{5-r})^{1/r}\rfloor$ and $f(w) = F$ with $r$ slots filled by $w$, a binary form of degree $r$ with integer coefficients $f_i$ (Lemma 6.4) on each cone.
   * **Cone test.** If all $f_i$ are $\ge 0$, or all are $\le 0$, the open cone has no solution. The mixed binomial coefficients are at least 2, and $f$ is not a pure power of a linear form: $f(w) = (2/\delta)\mathrm{Re}(z_0 w^r)$ with $z_0 \ne 0$, which vanishes on $r$ distinct real lines.
   * **Norm test.** The open cone is also discarded if $q(u+v) > \mathrm{stop}$, since $q(u+v)$ is the least norm at positive coordinates.
   * **Recursion.** Otherwise test $u+v$ and recurse on the cones $(u, u+v)$ and $(u+v, v)$ (Stern-Brocot). Every primitive interior point is reached, because the coordinate sum decreases strictly at each step. The recursion terminates because norms increase along each branch and are bounded by stop.
4. **Final tests.** Each $f = \pm1$ point gives $N' = \kappa\, m^{5-r} q^r - 1$. It is kept if and only if $m^{5-r}q^r \le L_b$ (checked exactly), $N' \ge 3$ and $b^3 \mid N'$.

The only differences from EMW are bookkeeping:

* $\mathrm{Tr} = 2\,\mathrm{Re}$ replaces $\mathrm{Re}$, so the divisors $\delta$ differ by the corresponding factor;
* the orders and the ideals at 2 differ (Section 6.1);
* the norm form uses the basis $1, \theta$ in S2;
* the program stores $2q$ in its additive arrays, because $q(u,v)$ is a half-integer when $\mathrm{Tr}\,\theta = 1$.

## 8. Implementation and integer safety

Files (sha256 at the time of the run):

* `src/search137.cpp`: the enumeration, `af96a127d270eb73adfa8da9835609b32aec6d003911cc88bf1dc724ed54524e`.
* `src/run.py`: job partition and driver, `f81446bfc37b23428f957220326825f3da10d7a9c42e8478d5b4dd8f5b92756d`. One comment line was edited after the run started; the code that ran is otherwise identical.
* `src/brute137.cpp`: independent brute force, `bef240bb94452b2e686fd69c6f607997aff7225d3d650303ab2ee666a8a16577`.
* `verify.py`: all checks, Python standard library only, `a78861cccb8c588049a6a6f1ff8838e7574c9f6d1eae69b6f53c071497c1da03`.
* `lean/Erdos137K3.lean`: the conditional theorem, `8f6ed1c460ffe629556c331ca1f46ce809f85581b74b6e2ae85b26629d26c534`.

Build: `g++ -O2 -std=gnu++17 -Wall -Wextra -march=native src/search137.cpp`, GCC on x86-64 Debian 13.

Arithmetic safety in `search137.cpp`:

* Every addition and multiplication on the search path uses `__builtin_*_overflow`. The hot path runs in 64-bit integers first. On any 64-bit overflow, the same short vector is redone in 128-bit; hits printed before the overflow are printed again, which is harmless. A 128-bit overflow aborts the job, and the driver then fails, because `run.py` uses `check=True`.
* For $b = 1$ the bound $L_b \approx 2^{131}$ exceeds 128 bits. A minimal 256-bit integer type handles $L_b$, the exact comparison $m^{5-r}q^r \le L_b$, the exact long-vector bound (`max_root`), and the printed $N$.
* Floating point appears only in upper bounds: `cut`, and `stop` when $L_b < 2^{128}$. Each is computed as $\lfloor x(1 + 2^{-40})\rfloor + 1$ from a long-double estimate $x$ whose relative error is far below $2^{-40}$. These values are at most $2^{120}$, so the margin is at least $2^{80}$ in absolute terms. Overshooting only enlarges the search, since every hit is re-tested exactly.
* Divisions by $\delta$ and by the lattice index are exact divisions that check the remainder (`ExactDiv`). They are run-time checks of Lemma 6.4 and of $J\bar J = aO$.
* All `CHECK`s are always on. The job's last line is `passed <hits> f1=<count> retry=<count>`, and `run.py` and `verify.py` check that the number of `hit` rows matches.

Partition (`run.py jobs 132`): 1415 jobs. Both families cover consecutive $b$-intervals from 1 to $2^{22} = \lfloor 2^{132/6}\rfloor$. Within each interval, the $a$-blocks cover $1 \ldots a_{\max}$ without gaps, and all short-vector residues $j \bmod n_j$ appear. `verify.py partition` re-derives these facts from the log file names.

## 9. Results

Run of 15 Dec 2026, 18:27 to 20:29 PKT, on a shared 8-vCPU VPS with 6 workers.

| Quantity | Value |
|---|---|
| Jobs | 1415: 815 in family A ($b \equiv 1 \bmod 4$), 600 in family B ($b \equiv 3 \bmod 4$) |
| CPU time | 34 251 s, about 9.5 CPU hours (user + sys of the search processes); 7 351 s wall |
| Lattice points with $f = \pm1$ | 96 052 |
| Hit rows ($f = \pm1$, $m^{5-r}q^r \le L_b$, $N \ge 3$, $b^3 \mid N$) | 261: S1 175, S2a 70, S2b 16 |
| Distinct candidates $N$ | 54: S1 35, S2a 11, S2b 7, and 1 found by both S2a and S2b |
| Values of $b$ among candidates | $b = 1$ (29), $3$ (7), $5$ (5), $7$ (4), $23$ (4), and $11, 15, 17, 19, 79$ (1 each) |
| Largest candidate | $N = 767367059973695908389028616715231006249 \approx 2^{129.2}$ (S1, $b = 1$) |
| 64-bit overflows retried in 128-bit | 9 |
| 128-bit overflows, failed `CHECK`s, failed jobs | 0 |

`verify.py partition` confirms that the 1415 logs cover $b \in [1, 2^{22}]$ for both families, every $a$-range and every $j$-residue. `verify.py hits` recomputes every row from its printed norms and re-tests all hit conditions. It also checks that the merged file `hits-K132.txt` equals the union of the job logs.

### 9.1 Checks of the search program itself

* **Brute force, small heights.** `brute137 pairs K` enumerates $N = bh^2$ directly and tests powerfulness exactly. It uses trial division, then the fifth-root lemma: after removing all primes $p$ with $p^5 \le z$, a powerful cofactor is a square or a cube. The S1, S2a and S2b sets from brute force equal the lattice sets at $K = 40, 48, 52, 56, 60$ (12, 15, 17, 17 and 20 pairs). All 20 pairs with $N b^3 \le 2^{60}$ also reappear in the $K = 132$ run. An earlier cube-root version of the brute force gave the same sets at $K = 40, 48, 52$.
* **Planted solutions at full height.** `verify.py planted` builds pairs from orbits of the generalized Pell equations $\kappa z^3 y^2 - b h^2 = 1$ (where $N = bh^2$ and $M = z^3y^2$) for small $b$ and $z$, up to $N b^3 \le 2^{132}$. All 49 planted pairs are among the $K = 132$ hits. They have $b \in \{1, 3, 5, 7, 11, 15, 17, 23\}$; 28 have $N > 2^{64}$, and the largest has $N \approx 2^{129.2}$. This exercises the 128-bit and 256-bit paths and the long-vector bound at the top of the range, which the small-height comparison cannot.
* **Independent direct check.** `verify.py direct X` tests every odd powerful $N \le X$ directly. With $X = 10^{11}$ (252 162 odd powerful $N \ge 3$) there is no solution.
* **Large $b$ at full height.** `brute137 bigb 132 262144 4194304` enumerates every $N = b^3k^2$ with $2^{18} \le b \le 2^{22}$ and $N b^3 \le 2^{132}$ directly. It uses exact 128-bit arithmetic: about $10^8$ candidates in 536 CPU seconds. It finds no pair, and the lattice search has no hit with $b \ge 2^{18}$ either. This independent check covers the top of the $b$-range at full height, but agreement on an empty set is weak evidence. The middle range $1024 < b < 2^{18}$ at full height is covered only by the lattice search, whose code is the same for every $b$.

### 9.2 The third term

For each distinct candidate $N$, `verify.py hits` shows that $R = \mathrm{odd}(N-1)$ is not powerful. This uses the method of EMW Section 16.5 (`V:replication`, paragraph "Independent checks"), which needs no primality certificates:

1. Divide $R$ by the primes $p = 3, 5, 7, \ldots$ in increasing order, taken from a sieve.
2. If some $p$ divides the current cofactor exactly once, it is a simple prime factor of $R$ and the witness.
3. Otherwise remove the full power of $p$, and continue while $p^5 \le z$, where $z$ is the current cofactor.
4. At the stop, every prime factor of $z$ is at least $p$ and $z < p^5$, so $z$ has at most four prime factors with multiplicity. A powerful such $z$ is $1$, $p^2$, $p^3$, $p^4$ or $p^2q^2$: a square or a cube.
5. If $z$ is neither, $R$ is not powerful.

The resulting certificates are stored in `witnesses-K132.json` and re-checked by `check_witness`.

**Outcome.** All 54 distinct candidates fail:

* 45 have a simple odd prime $p \,\|\, N-1$ with $p \le 54121$;
* 9 are certified by the cofactor test. All 9 have $N < 2^{54}$. As an extra check we fully factored $\mathrm{odd}(N-1)$ for each of them, with Miller-Rabin primality tests on bases 2 to 41, which are deterministic in this range. Each has a prime of exponent one.

For example, the largest candidate $N \approx 2^{129.2}$ is a square $h^2$ with $(N+1)/2 = 5^3 y^2$ powerful (a planted Pell pair with $z = 5$), and $379 \,\|\, N - 1$. Hence Proposition 5.1, Theorem B, and with Sections 2 to 4, Theorem A.

## 10. Trust base and honest caveats

1. **EMW is the main dependency.** Theorem A uses EMW Theorems 1.1 and 15.3 as black boxes:
   * Theorem 15.3 is the deep analytic input.
   * Theorem 1.1 for $d = 1$ itself rests on 15.3 plus EMW's own step-1 computer search.
   * The preprint appeared on 14 Dec 2026. It is unrefereed and not formalized in Lean.
   * We have checked only the deductions we use (Section 2 and Proposition 4.1), not the 15000-line proof.
   * If EMW is wrong, Theorem A falls back to Theorem B, which stands without EMW.
2. **Constants.** We use the published constant $C_2 = 15.625$ and the exact formula $A_0 = 2 - 19\sqrt3/18$; the stated enclosure of $A_0$ is checked. Our margin is $132 - 131.28 = 0.72$ in the exponent. Equivalently, $K = 132$ suffices for any $C_2 < 132\,A_0\log 2 = 15.71197\ldots$, a margin of $0.0869$ over $15.625$.
3. **The search program.** Its correctness is argued in Sections 6 and 7 and tested by the checks in Section 9.1. It is not formally verified. Compiler bugs, hardware faults and errors in our reasoning about the enumeration are outside what the cross-checks can fully exclude. EMW's own searches (their Sections 16.3 to 16.5) have the same kind of trust base.
4. **Partial computations by others** (Sahir to $10^{18}$; Kawane to $10^{24}$, not replayed) are not used. Our search starts at $N = 3$.
5. **Reproduction.**
   * Build both programs from `src/` with the command above.
   * Run `SEARCH137_BIN=<binary> python3 src/run.py run 132 6 logs/K132`: about 9.5 CPU hours on a loaded machine. It reuses finished logs, so a fresh run needs an empty `logs/K132`.
   * Then run `python3 verify.py all`: about 30 s.
   * The cross-check inputs come from `brute137 pairs K` for $K = 40$ to $60$ (written to `bench/brute_K.txt`), from `search137 {A,B} K 1 100000 1 floor(2^(K/6)) 0 1` (written to `bench/sA_K.txt` and `bench/sB_K.txt`), and from `brute137 bigb 132 262144 4194304` (written to `bench/bigb_132_18_22.txt`).

## 11. Corrections to the scout report (FRONTIER_SCOUT_REPORT.md, rank 2)

1. **Bound input.** The report names EMW Theorem I:gap(ii), which gives $N < 10^{39.404}$. That bound alone is not enough for a feasible search, since $b$ would range up to $2^{43.6}$. The right input is Theorem 15.3 (`A:progression`), which gives the weighted bound $N b^3 < 2^{131.28}$ and $b \le 2^{22}$. This is not a new dependency: Theorem 1.2(ii) is deduced from 15.3.
2. **"Step 4".** In EMW's reduced coordinates, the step-4 progression is $D = 1$ with $v_2(N) = 0$. It is not a new step size needing a new analogue of `A:cut`: the constant is already in the 15.3 table, and the analogue of `A:cut` is Proposition 4.1. The lattice search must split into the three 2-adic types S1, S2a and S2b (Lemma 3.6). A direct port of EMW's $d = 2$ code would cover none of them exactly.
3. **"Remaining gap $(10^{24}, 2.6\cdot10^{39})$".** No gap remains for odd $N$ once the search is complete. The search covers all $N$ with $N b^3 \le 2^{132}$, starting from $N = 3$.
4. **"Kernel-checked search certificate".** The per-candidate witnesses are easy to check in Lean. Completeness of the enumeration is not certificate-shaped in the same way: it is the output of a 9.5 CPU-hour search. See `LEAN_PLAN.md` for what a kernel-checked version would require.
