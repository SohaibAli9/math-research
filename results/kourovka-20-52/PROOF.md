# An excluded conjugate deficiency for odd-order groups

**Claim.** There is no finite group $G$ of odd order with
$|G|-k(G)=262144=16\cdot 16384$. Thus the answer to D. MacHale's
[Kourovka question 20.52](https://arxiv.org/abs/1401.0300v50) is **no**.
The least missing positive multiplier is $16384$.

This is a computer-assisted mathematical argument. The finite calculation
uses only elementary integer operations and is reproduced by
[verification/verify.py](verification/verify.py). The structural lemmas and
the exhaustiveness arguments are written mathematics. No Lean proof is claimed.
Section 7 proves minimality independently of the exclusion.

Write $D=262144$, $n=|G|$, $k=k(G)=n-D$ and $c(G)=k(G)/n$.
The key is to impose a lower bound $k/n$ on the commuting probability of
**every section** of a hypothetical witness. In most orders this forces
normal Sylow subgroups small enough to handle by a recursion. We only need
supersets of possible class numbers. Eight orders require further arguments.

## 1. General restrictions

We use standard finite group theory, including the
[odd order theorem](https://www.math.uni-bielefeld.de/~rehmann/DML/Planning/essen/feit-thompson.pdf)
(all groups considered here are solvable), Sylow's theorems, and
Schur-Zassenhaus (existence and conjugacy of complements to a normal Hall
subgroup). In particular we may split over any normal Sylow subgroup or
product of normal Sylow subgroups. An [alternative proof](SOLVABILITY.md)
of solvability at this particular difference avoids the odd-order theorem.

**Congruences.** For odd order $t$, the class number $a$ satisfies
$a\equiv t\pmod {16}$, and $48\mid t-a$ if $3\nmid t$. Indeed the number of
ordinary irreducible characters is $a$, their degrees divide $t$, and the
sum of the squared degrees is $t$. Only the trivial character is real-valued.
To see this, only the identity class is fixed by inversion, since a
nonidentity element conjugate to its inverse would admit an automorphism of
order two from its normalizer. The linear map on complex class functions
given by precomposing with inversion permutes both the indicators of classes
and the irreducible characters. Its trace gives the assertion. Pair the
other characters with their complex conjugates. Each pair of degree $b$
contributes $2(b^2-1)$ to $t-a$. This also proves oddness of $a$.

For completeness, the degree divisibility just used follows from
character orthogonality. For an irreducible character $\chi$ of degree
$b$, a class sum for the class $C$ of $x$ acts by the scalar
$|C|\chi(x)/b$. This is an algebraic integer since it is an eigenvalue
of multiplication by that class sum on the regular representation,
which has an integral matrix. Character values are algebraic integers
as sums of roots of unity. Summing the scalars times
$\overline{\chi(x)}$ over the classes gives the rational algebraic
integer $t/b$, proving the assertion.

Consequently $3\mid n$ and $\gcd(n,k)=1$. If $Z_0\le Z(G)$ and
$Z_0\cap G'=1$, translation by $Z_0$ acts freely on conjugacy classes, since
$zx$ conjugate to $x$ implies $z\in G'$. Thus such a $Z_0$ must be trivial.
In particular an abelian nontrivial direct factor is impossible. A central
subgroup in $G'$ is not subject to this argument. For instance the
Heisenberg group of order 27 has 11 classes.

**Bounds.** If the least prime divisor of $t$ is $p$ and the group is
nonabelian, its center has size at most $t/p^2$ since the central quotient
cannot be cyclic, and each other class has size at least $p$. Hence

$$
 a\le B(t,p)=\left\lfloor t\frac{p^2+p-1}{p^3}\right\rfloor .
 \tag{1}
$$

For $G$, $k/n\le 11/27$, so
$262144<n\le 27D/16=442368$ and $n\equiv3\pmod6$. These reductions and
the reduction to powers of two go back to
[Buckley and MacHale](https://archive.maths.nuim.ie/staff/sbuckley/Papers/bm_def.pdf).

The number of ordered commuting pairs in a group $X$ is
$\sum_{x\in X}|C_X(x)|=|X|k(X)$, so $c(X)$ is a probability. It cannot
decrease on passing to a quotient, by projection of two independent uniform
elements. For $Y\le X$ of index $i$ we have

$$
\sum_{x\in X}|C_X(x)|
\le i\sum_{x\in X}|C_Y(x)|
=i\sum_{y\in Y}|C_X(y)|
\le i^2\sum_{y\in Y}|C_Y(y)|.
$$

Dividing by $|X|^2$ proves $c(X)\le c(Y)$. This proves the section bound.

## 2. When a Sylow subgroup is forced to be normal

For an odd order $t$ and a lower bound $a/t$ on the commuting probability,
draw an arrow $p\to q$ between distinct prime divisors if there is an $i\ge1$
with

$$
 q^i\mid t,\qquad p\mid q^i-1,\qquad
 a p^2q^i\le t(q^i+p^2-1).
 \tag{2}
$$

Arrows record possibilities, with no assertion that the actions exist.

**Lemma.** If a Sylow $p$-subgroup of $X$ is not normal, an arrow leaves $p$.
If an abelian normal Sylow $q$-subgroup is not central, an arrow enters $q$.

*Proof.* First, a nontrivial action of a $p$-group on an elementary abelian
$q$-group in a split section yields a smaller section $V\rtimes C_p$.
Factor out the kernel of the action, take an element of order $p$ in its
image and take a nontrivial irreducible summand $V$ for that element, by
coprime complete reducibility. The action on $V\setminus\{0\}$ is free.
For $|V|=q^i$ the class number is $p+(q^i-1)/p$ because the nonzero kernel
elements have orbits of size $p$, and each coset outside the kernel is a
single class since the corresponding linear map minus the identity is
invertible. This gives (2) by the section bound.

Take a minimal normal subgroup $A$ of the solvable group $X$, necessarily
elementary abelian of some prime characteristic $q$. If $PA/A$ is not normal
in $X/A$, use induction, where $P$ is a Sylow $p$-subgroup. Otherwise $PA$
is normal. If $q=p$ then $A\le P$, forcing normality. If $q\ne p$ and $P$
centralizes $A$, then $P$ is characteristic in $PA$ and again normal.
The remaining case supplies the action above. This proves the first assertion.

For the second, a complement acts nontrivially on the abelian normal Sylow
subgroup, so a Sylow $p$-subgroup of the complement acts nontrivially for
some $p\ne q$. The action is still nontrivial modulo the Frattini subgroup.
The first paragraph now applies. $\square$

Here and below we use the elementary fact that the kernel of
$\operatorname{Aut}(Q)\to\operatorname{GL}(Q/\Phi(Q))$ for a finite
$q$-group is a $q$-group. Fix a basis of the Frattini quotient. Each ordered
lift generates $Q$, since any proper subgroup lies in a maximal subgroup
and every maximal subgroup contains $\Phi(Q)$. The kernel acts freely on
the $|\Phi(Q)|^{\dim Q/\Phi(Q)}$ lifts. The quotient is elementary abelian
since maximal subgroups of a finite $q$-group are normal of index $q$.

Thus a prime with no outgoing arrow has a normal Sylow subgroup. If a
prime $p$ is isolated and $p^b\Vert n$, its Sylow subgroup has to be
nonabelian, by the central factor exclusion. We require both $b\ge3$ and
$k\le B(n,p)$ by the section bound applied to that Sylow subgroup. With
no arrows at all, a group of the specified order and class number is
nilpotent, and its class number is the product of those of its Sylow subgroups.

## 3. Class counts for the sieve

### 3.1 Cyclic quotients and fixed classes

If $Y\triangleleft X$ and $X/Y=C_d$, let $f_e$ count $Y$-classes fixed
by the subgroup of order $e$ in the quotient. Inner automorphisms of $Y$
act trivially on these classes. Then

$$
 d\,k(X)=\sum_{e\mid d} J_2(e) f_e,\qquad
 J_2(e)=e^2\prod_{\ell\mid e,\ \ell\ \mathrm{prime}}(1-\ell^{-2}).
 \tag{3}
$$

Indeed, for given cosets $u,v$ in the cyclic quotient, choose integer
representatives. The Euclidean algorithm using swaps, inversions and
multiplication of one entry by a power of the other induces bijections on
commuting pairs lifting these cosets. It reduces them to $(w,0)$ where
$w$ generates $\langle u,v\rangle$. For each $y\in Y$ the number of lifts of
$w$ centralizing $y$ is $|C_Y(y)|$ if its $Y$-class is fixed, zero otherwise.
Summing gives $|Y| f_e$ for $e=|\langle u,v\rangle|$. A cyclic group of order
$e$ has $J_2(e)$ generating ordered pairs by inclusion-exclusion. Dividing
by $|Y|$ proves (3). No splitting is required.

For prime index $r$ and $b=k(Y)$ this gives

$$
 r\,k(X)=b+(r^2-1)f,\quad 1\le f\le b,\quad f\equiv b\pmod r.
 \tag{4}
$$

The congruence follows from orbits. The fixed count is odd, since inversion
pairs the nonidentity fixed classes.

For a cyclic group of automorphisms of order coprime to $|Y|$, the number
of fixed classes equals the class number of the fixed subgroup. For a group
of prime order $r$, each invariant class has a fixed representative, since
the class size is prime to $r$. Two such representatives in the same class
are conjugate by a fixed element, by applying the same argument to the
coset of conjugators. This gives a natural bijection. For cyclic composite
order, apply this first to a subgroup of prime order, then induct with the
quotient on the fixed subgroup. The argument allows a nonfaithful action.
In (4), if $r\nmid |Y|$, a complement of order $r$ exists. Thus $f=k(U)$ for
a subgroup $U\le Y$ with $|U|\equiv |Y|\pmod r$, by the action on elements.

### 3.2 Coprime semidirect products

Let $P$ be a normal Hall subgroup, $X=P\rtimes H$. Then

$$
 |H|\, k(X)=\sum_{\substack{u,v\in H\\uv=vu}} k(C_P(u,v)).
 \tag{5}
$$

To prove this, fix commuting $u,v$ in $H$. Write each element of $Pu$
uniquely as the commuting product of its $\pi$-part and $\pi'$-part, where
$\pi$ is the set of primes of $|P|$. The first lies in $P$. The second
projects to $u$ and has order $|u|$, hence generates a complement in
$P\rtimes\langle u\rangle$. By Schur-Zassenhaus it is $P$-conjugate to $u$
(the projection specifies the generator). There are $|P|/|C_P(u)|$ choices.
After conjugation to $u$, the first part ranges over $L=C_P(u)$. An element
of $Pv$ commuting with the product must centralize both parts, hence lies
in $Lv$. Summing over the first part gives $|L|$ times the number of
$v$-fixed classes in $L$, as in (3). This is $|L| k(C_P(u,v))$ by coprimality.
Multiply by the number of choices and sum over $u,v$ to get (5).

If the action on $P$ has prime image order $r$, let $K$ be its kernel and
$f=k(C_P(H))$. Splitting the sum into pairs in $K$ and all other commuting
pairs gives

$$
 k(X)=f k(H)+\frac{k(P)-f}{r} k(K).
 \tag{6}
$$

Suppose now that $P$ is abelian of order $x$ and $H$ acts through a cyclic
quotient of order $d$, every nonidentity element of the quotient fixing
only the identity. Write $w=k(H)$ and $a=k(A)$ where $A$ is the kernel. Then

$$
 k(X)=w+\frac{x-1}{d}a. \tag{7}
$$

For two such abelian summands of orders $x,y$ denote the two kernels
by $A,B$, their intersection by $C$, and their indices in $H$ by $d,e,z$,
respectively. Put $(w,a,b,c)=(k(H),k(A),k(B),k(C))$. Expanding (5) gives

$$
 k(X)=w+\frac{x-1}{d}a+\frac{y-1}{e}b+
       \frac{(x-1)(y-1)}{z}c. \tag{8}
$$

Here $d\mid\gcd(|H|,x-1)$, $e\mid\gcd(|H|,y-1)$, both $d,e$ divide $z$
and $z\mid\gcd(|H|,de)$ by embedding $H/C$ into the product of the images.
Also $A/C,B/C$ are cyclic of orders $z/d,z/e$. These formulas include
trivial actions and agree with
[Ferudun, Theorem 1.4](https://eulersolve.org/papers/kou-20-52/).

### 3.3 Why (7) and (8) suffice for a normal Sylow of size $p$ or $p^2$

For a cyclic Sylow subgroup, the prime-to-$p$ action embeds after factoring
out its kernel in $\mathbb F_p^\times$, by reduction modulo $p$. Nonidentity
elements in the image act freely away from zero.

For $P=\mathbb F_p^2$, consider the projective image $L$ of the odd order
complement over the algebraic closure. It has order prime to $p$. Every
nonidentity element fixes exactly two points of the projective line, since
a representing matrix of finite order prime to $p$ is diagonalizable and
nonscalar. If $|L|>1$, let $s_i$ be the stabilizer orders for representatives
of the finitely many orbits with nontrivial stabilizer. Counting fixed pairs,

$$
 \sum_i(1-1/s_i)=2-2/|L|.
$$

Each term is at least $2/3$, so there are at most two terms. Each is at most
$1-1/|L|$, so there are exactly two and both stabilizers are all of $L$.
There are therefore two common eigenlines. Frobenius either fixes both or
interchanges them. In the first case (8) applies with $x=y=p$. In the second,
the two eigencharacters are Frobenius conjugates. Either one has the full
action kernel, with image in $\mathbb F_{p^2}^\times$, giving (7). For
trivial projective image the action is scalar and (7) suffices. This argument
does not presume that the complement itself is abelian.

## 4. The finite calculation

Here is a specification of the entire sieve, independent of the program.
Throughout, extra integers in any of the sets are harmless. We never infer
existence from membership.

* $V(t)$ contains the possible class numbers of arbitrary groups of odd
  order $t$. Start with $V(1)=\{1\}$. Draw (2) with $a=0$. If some prime
  without an outgoing arrow occurs to exponent 1 or 2, take the largest such
  $p$ and use the set $S(t,p)$ defined below. Otherwise, for a prime power
  take $\{t\}$ and all positive integers congruent to $t$ modulo 16 up to
  $B(t,p)$. For several primes include all products of one value from each
  $V(p^b)$, $p^b\Vert t$. Also include each positive $a\equiv t\bmod16$ up
  to $B(t,\min_{p\mid t}p)$ for which (2) has at least one arrow.
* $L(h,d,c)$ bounds $k(H)$ when $|H|=h$ and $H$ has a cyclic quotient of
  order $d$ whose kernel has $c$ classes. For $d=1$ take $\{c\}$. Otherwise
  start with $V(h)$. For **each** prime $r\mid d$, intersect with the
  following set. Let $t=h/r$. For $b\in L(t,d/r,c)$ and odd $1\le f\le b$
  with $f\equiv b\bmod r$, include $(b+(r^2-1)f)/r$. If $r\nmid t$, require
  also $f\in V(u)$ for some $u\mid t$ with $u\equiv t\bmod r$.
  Indeed the cyclic quotient has a subgroup of index $r$ whose preimage
  has order $t$ and satisfies (4).
* $S(t,p)$ bounds class numbers under the hypothesis that the Sylow
  subgroup of order $x=p^{v_p(t)}\le p^2$ is normal. Put $h=t/x$.
  Include (7) for all $d\mid\gcd(h,x-1)$, $a\in V(h/d)$ and
  $w\in L(h,d,a)$. For $x=p^2$ also include the following two-summand
  calculation with summand sizes $p,p$.
* For two summands of sizes $x,y$ and complement order $h$, loop over all
  $d,e,z$ allowed below (8), using $d\le e$ only when $x=y$. Take

$$
 c\in V(h/z),\quad a\in L(h/d,z/d,c),\quad b\in L(h/e,z/e,c),\quad
 w\in L(h,d,a)\cap L(h,e,b)
$$

  and include the value (8).

These definitions are well founded. At any order $h$ one computes $V(h)$
using only smaller orders, then the sets $L(h,d,c)$ using $V(h)$ and smaller
orders. Induction using Sections 1 to 3 proves containment of every actual
class number. In particular we impose no coprimality condition on $V(t)$.

For each $n$ in Section 1 draw (2) with $a=k=n-D$. Apply the isolated-prime
test of Section 2. For every $p$ without an outgoing arrow and with
$p^b\Vert n$, $b\le2$, require $k\in S(n,p)$. The functions `counts`, `lift`,
`sylow_counts` and `sieve` implement these instructions by trial division and
integer arithmetic. Running `python3 verification/verify.py` gives

| Stage | Remaining orders |
|---|---:|
| Section 1 | 30,037 |
| Isolated primes | 1,727 |
| Forced normal Sylow subgroups of size $p$ or $p^2$ | 8 |

| $n$ | Factorization | $k$ | Arrows |
|---:|:---|---:|:---|
| 263169 | $3^6\,19^2$ | 1025 | $3\to19$ |
| 263655 | $3^5\,5\,7\,31$ | 1511 | $5\to3,\ 3\to7,\ 3\to31,\ 5\to31$ |
| 264627 | $3^7\,11^2$ | 2483 | $3\leftrightarrow11$ |
| 266625 | $3^3\,5^3\,79$ | 4481 | $3\to5,\ 3\to79$ |
| 268119 | $3^2\,31^3$ | 5975 | $3\to31$ |
| 269325 | $3^4\,5^2\,7\,19$ | 7181 | $3\leftrightarrow5,\ 3\to7,\ 3\to19$ |
| 273375 | $3^7\,5^3$ | 11231 | $3\leftrightarrow5$ |
| 299475 | $3^2\,5^2\,11^3$ | 37331 | $3\to5,\ 5\to11$ |

## 5. Six residual orders

### 5.1. Order 263169

The Sylow 19-subgroup is normal. Equation (7) for $x=361$ gives no row.
For (8) with $x=y=19$ and $h=729$, the loops of Section 4 give exactly
the following seven candidate rows. Each has $d=3,e=9$.

| $z$ | $w$ | $a$ | $b$ | $c$ |
|---:|---:|---:|---:|---:|
| 9 | 73 | 51 | 17 | 17 |
| 27 | 73 | 99 | 17 | 27 |
| 27 | 233 | 99 | 33 | 11 |
| 27 | 41 | 83 | 81 | 27 |
| 27 | 41 | 99 | 33 | 27 |
| 27 | 137 | 67 | 81 | 27 |
| 27 | 137 | 83 | 33 | 27 |

For a cyclic quotient of order 9 with kernel class count $b$ and total
class count $w$, (3) and the orbit sizes give

$$
 9w=b+8f+72g,\quad 1\le g\le f\le b,\quad
 9\mid b-f,\quad 3\mid f-g,
 \tag{9}
$$

where $f,g$ are the odd fixed counts of the subgroup of order three and of
the entire quotient. Applying (9) to $H/B$ excludes the first three rows.
For clarity, $b=17$ forces $f=17$, and $b=33$ permits only $f=15,33$.
Substitution excludes the indicated $w$.

For $w=41$, (4) applied to $H/A$ gives $(3w-a)/8=5$ or $3$ fixed classes.
Yet $A/C$ has order $9$ and is central in $H/C$ since $H/C$ is abelian.
Its nine distinct linear characters inflate to $H$-invariant irreducible
characters of $A$. The action of a generator on class functions of $A$
has the same trace in the class-indicator and irreducible-character bases,
so there must be at least nine fixed classes.

For $w=137$, $C$ is abelian of order 27 and $A/C$ is cyclic of order 9.
Apply (9) with $(b,w)$ replaced by $(27,a)$. The value $a=67$ is impossible.
For $a=83$ the only possibility is $(f,g)=(9,9)$. In additive notation, if
$\sigma$ generates the action on $C$, then $(\sigma-1)C$ has order three
because $g=9$. The automorphism $\sigma$ has order dividing nine, so it
fixes this subgroup pointwise. Then $\sigma^3 x=x+3(\sigma-1)x=x$ for
every $x$, forcing $f=27$, a contradiction.

### 5.2. Orders 263655 and 269325

In either case two distinct Sylow subgroups of prime order are normal,
so commute, and (8) applies jointly. The same loops now give one row each.

| $n$ | $x,y$ | $h$ | $d,e,z$ | $w,a,b,c$ |
|---:|:---|---:|:---|:---|
| 263655 | $7,31$ | 1215 | $3,3,9$ | $31,85,21,55$ |
| 269325 | $7,19$ | 2025 | $3,3,9$ | $233,99,675,225$ |

In the first row $C$ has order 135. Even with lower bound zero there is
no arrow, so $C$ is nilpotent. Its central Sylow 5-subgroup is characteristic.
The action of $B/C$ on that subgroup is trivial since $3\nmid4$. This gives
at least five fixed $C$-classes. Equation (4) for $B/C$ gives only
$(3\cdot21-55)/8=1$.

In the second row $B$ is abelian of order 675, and $C$ is abelian of order
225. A generator of $A/C$ maps to a generator of $H/B$ as $AB=H$.
It fixes $(3\cdot99-225)/8=9$ elements of $C$, but only
$(3\cdot233-675)/8=3$ elements of $B$ by (4).

### 5.3. Order 266625

The normal Sylow 79-subgroup gives just $(d,w,a)=(3,191,165)$ in (7).
Thus $|H|=3375=125\cdot27$, $k(H)=191$. A Sylow subgroup $S$ of order
125 in $H$ is normal since there is no $5\to3$ even with bound zero.
Let $T$ be a complement of order 27.

We use the following observations also in Section 6. A group of order $p^3$
has class number $p^3$ or $p^2+p-1$, since in the nonabelian case the
center has order $p$ and noncentral classes have size $p$. For a prime
$r\ne p$ the $r$-part of $|\operatorname{GL}_j(p)|$ is the $r$-part of
$\prod_{i=1}^j(p^i-1)$, by counting ordered bases. The Frattini argument of
Section 2 therefore bounds the order of the image of any $r$-group of
automorphisms. For a nontrivial automorphism of prime order $r$ of a group
of order $t$, its fixed subgroup has order a proper divisor $u$ of $t$
with $u\equiv t\bmod r$.

Here $k(S)=29$ or 125 and $k(T)=11$ or 27, so the trivial action fails.
The 3-part of $|\operatorname{GL}_3(5)|$ is three, hence a nontrivial
action has order three. The only possible fixed subgroup order in $S$ is
five. Its action kernel in $T$ has order nine. Formula (6) gives
$5k(T)+9(k(S)-5)/3$, never 191.

### 5.4. Order 268119

Let $P$ be the normal Sylow 31-subgroup of order $31^3$. Its complement
$H$ of order nine is abelian and acts faithfully. Indeed an action kernel
would be central and disjoint from $G'$ by projection to $H$. Thus for every
nontrivial $U\le H$, $C_P(U)$ is a proper subgroup of $P$, hence abelian
of order $1,31$ or $31^2$.

In (5) reduce modulo 31. The term $k(P)$ is 0 or $-1$ modulo 31, so the
sum of all other terms has to be $21$ or $22$ since $9\cdot5975\equiv21$.
For $H=C_9$ the sum is $8a+72b$ modulo 31 for $a,b\in\{0,1\}$. For
$H=C_3^2$ it is $8a+48b$ with $0\le a\le4$ and $b\in\{0,1\}$, since four
lines have eight generating pairs each and the whole group has 48.
Neither list contains 21 or 22 modulo 31.

### 5.5. Order 299475

The Sylow 11-subgroup $P$ is normal, of order $11^3$, and abelian by
$37331>B(299475,11)$. Write $G=P\rtimes H$, $|H|=225$. A Sylow
3-subgroup $T$ of $H$ acts trivially on $P$ since a nontrivial action would
give $3\to11$ by the argument of Section 2. In $H$ the Sylow subgroup $S$
of order 25 is normal, since there is no $5\to3$ at order 225.
The 3-part of $|\operatorname{GL}_2(5)|$ is three, so the kernel of $T$
on $S$ has order at least three. This kernel centralizes $P,S,T$ (the last
is abelian), and is disjoint from $G'$ by projection to $H/S$. This
contradicts Section 1.

## 6. The two orders with arrows in both directions and only two primes

Write $T$ for a Sylow 3-subgroup of order $3^7$, $S$ for the Sylow
$s$-subgroup with $s=11$ or $5$, and $O_r(X)$ for the largest normal
$r$-subgroup of $X$.

**Centralizer observation.** If $X$ is solvable of order divisible only by
$3,s$ and $O_s(X)=1$, put $U=O_3(X)$. Then $C_X(U)\le U$. Otherwise
$C_X(U)/Z(U)$ is a nontrivial normal subgroup of $X/Z(U)$ and contains a
minimal normal subgroup $W/Z(U)$ of $X/Z(U)$. If this is a 3-group then
$W\le U$, forcing $W\le Z(U)$. If it is an $s$-group then $W$ is the direct
product of the central subgroup $Z(U)$ and its Sylow $s$-subgroup, giving
a nontrivial characteristic Sylow $s$-subgroup of $W$ normal in $X$.
Both possibilities are impossible. Consequently a Sylow $s$-subgroup of
$X$ embeds in $\operatorname{GL}(U/\Phi(U))$, by Section 2.

### 6.1. Order $264627=3^7\,11^2$

Here $k=2483$. If $S$ is normal, its complement $T$ acts nontrivially by
Section 1. Its image has order three by the 3-part of
$|\operatorname{GL}_2(11)|$. The fixed subgroup has order one by the
divisor congruence in Section 5.3. Put $b=k(K)$ for the kernel $K$ of order
729 in $T$. Then $k=k(T)+40b$ by (6), and $b/3\le k(T)\le3b$ by (4).
Thus $121b\le3k$ and $k\le43b$, giving $58\le b\le61$. None is congruent
to $729\bmod16$.

Suppose $S$ is not normal. A normal subgroup of order 11 would be central,
since $|\operatorname{Aut}(C_{11})|=10$ is coprime to $n$. After quotienting
by it the Sylow 3-subgroup is normal, as its number divides 11 and is
$1\bmod3$. The preimage is a direct product with the central subgroup, so
$T$ is normal in $G$. Then $G/T$ is abelian of order 121, so this central
subgroup of order 11 is disjoint from $G'$, which is impossible.

We therefore have $O_{11}(G)=1$. By the centralizer observation, $S$
embeds in $\operatorname{GL}_7(3)$, which has 11-part $121$. Its Sylow
11-subgroups are cyclic since the multiplicative group of $\mathbb F_{3^5}$
acting on its additive group contains an element of order 121. Thus $S$
is cyclic. The Sylow 3-subgroup must be normal. In fact the proof of the
arrow lemma for a nonnormal $T$ would yield an elementary abelian
11-section of dimension at least two, since $3\nmid10$. All 11-subgroups
of any section of $G$ are cyclic, by the Sylow theorems and cyclicity of $S$.

Now $G=T\rtimes C_{121}$ and the action is faithful by Section 1. The
subgroup of order 11 fixes precisely nine elements of $T$, since nine is
the only proper divisor of $3^7$ congruent to it modulo 11. All nontrivial
subgroups of $C_{121}$ therefore have fixed subgroup in $T$ of order at
most nine. By (5)

$$
 121k\le 2187+(121^2-1)\,9 < 121\cdot2483,
$$

a contradiction.

### 6.2. Order $273375=3^7\,5^3$

Here $k=11231$. If $S$ is normal and $T$ acts trivially, neither 29 nor 125
divides $k$. Otherwise, as in Section 5.3, the image of $T$ has order three,
the fixed subgroup in $S$ has order five, and the kernel $K$ in $T$ has
order 729. Formula (6) gives $5k(T)+(k(S)-5)k(K)/3$. If $S$ is abelian
this is divisible by five. If $S$ is nonabelian it is $5k(T)+8k(K)$.
For abelian $T$ this is $16767$. For nonabelian $T$ it is at most
$5\cdot891+8\cdot729=10287$ by (1).

Suppose $S$ is not normal and put $B=O_5(G)$. Since $O_5(G/B)=1$, the
centralizer observation applied to $G/B$ shows $S/B$ embeds in
$\operatorname{GL}_7(3)$ whose 5-part is five. Hence $|B|=25$.

If $T$ is normal then the image of $S$ on $T$ is nontrivial and has order
five. Indeed $B$ commutes with $T$ as both are normal of coprime orders,
and trivial action would make $S$ normal. The fixed subgroup in $T$ has
order 27 by the divisor congruence. Its class number $f$ is 11 or 27. By
(6), $k=5k(T)+(k(S)-5)f$. For $k(S)=29$ or $125$ the right side is never
$1\bmod5$, whereas $11231\equiv1\bmod5$.

It remains to consider nonnormal $T$. The subgroup $TB$ is normal since
$G/B$ has a normal Sylow 3-subgroup (its number divides five and is
$1\bmod3$). The image of $T$ on $B$ has order three by the linear
group bound, since trivial action would make $T$
characteristic in $TB$. Its kernel $U=C_T(B)$ has order $3^6$ and is
normal in $G$, since $U=O_3(TB)$. Indeed $U$ is normalized by $T$ and
centralized by $B$, and every normal 3-subgroup of $TB$ lies in $T$ and
commutes with $B$. Thus $N=U\times B$ is normal, and $G/N$ is cyclic of
order 15. Also $SU$ is normal, since $G/U$ has order $3\cdot125$ with
normal Sylow 5-subgroup. The action of $S$ on $U$ is nontrivial, else $S$
would be characteristic in $SU$. Its image has order five as $B$ commutes
with $U$.

Apply (3) to $N$. The product decomposition identifies its classes with
pairs of classes of $U,B$, and both factors are $G$-invariant. The order
three subgroup of the quotient fixes only the identity in $B$ by the
divisor congruence. The order five subgroup fixes at most nine $U$-classes
since the image of $S$ on $U$ has order five, its fixed subgroup has order
nine and the action is coprime. Thus $f_3\le729$, $f_5\le9\cdot25$ and
$f_{15}\le9$. No coprimality is assumed on the other factor. We get

$$
 15k\le729\cdot25+8\cdot729+24\cdot9\cdot25+192\cdot9
      =31185<15\cdot11231.
$$

This rules out the last order. Sections 1 to 6 prove the claimed negative
answer to 20.52.

## 7. Minimality and the limits of the cyclic construction

Conjugacy classes of direct products are products of classes. Thus taking
the product with a cyclic group of odd order $d$ multiplies the deficiency
by $d$. To cover $0<m<16384$ it suffices to realize $m=2^j$ for
$0\le j\le13$. We give the checks from
[Ferudun, Table 1](https://eulersolve.org/papers/kou-20-52/) so the
minimality claim is reproducible without a group library.

For $j\notin\{6,8,10\}$ in that range take $x=1+6\cdot2^j$. Each exact prime
power $p^b\Vert x$ has $3\mid p^b-1$, verified by trial division. On the
product of additive groups of fields of these orders, a generator of $C_3$
acts by multiplication by an element of order three in each field. Formula
(7) gives $3x-(3+(x-1)/3)=16\cdot2^j$.

* For $j=6$ take $(\mathbb F_3^2\times C_{43})\rtimes C_3$. The generator
  acts by $(x,y)\mapsto(-y,x-y)$ and by a scalar of order three modulo 43.
  It fixes three elements of the kernel. By (4) the order and class number
  are 1161 and 137.
* For $j=8$ take $(C_7\rtimes C_3)\times(C_{67}\rtimes C_3)$ with free
  actions off zero. The order and class number are 4221 and 125.
* For $j=10$ take $(C_3\wr C_3)\times(C_{41}\rtimes C_5)$ with regular
  permutation of three base coordinates and a free scalar action off zero,
  respectively. The factors have $(81,17)$ and $(205,13)$ by (4) and (7).
  Their product has $(16605,221)$.

All these groups have odd order and positive deficiency. This proves
minimality. The counterexample does not exclude other $m$ with
$v_2(m)=14$.

### 7.1. Exact criterion for an abelian normal subgroup of index three

For this familiar construction one can locate the arithmetic obstruction
precisely. Compare [Ferudun, Lemmas 2.5 and 2.7](https://eulersolve.org/papers/kou-20-52/).
Call a positive integer admissible here if each prime $p\equiv2\bmod3$
occurs to an even exponent. For $D=2^{j+4}$ the existence of a witness
with an abelian normal subgroup of index three is equivalent to at least
one of

$$
 X_1=1+3\cdot2^{j+1},\qquad X_3=1+2^{j+1}
$$

being admissible. In fact (4) with $Y$ abelian gives
$D=8(|Y|-f)/3$, where $f$ is the number of fixed elements of the
quotient on $Y$. Since $f\mid|Y|$, we have $f\mid3\cdot2^{j+1}$ and
$f\in\{1,3\}$. Thus $|Y|/f=X_f$. On each Sylow subgroup for $p\ne3$
the action fixes only the identity, so its order is $1\bmod3$ by
orbits. This proves necessity, including for nonsplit extensions.

Conversely, an admissible factor prime to three admits a product of the
field actions used above. For $X_1$ this suffices. For $X_3=3^b m$
with $3\nmid m$, also take the additive group of
$\mathbb Z[\omega]/(1-\omega)^{b+1}$ where $\omega$ is a primitive
cube root of unity. Multiplication by $1-\omega$ has determinant three
over the integers, so this group has order $3^{b+1}$ and multiplication
by $\omega$ fixes precisely the three elements in
$(1-\omega)^b/(1-\omega)^{b+1}$. On taking the product with the order-$m$
part and forming the semidirect product with $C_3$ we obtain the
required difference. Positive deficiency ensures nonabelianity.

The table gives primes occurring to exponent exactly one, each
$2\bmod3$. It suffices to check divisibility by the prime and failure
of divisibility by its square.

| $j$ | In $X_1$ | In $X_3$ |
|---:|---:|---:|
| 14 | 5 | 11 |
| 34 | 5 | 11 |
| 64 | 29 | 11 |

An odd cyclic complement acting freely away from zero on an abelian
kernel gives $D=(|Y|-1)(h^2-1)/h$ for complement order $h>1$.
Since $h\mid |Y|-1$, a pure power of two forces both $h-1$ and $h+1$
to be powers of two, hence $h=3$. This explains the obstruction to
the simplest constructions. Only the argument in Sections 1 to 6
rules out **every** odd-order group at $j=14$.
