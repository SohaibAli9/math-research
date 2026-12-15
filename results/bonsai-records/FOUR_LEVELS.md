# Reconstruction of trees of height at most four

**Theorem.** Every rooted tree of height at most four is distinguished
by the commutative record symmetric function from every rooted tree.
Height counts vertices on a longest path starting at the root.

More generally, suppose $F$ is a rooted forest of height at most three
and $G$ is arbitrary. Insert them separately into the same exterior as
in Section 8 of [the main proof](PROOF.md). At each step take a union
with a common side forest and add one root. After any positive number
$a$ of steps, equality of $R$ implies that $F$ and $G$ are isomorphic.
The theorem takes one step and no side forest. Factorization also yields
the corresponding conclusion for forests whose components have height
at most four.

We use (1), (19), (28) to (30), and the connected selections of
Sections 12 and 13 of the main proof. The argument uses no computation.

## 1. Recovering all ancestor pairs and the height restriction

Write $n$ for the common order of the final trees. Their descendant
subtree counts agree by Section 6. The orders of $F,G$ agree, say
$m\le n-1$. Subtree sizes in the exterior are unchanged, so the
counts $N_i$ also agree in $F,G$. For $1\le i<j<n$, let $C_{i,j}$
count size-$i$ descendant subtrees strictly inside size-$j$ descendant
subtrees in the inserted forest. Set $D_{i,j}=C_{i,j}(G)-C_{i,j}(F)$.
These are also the changes for pairs of proper subtrees in the final
trees. Indeed, any ancestor outside that contains part of the insertion
contains all of it, and its counts of inner sizes agree.

For each $j$,

$$
 \sum_{i<j}D_{i,j}=0
 \tag{1}
$$

because the sum of the $C_{i,j}$ is $(j-1)N_j$. For $i+j\ge n$ we
have $D_{i,j}=0$, since the two proper subtrees cannot be disjoint
and every pair must be nested.

### A consequence of equal record means

Consider the integer

$$
 E=\sum_{i<j}(i-1)D_{i,j}
   =\sum_{v\in G}(s_v-1)d_v-\sum_{v\in F}(s_v-1)d_v .
 \tag{2}
$$

Here depths are measured inside each forest. The second equality
counts strict ancestors and uses equality of the size counts.
We have $E\ge0$, with $E=0$ forcing $G$ to have height at most three.

Indeed the mean record counts agree, giving equal shifted sums
$\sum_v1/(a+d_v)$ on $F,G$. For either forest (37) of the main proof
writes this sum as $m/(a+1)-\sum_v(s_v-1)\phi(d_v)$ with
$\phi(d)=1/((a+d)(a+d+1))$. This function is strictly convex and
strictly decreasing. Its secant through 1 and 2, of slope $c<0$,
is a lower bound at positive integers, strict outside $\{1,2\}$.
All internal vertices of $F$ lie at depths one or two. Comparing
the weighted sums for $G$ and $F$ therefore gives $0\ge cE$, with
equality only if every internal vertex of $G$ is also at depth one
or two.

### Weights for three blocks

In the difference of $nR$ for the final trees, a variable $D_{u,v}$
with $u<v$ contributes at ordinary degree three

$$
 \frac{D_{u,v}}{(n-u)(n-v)} p_u p_{v-u} p_{n-v}
 -
 \frac{D_{u,v}}{n-u-v}
 \left(\frac1{n-u}+\frac1{n-v}\right)p_u p_v p_{n-u-v}.
 \tag{3}
$$

Omit zero $D_{u,v}$ throughout, so $u+v<n$. For nested cuts the inner
piece must be removed first. For incomparable cuts either order is
possible, and the number of incomparable pairs changes by $-D_{u,v}$.
This proves (3) by the pruning recursion. Two initial subtrees of
equal size are necessarily incomparable and their number of pairs is
fixed. Formula (3) counts the original pairs directly, so no extra
factor is inserted when the resulting sizes have repetitions.

### The first rows are forced

Suppose some $D$ is nonzero. Let $J$ be the greatest outer size with
a nonzero entry and set $s=n-J$. Equation (1) shows there must be a
nonzero entry with inner size at least two, so $s\ge3$.

Induct upwards on $k<\min(J,s)$. For $i<k-i$ the coefficient of
$p_i p_{k-i}p_{n-k}$ gives

$$
 \frac{D_{i,k}}{n-i}+\frac{D_{k-i,k}}{n-k+i}=0 .
 \tag{4}
$$

Indeed $n-k>J$ cannot be a changed initial subtree size, and the term
from the pair $i,k-i$ is zero by the induction hypothesis. For $i=k-i$
there is only one possible changed nested term, forcing $D_{i,k}=0$.

For $i<k-i$ write $n=qk+r$ with $1\le r\le k$. Then
$N_k\le q$. A size-$k$ subtree can contain at most one subtree of
size $k-i>k/2$. If $D_{k-i,k}$ were nonzero its absolute value would
be at least

$$
 \frac{n-k+i}{\gcd(n-i,n-k+i)}
 \ \ge\ \frac{n-k+i}{k-2i}\ >\ q-1.
$$

It would have to equal $q$. Both forests would have $q$ size-$k$
subtrees. In one forest each contains a size-$(k-i)$ subtree, and in
the other none does. In the latter at least $q$ disjoint size-$(k-i)$
subtrees must therefore fit outside the $q$ size-$k$ subtrees in at
most $r-1$ vertices. For $q\ge2$ this is impossible since
$q(k-i)>k$. For $q=1$ it requires $n-k-1\ge k-i$, in which case the
displayed lower bound is greater than one. This proves that (4) has
only the zero solution.

### When a changed outer size exceeds half the order

Assume $J>s$. There is just one subtree of size $J$. Every subtree
of order in $[s,J)$ must be inside it. In $F$ each such subtree must
be rooted at a child of the size-$J$ vertex since $F$ has height at
most three and $s\ge3$. Consequently these subtrees are disjoint in
$F$, and $D_{i,k}\ge0$ for $s\le k<J$ and $i\ge2$.

Put $W=\sum_{s\le k<J} kN_k$. If $W=0$ only row $J$ can change,
a case treated below. Suppose $W>0$. First sum the coefficients of
(3) over all triples with every part at least $s$. Only $u\ge s$
can contribute, and $v=J$ is then impossible. If $D_{u,v}>0$ in
this range, both sizes occur in $F$ as disjoint subtrees of the
size-$J$ subtree. Hence $u+v\le J-1$, so the negative term of (3)
is included. Its magnitude exceeds that of the positive term even
if the latter is also included. Since all the differences considered
are nonnegative and the sum must be zero, all such entries vanish.

Now suppose $D_{i,J}<0$ for some $i\ge2$. Necessarily $i<s$. In $F$
there is a size-$i$ subtree inside the size-$J$ subtree. It is disjoint
from the subtrees counted in $W$, again by height, so $i+W\le J-1$.
Sum the coefficients of triples with one part $i$ and both others at
least $s$. Only $u=i$ in (3) can contribute, by the previous paragraph.
For $v=J$ only the first term is included, since $J-i\ge s$ and
$s-i<s$. It is strictly negative. For $s\le v<J$ with a nonzero
entry we have $v\le W$ and $i+v\le J-1$, so the negative term is
included and dominates any positive term. This contradicts zero sum.

We have proved $D_{i,k}\ge0$ for every $i\ge2$. Sum all degree-three
coefficients. The weight multiplying $D_{i,k}$ after summation is

$$
 -\frac{n}{(n-i)(n-k)(n-i-k)},
$$

strictly decreasing in $i$ on the eligible range. By (1) each
nonzero row then contributes a strictly negative sum, a contradiction.

### A single remaining row

It remains to consider when only row $J$ can change. If $s\ne J$,
the two terms in (3) for $v=J$ cannot contribute to the same monomial.
Only the second contains a part $J$. A nonzero $D_{i,J}$ satisfies
$i<\min(s,J)$. The first term must cancel with the one from
$D_{J-i,J}$, and the second must cancel with the one from
$D_{s-i,J}$. If a complementary index is out of range, or is the
original index itself, that cancellation is impossible. The finite
nonempty support would thus be invariant under both reflections
$i\mapsto J-i$ and $i\mapsto s-i$. Their composition is a nonzero
translation. This is impossible.

If $s=J$, then $n=2J$. At $p_J p_i p_{J-i}$ the two terms of (3)
combine to the coefficient $-n/(J(n-i)(J-i))$ times $D_{i,J}$.
Thus $D_{J/2,J}=0$ if $J$ is even. For $i<J/2$ put
$e_i=D_{J-i,J}$ and obtain

$$
 D_{i,J}=-\rho_i e_i,\qquad
 \rho_i=\frac{(2J-i)(J-i)}{(J+i)i}.
$$

The unique subtree of size $J$ can contain at most one subtree
of any fixed order greater than $J/2$, so $|e_i|\le1$. If $e_i$
is nonzero, $\rho_i$ must be a positive integer no greater than
$\lfloor(J-1)/i\rfloor$ by disjointness. Write $(J-i)/i=u/v$ in
lowest terms, with $u>v$. Then

$$
 \rho_i=\frac{u(2u+v)}{v(u+2v)}>u/v.
$$

Integrality forces $v\mid 2$, since $u$ and $v$ are coprime. If
$v=1$ the upper bound is $u$, a contradiction. If $v=2$, then $u$
is odd and $u+4$ must divide $u(u+1)$. But $u+4$ is coprime to $u$
and can divide $u+1$ only if it divides 3, impossible for $u\ge3$.
Thus every $e_i=0$. This half-size argument does not use a height bound.

We conclude that all ancestor-pair counts agree. Now $E=0$, so $G$
also has height at most three. For every $j\ge2$ the number $b_j$ of
components of order $j$ in either forest is
$N_j-\sum_{w>j} C_{j,w}$, since a nonroot internal vertex has just
one proper ancestor in a forest of height at most three.

## 2. Reducing larger selections to two equal large branches

In the two inserted forests, connected selections
of internal vertices of size at least two are stars, consisting of a
branch root of some order $k$ and $q\ge1$ selected children, each of
order at least two. The counts for $q=1$ agree by Section 1. Suppose
$q\ge2$ is the smallest number of selected children for which a count
differs. Then the difference $Z_{q+1}$ in (34) of the main proof
survives only if it is killed by $\mathcal J_n$.

For fixed $k$, encode each size-$k$ branch by the vector $a$ whose
entry $a_i$ counts its child subtrees of size $i\ge2$. These subtrees
are stars and the number of leaf children is determined by the order.
Counts of selections of $j$ internal children are the degree-$j$
coefficients of

$$
 \sum_{\text{branches of size }k}\prod_{i\ge2}(1+z_i)^{a_i}.
$$

Here $b_k$ agrees by Section 1. If $b_k<q$, the known terms through degree
$q-1$ determine the entire multiset of these vectors. Indeed substitute
$z_i=\exp(t X_i)-1$ formally through degree $b_k$ to get the first
$b_k$ power sums of the linear forms $\sum_i a_iX_i$. Newton's
identities determine their monic root polynomial, and factorization
in the polynomial ring recovers the multiset. Thus every outer size
with a differing selection must have $b_k\ge q$.

If all such outer sizes are at most $n/3$, (36) in the main proof
separates the star columns by greatest weight. The new marker is
larger than every part appearing in any differing column. This rules
out $q\ge3$, since $b_k k\le n-1$. There remains only $q=2$ with two
size-$k$ branches for some $k>n/3$. Put $d=n-2k$, so $1\le d<k$.
Every other differing outer size $l$ satisfies $2l\le d-1$. Its
projected monomials have a part of size at least
$n-(2l-1)\ge2k+2$. All monomials from outer size $k$ have every part
at most $k+d<2k+2$, as made explicit below. Thus size $k$ must
separately give zero after projection.

## 3. Four blocks separate those two branches

Put $H_i(y)=(y^i-1)/i$. For a pattern of outer size $k$ and two
selected internal children of sizes $i,j$, (33) gives the symmetric
bilinear expression

$$
 \mathcal B(A_i,A_j)=
 \mathcal P_k(A_i A_j)
 -A_i\mathcal P_k(A_j)-A_j\mathcal P_k(A_i)
 + A_i A_j\mathcal P_k(1),
 \qquad A_i=H_i p_i-H_1p_1 .
 \tag{5}
$$

This also follows by taking the squarefree coefficient in the
two child variables of the logarithmic derivative used in (36).
The two selected vertices are distinct even when their sizes agree.

Let $e_{ij}$ be the differences of the selection counts for
$2\le i\le j$ with $i+j<k$. Define $b_{uv}$ by the polynomial identity

$$
 \sum_{u\le v} b_{uv} z_u z_v
   = \sum_{i\le j} e_{ij}(z_i-z_1)(z_j-z_1).
 \tag{6}
$$

Write $b_{vu}=b_{uv}$ when referring to an unordered pair. Possible
indices satisfy $u,v\ge1$ and $u+v<k$. By bilinearity the combination
of (5) in question is $\sum_{u\le v} b_{uv}\mathcal B(H_up_u,H_vp_v)$.
Under $\mathcal J_n$ its contributions from a pair $u,v$ have the
following parts, with each row interpreted as an unordered multiset.

| Term of (5) | Four parts |
|---|---|
| First | $u,v,k-u-v,k+d$ |
| Second | $u,v,k-v,k+d-u$ |
| Third | $v,u,k-u,k+d-v$ |
| Last | $u,v,k,k+d-u-v$ |

All these four signed contributions have strictly positive absolute
weights before multiplication by $b_{uv}$. For $y>1$ each $H_i$ is
positive, and on a term whose polynomial coefficient is $P(y)$ the
coefficient operation in (29) equals
$y^k\int_1^y t^{-k-1}P(t)\,dt$. The final integral (30) preserves
strict positivity. All terms have weight below $n$ before that final
operation. For the last term this follows from $u+v<k$.

Consider the second row, with the ordered choice $u$ outside the
operator and $v$ inside. Take $u\ne d$. The row contains neither $k$
nor $k+d$, so can cancel only with another second or third row. Such
a row splits into a pair summing to $k$ and a pair summing to $k+d$.
This split of values is unique. Two pairs summing to $k$ cannot be
disjoint, and if they overlap, their other values agree.
Consequently the only possible different pairs of indices that can
supply this monomial are

$$
 (u,k-v),\quad (k+d-u,v),\quad (k+d-u,k-v).
$$

The last violates the strict sum bound $u+v<k$ for admissible pairs.
The first is admissible only if $u<v$, the second only if $u>v+d$.
A coincident pair cannot cancel its own contribution since the two
middle rows have the same sign. In particular $b_{uu}=0$ for $u\ne d$.

Now fix $u\ne d$ and consider the finite set of $v>u$ with
$b_{uv}\ne0$. The necessary cancellation just proved gives a
fixed-point-free involution $v\mapsto k-v$ on this set. In particular
its size is even. For each of its members $v\ne d$, take the other
ordered choice in the table. It must have $v>u+d$, and the necessary
partner is $k+d-v>u+d$. This is a fixed-point-free involution on the
same set with $d$ removed. Both cardinalities are even, so $d$ was
absent to begin with. The two reflections on the entire set compose
to a nonzero translation, and the set must be empty.

The only coefficients that could remain in (6) thus have an index
$d$. Every first partial derivative of its right hand side vanishes
at $z_i=1$ for all $i$. Applying this first to each variable other
than $z_d$ and then to $z_d$ makes all remaining coefficients zero.
The coefficients of $z_i z_j$ with $i,j\ge2$ are exactly $e_{ij}$,
a contradiction.

All connected selection counts therefore agree. Their reconstruction
in Section 12 of the main proof recovers the inserted forest.
