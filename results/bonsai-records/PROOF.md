# Record distributions of rooted forests

These are partial results on Conjectures 6.13 and 6.8 of
[Lillo and Rosas, v1](https://arxiv.org/abs/2612.18870v1).
No formal verification is claimed.

The standalone arguments for [three levels using only record counts](THREE_LEVELS.md),
[four levels using the commutative invariant](FOUR_LEVELS.md), and
[eventual reconstruction for any fixed branch bound](EVENTUAL.md)
are in separate notes. The shared formulas, component tests and
placement arguments are given below. The largest numerical bounds
are in Sections 8, 15 and 16.

## Notation and two recurrences

Write $B(F)$ for the tree obtained by putting a new root over the
forest $F$. Write $P_j$ for a path of $j$ vertices rooted at an end,
with $P_0$ empty. Forest multiplication means disjoint union. Let $s_v$
be the order of the descendant subtree at $v$ and $d_v$ the number
of vertices on the path from its component root to $v$, inclusive.
Put $N_i(F)=\#\{v:s_v=i\}$. Define

$$
 R_F=\mathbb E\,p_{\lambda(L)},\qquad Q_F(t)=R_F\big|_{p_i=t}.
$$

Here $\lambda(L)$ lists the sizes of components after cutting above
each nonroot record. A vertex is a record when its label is the maximum
on its root path. The power sums are algebraically independent over
$\mathbb Q$. Both invariants are multiplicative, with value 1 for the
empty forest. Both see the order $n$, since an increasing labeling
exists and gives $t^n$ in $Q_F$. Thus $n!Q_F$ and $Q_F$ carry exactly
the same distinguishing information.

Conditioning on the position of the maximum gives, for $n>0$,

$$
 n R_F=\sum_{v\in F}p_{s_v}\,R_{F\setminus T_v}.
 \tag{1}
$$

The whole subtree $T_v$ is then one block and the remaining relative
order is uniform. This is the paper's pruning recursion.

Assign independent uniform $[0,1]$ labels. Their ranks are a uniform
labeling. Let $f_F(x,t)$ count only records with label above $x$, as
a probability generating function. The empty forest has polynomial 1,
disjoint unions multiply, and conditioning on the new root label gives

$$
 f_{B(F)}(x,t)=x f_F(x,t)+t\int_x^1 f_F(u,t)\,du,\qquad
 Q_F(t)=f_F(0,t).
 \tag{2}
$$

Below threshold the root leaves threshold $x$ in force. Above threshold
it contributes $t$ and raises the threshold to its own label. This
threshold method appears in Section 8(a) of the paper. All integrals
below are polynomial identities over the rationals.

## 1. Keeping the threshold gives complete reconstruction

For any rooted forest, $f_F(x,0)=x^{|F|}$ since the maximum above threshold,
if one exists, is a record. For any tree $T$ of order $n>0$,
$[t] f_T(0,t)=1/n$ since the root must have the maximum. Thus as a
polynomial in $x$ over $\mathbb Q[t]$, $f_T$ has degree $n$, is
Eisenstein at $t$, and has content 1 because $f_T(1,t)=1$. It is
irreducible in $\mathbb Q[t,x]$. The same normalization fixes its unit.

Consequently $f_F$ determines the multiset of threshold polynomials
of the components. Moreover,

$$
 [x^{i+1}] f_{B(F)}=(1-t/(i+1))[x^i]f_F.
 \tag{3}
$$

All these multipliers are nonzero in $\mathbb Q(t)$. Descending by
order recovers every child forest. Thus two nonisomorphic forests
cannot have identical bivariate threshold polynomials. Any collision
in 6.13 must use the final evaluation at zero.

For a second useful specialization,

$$
 [t] f_F(x,t)=\sum_{v\in F}\frac{x^{n-s_v}-x^n}{s_v}.
 \tag{4}
$$

Exactly one record above threshold at $v$ requires all vertices outside
$T_v$ to lie below threshold, and the maximum inside $T_v$ to occur at
$v$ above threshold. This proves (4), including the singleton case.

## 2. A common stem

Let $a\ge 1$ and write $(z)_b=z(z+1)\cdots(z+b-1)$, with $(z)_0=1$.
Define $H_F(a,t)=a\int_0^1 x^{a-1}f_F(x,t)\,dx$. Applying (2) inside
this integral and changing the order of integration gives

$$
 H_{B(F)}(a,t)=\frac{a+t}{a+1} H_F(a+1,t),\qquad
 Q_{B^a(F)}(t)=\frac{(t)_a}{a!} H_F(a,t).
 \tag{5}
$$

In particular $Q_{P_a}=(t)_a/a!$. Suppose $F,G$ are nonisomorphic
forests of the same order $m$. The common prefactor cancels in (5).
For $c_i(t)=[x^i]\,(f_F-f_G)$, equality requires

$$
 \sum_{i=0}^m \frac{c_i(t)}{a+i}=0.
 \tag{6}
$$

At least one $c_i$ is nonzero by Section 1. Clearing denominators
and substituting $a=-i$ for that index shows that the numerator is a
nonzero polynomial. Its degree in $a$ is at most $m-1$ since
$\sum_i c_i(t)=0$. Hence each such pair has at most $m-1$ positive
integer stem lengths at which a collision is possible.

There is also a uniform, if large, bound. Set

$$
 A_F(j,k)= j! [y^j z^k] f_F(1+y,-z).
$$

The empty forest has only $A(0,0)=1$. Entries outside $0\le k\le j\le m$
are zero. Grafting and multiplication give

$$
 A_{B(F)}(j,k)=A_F(j,k)+j A_F(j-1,k)+A_F(j-1,k-1),
 \tag{7}
$$
$$
 A_{FG}(j,k)=\sum_{h,l}\binom jh A_F(h,l) A_G(j-h,k-l).
 \tag{8}
$$

These identities follow by substitution into (2). In particular all
entries are nonnegative integers. More explicitly,

$$
 \sum_k A_F(j,k)z^k
 =j!\sum_{\substack{S\subseteq V(F)\\ |S|=j}}
       \prod_{v\in S}\left(1+\frac{z}{|S\cap T_v|}\right).
 \tag{9}
$$

In a graft, a subset containing the new root has one extra factor
$1+z/j$, and a subset omitting it is unchanged. For products the
subsets split independently. This proves (9) by induction. It implies

$$
 A_F(j,k)\le \frac{m!}{(m-j)!}\binom jk.
 \tag{10}
$$

Expanding the integral in (5) at $x=1$ gives

$$
 [t^k] H_F(a,t)=\sum_{j=0}^m
       \frac{(-1)^{j+k} A_F(j,k)}{(a+1)_j}.
 \tag{11}
$$

Choose a column $k$ with a difference, then the least $j$ in this
column with a difference. After scaling by $(a+1)_j$, that first
difference has absolute value at least one. With
$D=m!\binom m{\lfloor m/2\rfloor}$, the remaining absolute sum is less
than $D\sum_{i\ge1}(a+1)^{-i}=D/a$ because the sum is finite. Thus
$a\ge D$ always suffices for distinction. This conclusion requires
no computation.

### Exact common-stem computation

For **all** $m\le18$ and **every** $a\ge1$, the map
$F\mapsto Q_{B^a(F)}$ distinguishes rooted forests of order $m$.
The cases $m=0,1$ are trivial. The finite calculation for the other
orders uses (11) as follows.

Put $N=m+a$ and $E_{jk}=A_F(m-j,m-j-k)$ for $j+k\le2$. The highest
three coefficients in $t$ of $(a+1)_m H_F(a,t)$ are

$$
 E_{00},\qquad N E_{10}-E_{01},\qquad
 N(N-1)E_{20}-NE_{11}+E_{02}.
 \tag{12}
$$

The C++ test groups by $E_{00}$, compares the affine expressions
and then the quadratics. It retains all possible integer $N>m$, or
a symbolic case if all three expressions agree identically. For a
unique linear candidate it can reject a nonzero quadratic residue
modulo $2^{64}$. All possible ties go to an exact check.

For a fixed $N$, the first two additional tests are equality of
$\sum_v 1/(N-m+d_v)$ and of $\sum_v 1/(N-s_v)$ on the two forests.
These follow from the record mean and (4), respectively. The final
test is (6) coefficient by coefficient. Each test has the form
$\sum_r b_r/(N-r)=0$ with $r\le m$. In a symbolic case the first
nonzero equation has a nonzero numerator by evaluation at its poles.
Factoring the numerator over the integers lists all possible integer
roots. Each surviving root must satisfy every subsequent equation.
All 48,167 candidates, including 547 symbolic rows, were rejected.
The scope requires a common stem. It does not compare an arbitrary
tree against all trees of the same total order.

## 3. Connected trees with at most two leaves

A two-leaf rooted tree is uniquely $B^a(P_b P_c)$ for $a\ge1$ and
$b\ge c\ge1$. Here $a$ includes the branching vertex. The real roots of its record
polynomial are precisely the following numbers, each with multiplicity one.

$$
 0,-1,\ldots,-(a-1),\qquad -(a+c),\ldots,-(a+b-1),
 \tag{13}
$$

where the second list is empty for $b=c$. Hence the first missing
root $-a$ recovers $a$ and the remaining list gives $b-c$. The degree
gives $a+b+c$. A path has no missing root among $0,-1,\ldots,-(n-1)$.
This proves 6.13 within the class of connected trees with at most
two leaves.

### Proof of the root pattern

Write $f_b(x)=f_{P_b}(x,t)$. We use the formal generating function

$$
 \sum_{b\ge0} f_b(x)z^b=(1-z)^{-t}(1-zx)^{t-1}.
 \tag{14}
$$

Indeed (3) gives its coefficients in positive $x$ degree by induction
and at $x=0$ it agrees with the path formula in (5).

For fixed $a\ge1$ use the scalar product with weight $x^{a-1}$ on
$[0,1]$. Define polynomials

$$
 J_k(x)=\frac{x^{1-a}}{k!}\frac{d^k}{dx^k}
           \left[x^{a+k-1}(x-1)^k\right].
$$

Their degree is $k$ with leading coefficient $\binom{a+2k-1}k$.
Integrating by parts $k$ times shows orthogonality to all degrees less
than $k$. Each boundary term vanishes by the endpoint zero orders.
The same calculation against $J_k$ gives squared norm $1/(a+2k)$
by the beta integral.

Let $D_{b,k}=\int_0^1 x^{a-1} f_b(x) J_k(x)\,dx$. It vanishes when
$b<k$. For $b\ge k$ we have

$$
 D_{b,k}=\binom bk\frac{(a+k-1)!}{(a+b+k)!}
            (1-t)_k (a+k+t)_{b-k}.
 \tag{15}
$$

To see this, integrate (14) against $J_k$ using the same integrations
by parts. Substitution $u=x(1-z)/(1-zx)$ gives

$$
 \sum_b D_{b,k}z^b
 =\frac{(1-t)_k z^k}{k!}
   \int_0^1 \frac{u^{a+k-1}(1-u)^k}
                     {(1-z(1-u))^{a+k+t}}\,du .
$$

One can take real $z$ near zero and then compare Taylor coefficients.
The coefficient of $z^{b-k}$ in the integral is
$(a+k+t)_{b-k}/(b-k)!$ times the beta integral of
$u^{a+k-1}(1-u)^b$. This is (15).

Expand the two path polynomials in the orthogonal basis. Equations
(5) and (15) yield

$$
 Q_{B^a(P_bP_c)}(t)=
 \frac{(t)_a(t+a+c)_{b-c}}{(a-1)!}
 \sum_{k=0}^c
 \frac{(a+2k)\binom bk\binom ck (a+k-1)!^2}
      {(a+b+k)!(a+c+k)!}
 \left((1-t)_k(t+a+k)_{c-k}\right)^2 .
 \tag{16}
$$

The sum is strictly positive on the real axis. Its first and last
squares cannot both vanish, since the roots of $(t+a)_c$ are negative
and those of $(1-t)_c$ are positive. This proves (13).

## 4. Forests of paths, stars and paths with one added leaf

The following three types can be mixed in arbitrary multiplicities
and at arbitrary orders. The invariant $Q$ is injective on the
resulting forests.

* Paths rooted at an end.
* Stars rooted at the center.
* Trees $B^a(P_b P_1)$ with $a,b\ge1$.

The star $S_n$ of order $n$ has $Q_{S_n}=t(1+t+\cdots+t^{n-1})/n$
by conditioning on the root rank. The third type, with $n=a+b+1$, has

$$
 Q_{B^a(P_b P_1)}(t)=
 \frac{(t)_{n-1}}{n!(t+a)}\,
 \left((b+1)t^2+2at+a(a+b)\right).
 \tag{17}
$$

For instance substitute $f_1=t+(1-t)x$ into (5) and use
$H_{P_b}(a,t)=(t+a)_b/(a+1)_b$. The denominator $t+a$ cancels.
The displayed quadratic has negative discriminant and is irreducible
over $\mathbb Q$. After making it monic, its linear coefficient
determines $r=a/(b+1)$ and its constant coefficient is $r(a+b)$.
These determine both parameters.

Only $(a,b)=(1,1)$ overlaps a star factor. Indeed a nonreal pair of
roots of unity has product 1, forcing $a(a+b)=b+1$, so $a=1$. Then
the linear coefficient $2/(b+1)$ must be an integer because the
monic minimal polynomial of a root of unity has integer coefficients.
This gives $b=1$ and the tree is $S_3$ itself. Thus all third-type
components other than $S_3$ can be read off and divided out. For
$n\ge3$ the multiplicity at a primitive $n$th root of unity now counts
stars of order divisible by $n$. Descending from the maximum possible
order recovers the star counts. The remaining factors are paths,
including stars of order one and two. Multiplicity at $-j$ counts
remaining paths of order greater than $j$ for $j\ge0$. This recovers
the whole forest.

## 5. How the bounded-component test certifies unbounded forests

For a fixed finite set $\mathcal T$ of tree types, take one column per
tree in the matrix whose rows are primitive irreducible polynomials in
$\mathbb Z[t]$ with positive leading coefficient. Use the multiplicity
of each factor of $|T|!Q_T$ as its entry. Discard constant factors.

A dependence over $\mathbb Q$ can be cleared to a nonzero integer
dependence. Splitting it into positive and negative parts gives two
products of $Q_T$ with the same factor multiplicities. Since each
$Q_T(1)=1$, the products are equal, and the two forests have distinct
component multisets. Conversely a collision produces precisely such a
dependence after common components cancel. Thus full column rank is
equivalent to injectivity on **all** forests with components from
$\mathcal T$.

The small check builds integer record counts independently by (1) and
performs exact sparse elimination through order 15. The streaming check
uses (7) and (8) to produce the coefficients of $n!Q_{B(F)}$ for
$n=|F|+1$ by

$$
 [t^{k+1}] n!Q_{B(F)} =
    \sum_{j=0}^{n-1}(-1)^{j+k}\frac{n!}{(j+1)!}\,A_F(j,k).
 \tag{18}
$$

This follows by integrating the expansion in (7) from 0 to 1.
The entire calculation in (18) may be done modulo $2^{64}$ because
all operations are additions and multiplications by integers, and
the true answer lies between 0 and $20!<2^{64}$ for $n\le20$.

Order the nonconstant factors first by degree, breaking ties by a
fixed coefficient order. Among columns with a largest factor of degree
greater than eight, distinct largest factors suffice. In a hypothetical
dependence involving these columns, the greatest of their largest
factors would occur in just one participating column. For the other
columns, the program uses exact sparse elimination over the rationals,
since their leading factors can repeat. The two tests together establish
full rank when they pass. The run sizes and checks are recorded in the
audit.

## 6. Recovering every fringe size from the commutative invariant

For a tree $T$ of order $n$, $R_T$ determines every $N_i(T)$. For
$1\le i<j$ and $i+j=n$, (1) gives

$$
 n[p_i p_j]R_T=\frac{N_i}{j}+\frac{N_j}{i}.
 \tag{19}
$$

If $i=j=n/2$, the right side is instead $N_i/i$, counting the choice
of the first subtree only once. Also $N_n=1$.

Subtrees of the same size are disjoint, and proper subtrees omit the
root. Thus $N_j\in\{0,1\}$ for $j>n/2$, and
$0\le N_i\le\lfloor(n-1)/i\rfloor$. For two possible solutions of (19),
the smaller-size counts must differ by $j/i$. This is an integer
only if $n=mi$ for some integer $m\ge3$. Then the only ambiguous pairs
$(N_i,N_j)$ are $(m-1,0)$ and $(0,1)$.

In the first case cutting off the $m-1$ disjoint size-$i$ subtrees
leaves a connected trunk of order $i$. Repeated use of (1) therefore
gives $[p_i^m]R_T>0$. In the second case the very first pruning of
size $i$ is impossible, so that coefficient is zero. This resolves the
ambiguity. The argument includes $i=1$, and $n=1$ needs no prunings.

For a forest one can recover the multiset of the profiles of its
components, each together with its own $R_T$. Indeed each $R_T$ of
order $n$ has the form $p_n/n$ plus a polynomial in smaller power
sums. It is irreducible by linearity in $p_n$ with a constant nonzero
leading coefficient. This is the factorization of Theorem 6.4 in the
paper. In particular any class recognized against all trees from
$R_T$ below also permits arbitrary forests of those tree types.

### A consequence for branch shapes

A branching vertex means a vertex with at least two children. Every
rooted tree with at most one branching vertex is distinguished by $R$
from **every** rooted tree.

We first prove a general inequality for any forest $F$. For every
integer $k\ge1$,

$$
 \sum_{v}(d_v-k)_+\ \le\ \sum_{v}(s_v-k)_+.
 \tag{20}
$$

The left counts ancestor-descendant pairs at distance at least $k$.
At a fixed ancestor $u$, if any such descendant exists, at least
$k$ vertices of $T_u$ are at smaller distance from $u$. This proves
the inequality by summing. The two sums of unshifted sizes and depths
agree by counting weak ancestor pairs. At $k=2$ there is a strictly
positive gap whenever some vertex has two or more children, and the
gap is zero for a forest of paths.

For any $a\ge0$, the function $h(j)=1/(a+j)$ on positive integers has
strictly positive second differences. Expressing it on $1,\ldots,|F|$
as an affine function plus
$\sum_{k\ge2}(h(k+1)-2h(k)+h(k-1))(j-k)_+$ and applying (20) gives

$$
 \sum_v\frac1{a+d_v}\ \le\ \sum_v\frac1{a+s_v},
 \tag{21}
$$

with equality precisely for a forest of paths, including the empty
forest. A branching forest has order at least three, so the strict
second difference at two is present when needed.

Now a tree of order $n>1$ has a unary root precisely when
$N_{n-1}=1$. Strip it formally from the size profile by deleting the
entry for the root of size $n$. Repeat until the first branching vertex
or a singleton. This detects a path outright. Otherwise let $a$ include
the first branching vertex and write $T=B^a(F)$. Deleting the entries
for these $a$ vertices determines the entire profile of $F$. Also

$$
 Q_T'(1)-\sum_{j=1}^a\frac1j=\sum_{v\in F}\frac1{a+d_v(F)}
$$

by the probability that a vertex is the maximum on its path. Hence
$R_T$ tests equality in (21). Equality means that all remaining
components are paths. Then $N_i(F)$ counts paths of order at least
$i$, which determines their multiset. The same test applies to any
candidate with equal $R$, proving the claim.

### A second consequence for shallow trees

Every tree of height at most three, counting vertices on a longest root
path, is distinguished from every tree by $R$. In fact after any
forced unary stem, the same statement applies when all remaining
vertices below the first branching vertex have relative depths one or
two. With $F,a$ as above, $\sum_v d_v(F)=\sum_v s_v(F)$ is known.
The secant line of $1/(a+j)$ through $j=1,2$ agrees at those integers
and lies strictly below the function at every integer $j\ge3$.
Thus the measured shift of the record mean tests this depth
restriction exactly. Within it, every component of $F$ is a star.
The entries $N_i(F)$ for $i>1$ count the nontrivial stars, and the
remaining vertices determine the number of singleton components.

## 7. Recovering ancestor counts from three blocks

Let $K$ be the greatest order of a proper descendant subtree of $T$,
with $K=0$ for the singleton. Suppose $n>3K$. For every $i<j\le K$,
$R_T$ determines

$$
 C_{ij}=\#\{(u,v): s_u=i,\ s_v=j,\ u\text{ is a strict descendant of }v\}.
$$

Set $C_{ij}=0$ when $j>K$ in formulas involving only **proper**
subtrees. Take $s=i+j$ and $r=n-s>K$. In a partition of type
$(r,j,i)$, the part of size $r$ must contain the root. Put
$x_i=1/(n-i)$ and $x_j=1/(n-j)$. Then

$$
 nr[p_rp_jp_i]R_T=
 (N_iN_j-C_{ij})(x_i+x_j)+C_{i,s}x_i+C_{j,s}x_j .
 \tag{22}
$$

Indeed incomparable prunings of sizes $i,j$ are possible in either
order, producing weights $x_i/(nr)$ and $x_j/(nr)$. Nested prunings
must remove the inner subtree first, and the original size of the
outer subtree is $s$. These are all possibilities by (1).

Solve (22) in decreasing order of $i+j$, since each other unknown
has larger index sum. In particular if all nonsingleton proper
subtrees have distinct sizes, then $R_T$ determines the entire tree
in this range. The data specify the ancestor relation on internal
vertices, after adding the root above all of them. Take the nearest
ancestor to obtain each internal parent. At each internal vertex
subtract one and the sizes of its internal children from its own size
to get its number of leaf children. All hypotheses are themselves
detectable by Section 6.

The full conjecture has two outstanding difficulties here. When
$r\le K$, a largest part need not contain the root. When orders repeat,
the aggregate nested counts need not specify which copy of a subtree
contains a given smaller subtree. Neither difficulty is assumed away
in the general problem.

### Improved bound

In fact $N\ge2K$ suffices for the recovery of all these pair counts.
Here $N$ denotes the total tree order. In the proof in
[FOUR_LEVELS.md, Section 1](FOUR_LEVELS.md), compare two trees with
the same $R$. Every potentially changing outer size $J$ satisfies
$J\le K\le N-J$. The ascending argument forces all smaller rows to
agree. The two complementary reflections, or the integer argument
when $2J=N$, then force row $J$ to agree as well. Those steps use no
height hypothesis. The same distinct-size reconstruction therefore
works under this improved bound. The explicit recursion (22) remains
a convenient direct formula in its stated range.

## 8. Replacing subforests anywhere in a tree

Here is a stronger local obstruction for 6.13. Let $F,G$ be distinct
forests of the same order $m$. Surround each by the same sequence of
operations. At step $i$ attach a common forest $H_i$ by disjoint union
and put a new root over the result. Take $a\ge1$ steps. This describes
an arbitrary replacement of a collection of child branches at one
vertex of a larger rooted tree. Other components outside that tree
can also be the same on both sides, since their nonzero factors cancel.

* For each fixed $F,G$, only finitely many surrounding trees can give
  a collision. In fact there are at most $(m-1)^2$ possible pairs
  consisting of the path length $a$ and the total order $N$ of the
  affected tree.
* For **every** $m\le19$, there is no such collision at any total
  order. The second assertion uses the computation below.

### Three necessary conditions

Let $\Delta=f_F-f_G$, nonzero by Section 1. Let $D_0(x)$ and $D_1(x)$
be the first nonzero Taylor coefficients of $\Delta$ at $t=0$ and $t=1$
respectively. Let $D_\infty(x)$ be its highest coefficient in $t$.
Write $S_0=m$, $S_i=S_{i-1}+|H_i|+1$, $N=S_a$, $b=N-m$.
A collision implies

$$
 \int_0^1 x^{a-1}D_1(x)\,dx=0,\qquad
 \int_0^1 x^{b-1}D_0(x)\,dx=0 .
 \tag{23}
$$

For the first equation, multiplication by a side forest leaves the
first difference unchanged at $t=1$. At this order (2) acts as
$g\mapsto xg+\int_x^1 g$. Evaluation after $a$ such operations is
$a\int_0^1 x^{a-1}g(x)\,dx$ by the calculation in (5).
For the second, each side forest contributes $x^{|H_i|}$ at $t=0$
and each graft before the last contributes another $x$. Evaluation
of the final graft gives $t$ times the integral. The coefficient at
one order higher than the original first difference is the second
integral in (23). Both equations have at most $m-1$ positive roots by
the pole argument of (6), since $D_0(1)=D_1(1)=0$. This proves the
first assertion. For fixed $a,N$ there are only finitely many choices
of the side forests.

For the third condition write $D_\infty(x)=\sum_j e_j(1-x)^j$. The
highest coefficient of a side forest of order $h$ is a positive
constant times $(1-x)^h$. Indeed every vertex must beat the threshold
and all of its ancestors. At the highest power of $t$ a graft acts by
integration from $x$ to 1. Each successive multiplication and integration
therefore changes $(1-x)^j$ to a constant times
$(1-x)^{j+S_i-m}$ and introduces the denominator $j+S_i-m$. Thus

$$
 \sum_j \frac{e_j}{\prod_{i=1}^{a}(S_i-m+j)}=0 .
 \tag{24}
$$

These tests only reject. The final comparisons use the full record
polynomials of the actual trees.

### Reducing the number of pairs

Common components of $F,G$ may be moved into $H_1$. Thus it is enough
to check pairs without any common component, including all smaller $m$.
By (9) the leading coefficient of $Q_F$ is $L_F/m!$ with
$L_F=A_F(m,m)$. Unequal $L$ cannot give a collision by (24), so group
by $L=L_F=L_G$. Set

$$
 D(F)=\sum_v d_v=\sum_v s_v,\qquad W_F=A_F(m-1,m-1).
$$

Here $W_F$ is an integer used only in this test. By (9),
$A_F(m,m-1)=L D(F)$. The coefficient of $t^{m-1}$ in $m!\Delta$ has
the form $u(1-x)^{m-1}-v(1-x)^m$, where
$u=m(W_F-W_G)$ and $v=L(D(F)-D(G))$. When one of $u,v$ is nonzero,
(24) forces both nonzero, of the same sign, with

$$
 \frac{N}{N-a}\ \le\ \frac{v}{u}
   =\prod_{i=1}^a \frac{S_i}{S_i-1}\
   \le\ \frac{m+a-1}{m}\frac{N}{N-1}.
 \tag{25}
$$

The bounds use the largest and smallest possible increasing lists
of ancestor sizes with final entry $N$. The test reads $W_F$ from
$[t^m]\,(m+1)!Q_{B(F)}=(m+1)W_F-LD(F)$.

If $D(F)\ne D(G)$, the first differences at 1 and 0 are both of order
one. The derivative at 1 is the sum of $(1-x^{d_v})/d_v$, since the
maximum on a path of length $d_v$ exceeds $x$ with probability
$1-x^{d_v}$ and is at the vertex with conditional probability $1/d_v$.
Consequently (23) and (4) require equality of

$$
 \sum_v\frac1{a+d_v},\qquad \sum_v\frac1{N-s_v}
 \tag{26}
$$

for the two forests. In addition, for $d=|D(F)-D(G)|>0$,

$$
 d(N-m)\le m(m-1)^2/4.
 \tag{27}
$$

To see this take $c=(m+1)/2$ and expand the exact identity

$$
 \frac1{N-s}=\frac1{N-c}+\frac{s-c}{(N-c)^2}
       +\frac{(s-c)^2}{(N-c)^2(N-s)} .
$$

After cancellation in the second equation of (26), $d$ is the
absolute difference of two nonnegative sums, each bounded by
$m(m-1)^2/(4(N-m))$.

### Finite check

The placement sieve considers every forest $F$ of order $m\le19$ as
the children of a unique tree $B(F)$. It handles the two cases
separately.

1. When $D(F)=D(G)$, it retains every disjoint pair with equal $L,W$.
   Equation (25) excludes the remaining pairs with equal $L$.
   These rows have no bound on $a,N$ imposed by the sieve.
2. For unequal depth sums, (27) gives a finite range for $a,N$.
   Every possible sorted depth list starts at 1 and increases by
   either zero or one at each position. The program groups all such
   lists by the first quantity in (26) modulo $2^{61}-1$, then uses
   (25) and tests the second quantity in (26) in the same field.
   All denominators have checked inverses. Modular ties are retained.

The exact check solves (23) over the positive integers. If depth
profiles or size profiles coincide, it uses the next nonzero
threshold coefficient at the corresponding endpoint, with no bound
on its order. It clears the denominators $\prod_i(z+i)$ for the
nonzero terms and takes the integral roots of the resulting nonzero
polynomial. For every retained pair $a,b$ with $b\ge a$, it tests
(24) for all increasing lists of offsets
$0<S_1-m<\dots<S_a-m=b$.

Out of 2,472,017 rows, just 61 reached the ancestor-size test,
all of order 30. Five assignments of side-forest sizes survived,
including multiplicities for different base pairs. The case $m=18$
had ancestor sizes $22,24,25,26,27,28,29,30$, giving side sizes
$3,1,0,0,0,0,0,0$. The cases $m=19$ had side sizes $2,7$ once,
$1,0,5,0,0$ twice and $2,0,0,0,0,0,0,0,0$ once. All 276 actual
pairs differ at $[t^3]Q$. The test did not require a prescribed bound
on the number, order or shape of side branches. It concerns a single
replacement with a shared exterior, so it leaves unrestricted
collisions open.

## 9. A marked threshold for the commutative invariant

This section supplies the common framework for the two bounded-branch
results. A **branch** at a vertex is the complete descendant tree of
one of its children. The order of a branch includes that child. For
a partition $\lambda$ write $|\lambda|$ for total weight and
$\ell(\lambda)$ for number of parts.

At threshold $x$, mark each bonsai block whose record beats $x$ with
$p_i$ for its size $i$. Leave the other vertices unmarked. Equivalently
a vertex is marked if its root-path maximum beats $x$, and belongs to
the block of that maximum. Let the expected monomial on a forest $F$ of
order $m$ be $x^m V_F(1/x,\mathbf p)$. The following recurrences define
polynomials $V_F(y,\mathbf p)$ for $y=1/x$.

$$
 V_\emptyset=1,\qquad V_{FG}=V_F V_G,\qquad
 V_{B(F)}=V_F+\mathcal P_{m+1} V_F,
 \tag{28}
$$

where on monomials of $V_F$,

$$
 \mathcal P_k(y^j p_\lambda)
 = \frac{y^k-y^j}{k-j}\,p_{k-|\lambda|}p_\lambda .
 \tag{29}
$$

Here $j\le|\lambda|\le m$ by induction. Indeed, when the new root is
below threshold the expected monomial is multiplied by $x$. If its label
is $u>x$, a term $u^{m-j}p_\lambda$ in the child forest leaves
$m-|\lambda|$ unmarked vertices, which join the root block. Integrating
in $u$ from $x$ to 1 and dividing by $x^{m+1}$ yields (29).

For a tree of order $N=m+1$ without a threshold the corresponding
root integration is

$$
 R_{B(F)}=\mathcal J_N V_F,\qquad
 \mathcal J_N(y^j p_\lambda)
    =\frac{p_{N-|\lambda|}p_\lambda}{N-j}.
 \tag{30}
$$

Notice $V_F(1,\mathbf p)=V_F(y,\mathbf0)=1$. For a tree $C$ of order
$k$, the only term involving $p_k$ in $V_C$ is $(y^k-1)p_k/k$.
The part of ordinary degree one in the power sums is
$\sum_{v\in C}(y^{s_v}-1)p_{s_v}/s_v$ by (28).

The endpoint polynomials $V_F(0,\mathbf p)$ are a complete invariant.
Each tree polynomial there is irreducible since it has the single term
$-p_k/k$ involving $p_k$ and all other terms use smaller variables.
Constant term 1 fixes the scalar. Factoring separates forests. For a
tree, discarding the terms of weight $k$ recovers the endpoint polynomial
of its child forest by (28). This proves the assertion inductively.
This endpoint is an auxiliary algebraic evaluation of $V_F$. The
substitution $y=1/x$ was made only for positive thresholds.

## 10. Eventual reconstruction under any fixed branch bound

**Theorem.** For every integer $K\ge1$ there is an $N_0(K)$ such that
every rooted tree of order $N\ge N_0(K)$ with each branch at the root
of order at most $K$ is distinguished by $R$ from every rooted tree.
Equivalently, only finitely many exceptional tree pairs are possible
for each fixed $K$.

The cutoff is computable in principle. The proof and termination argument appear in
[EVENTUAL.md](EVENTUAL.md) and uses (28) to (30), Section 6 and the
noncomputational part of Section 8. The assertion concerns trees.
With forests, copies of a fixed exceptional tree pair could be padded
by unrelated components.

## 11. Large trees from an independent collection of branches

**Theorem.** Let $\mathcal B$ be any finite collection of rooted tree
types whose record polynomials are multiplicatively independent.
There is an $N_1(\mathcal B)$ such that $Q$ distinguishes all trees of
each order $N\ge N_1(\mathcal B)$ whose root branches belong to
$\mathcal B$, within this class. In particular this applies to any
collection certified by the rank test of Section 5.

Fix a compact interval $J=[2,3]$ and write
$g_C(x,t)=\log f_C(x,t)$ for $C\in\mathcal B$. These are real continuous
functions on $[0,1]\times J$, strictly decreasing in $x$ for each fixed
$t$. Increasing the threshold cannot increase the count. With positive
probability the label of the component root lies between two different
thresholds and its record is lost. For $t>1$ this gives strict decrease.
Also $f_C(x,t)\ge1$ throughout.

The functions $g_C(0,t)=\log Q_C(t)$ are linearly independent over
$\mathbb R$ on $J$. Indeed a relation differentiates to a rational
identity among $Q_C'/Q_C$. The residues at the complex zeros are their
multiplicities. Equivalently, the coefficients of the relation would
give a kernel vector of the integer factor matrix of Section 5.
The matrix has the same rank over the rationals and the reals.
Consequently by compactness there is $c>0$ such that

$$
 \max_{t\in J}\left|\sum_C z_C g_C(0,t)\right|
 \ge c \sum_C |z_C|
 \tag{31}
$$

for every real vector $\mathbf z$.

Suppose two trees of order $N$ have branch multiplicities
$\mathbf u,\mathbf v$. Interpolate by $\mathbf w_s=(1-s)\mathbf v+s\mathbf u$
for $0\le s\le1$. Let $\mathbb E_{s,t}$ denote expectation in $x$
with density proportional to $\exp\sum_C w_{s,C} g_C(x,t)$ on $[0,1]$.
As $N\to\infty$ these measures concentrate at zero **uniformly** over
all the choices. In fact for $0<\epsilon<1$ let
$\eta=\min_{C,t}(g_C(\epsilon/2,t)-g_C(\epsilon,t))>0$. Comparing the
integrals on $[\epsilon,1]$ and $[0,\epsilon/2]$ bounds the mass of
the former by

$$
 (2/\epsilon)\exp(-\eta (N-1)/K),\qquad
 K=\max_{C\in\mathcal B}|C|,
$$

since $\sum_C w_{s,C}\ge(N-1)/K$. Uniform continuity now gives
$|\mathbb E_{s,t}g_C(x,t)-g_C(0,t)|<c/2$ for all sufficiently large $N$.

If the two record polynomials coincide, (2) gives equal integrals at
$s=0$ and $s=1$. Differentiate the logarithm of the integral with
respect to $s$ and integrate in $s$. This is legitimate on compact
intervals with a positive integrand. For every $t\in J$,

$$
 0=\sum_C(u_C-v_C)\int_0^1\mathbb E_{s,t}g_C(x,t)\,ds.
$$

By (31) and the uniform error bound this is impossible unless
$\mathbf u=\mathbf v$. The empty collection permits only a singleton
and needs no estimate. The theorem does not establish multiplicative
independence for an arbitrary collection.

## 12. Detecting arbitrary numbers of branches of order at most nine

**Theorem.** For the operation in Section 8, take any two distinct
forests $F,G$ of equal order in which every component has order at most
nine. The commutative invariant distinguishes the two resulting trees,
for every common exterior, with no bound on $|F|$ or the number of
branches. In particular the invariant distinguishes every tree whose
branches at the root have order at most nine from every rooted tree.

For the last implication use Section 6. A second tree with the same
invariant has the same greatest proper subtree order. The proof below
uses exact finite-dimensional computations. They involve at most
142 columns at a time even though the number of branches is unbounded.

### Connected selections of internal vertices

An internal vertex has at least one child. For a selected set $A$ of
internal vertices keep the ancestor order on $A$, using nearest
selected ancestors as parents. Label each selected vertex by its
**original** subtree order $w$. Call this weighted forest a pattern.
The pattern is connected if there is one top vertex. Throughout, the
empty pattern counts as disconnected.

A connected pattern is encoded by a rooted tree with at least two
vertices. Attach at each selected vertex $v$ exactly

$$
 w_v-1-\sum_{u\text{ child of }v\text{ in the pattern}} w_u
$$

new leaves. This is nonnegative since the selected child subtrees
are disjoint. A selected vertex with no selected child has $w_v\ge2$,
so is still internal. The resulting tree has order the top weight,
and its internal vertices give back the original pattern. Thus if
components are bounded by $K$, the connected patterns are indexed by
all nonsingleton rooted trees through $K$.

Counts of all connected patterns and the total order determine a
forest. Indeed the largest possible number of selected vertices is
the largest number of internal vertices in one component. At this
maximum, each selection consists of the entire internal set of one
component. The pattern recovers that component. Subtract all their
contributions and descend. The unaccounted vertices are singleton
components.

### Why these counts appear in a logarithm

Use ordinary degree in the $p_i$, so that $p_\lambda$ has degree
$\ell(\lambda)$. Write $L=(y-1)p_1$ and
$\mathcal D_w=\mathcal P_w-L\,\mathrm{id}$, with $\mathcal P_w$
as in (29). Give each internal vertex $v$ a distinct auxiliary
variable $z_v$. In the recursion for $V$ put $1+L$ at a leaf and
at an internal vertex of weight $w$ apply

$$
 (1+L)\,\mathrm{id}+z_v \mathcal D_w
 \tag{32}
$$

to the product of the child values. With every $z_v=1$ this gives
$V_F$. With $z_v=0$ the vertex behaves as a singleton and its children
are promoted one level. In particular if exactly $A$ is active, each
omitted vertex becomes a leaf below its nearest selected ancestor or
a singleton when there is none. The weights of all selected vertices
are unchanged. Hence the resulting forest is determined by the
pattern of $A$ and the total number of vertices.

Take the formal logarithm in $\mathbf p$, possible because the
constant term is 1. In its degree-$h$ part, group monomials in the
$z_v$ by the **set** $A$ of variables appearing, regardless of
exponent, then set the variables equal to 1. The contribution with
support exactly $A$ is equivalently the alternating sum of the
logarithms obtained by activating just $B\subseteq A$, with sign
$(-1)^{|A|-|B|}$. This gives three useful properties.

* The empty support contributes $|F|\log(1+L)$.
* The contribution of a nonempty support depends only on its pattern.
  Vertices outside the union of the top selected subtrees contribute
  the same singleton terms for all $B$, which cancel in the alternating
  sum. A disconnected pattern contributes zero because the logarithm
  adds over its disjoint top subtrees, and summation over the other
  nonempty sets of choices cancels each summand.
* Each occurrence of $z_v$ costs at least one degree in $\mathbf p$
  by (32), also after taking the logarithm. A support of size $h$ can
  first enter at degree $h$, then only as a squarefree monomial in
  the $z_v$.

Here is an explicit recursion for that first contribution. For a
selected forest pattern $P$, define $g_\emptyset=1$, let products of
patterns multiply, and at a selected root of weight $w$ put
$g_P=\mathcal D_w g_{\mathrm{children}}$. This computes the
degree-$|P|$ squarefree coefficient before taking the logarithm.
At all unselected vertices the sole degree-zero operation is identity.
Here $|P|$ counts selected vertices. For a connected pattern with root
$r$, its first logarithm contribution is

$$
 c_P=g_P-
 \sum_{\substack{B\subsetneq V(P)\\r\in B}}
       c_{P|_B}\, g_{P|_{V(P)\setminus B}} .
 \tag{33}
$$

The restriction always retains original weights and takes nearest
retained ancestors. To obtain (33), differentiate the formal identity
$V=\exp(\log V)$ with respect to $z_r$ and compare the squarefree
coefficient on the remaining variables at the minimum possible degree.
The factor containing $r$ comes from the differentiated logarithm.
It is connected since $r$ is above every other selected vertex.
This establishes the recursion including multiplicities for repeated
child types.

### Projecting the first possible difference

Suppose the final trees have equal $R$. By Section 6 their subtree
size counts coincide. Subtract the common exterior, whose subtree
sizes above the replacement agree because the replacement orders are
equal. This proves equality of the one-vertex pattern counts in $F,G$.

Suppose counts agree below size $h\ge2$. The support calculation
implies that $V_F,V_G$ agree in degrees below $h$, and in degree
$h$ their difference equals the corresponding logarithm difference

$$
 Z_h=\sum_{P:\,|P|=h} (\#_F P-\#_G P)c_P .
 \tag{34}
$$

Here $\#_F P$ counts selections with pattern $P$. The constant term
of every $V$ is 1, so multiplying by a common side forest leaves this
degree-$h$ difference unchanged. Each graft before the last does the
same, since $\mathcal P_w$ raises degree by one. The final tree has
order $N$, and equality of its degree-$(h+1)$ terms now gives

$$
 \mathcal J_N Z_h=0.
 \tag{35}
$$

Terms of $Z_h$ of weight at least $N$ are zero already, since it is
the degree-$h$ difference of two forest polynomials of order at most
$N-1$. This fact is used before applying (30). For $K=9$ the checks
below show that the coefficient differences in (34) must all vanish.
Inducting on $h$ gives the theorem.

### Exact certificate for every order

For $N\le21$ the program in [small_orders.cpp](verification/small_orders.cpp)
distinguishes all trees by evaluating $Q$ at $982451653$ modulo
$2^{61}-1$. This suffices by specialization. Details are in the audit.

For $N\ge22$, [patterns.py](verification/patterns.py) builds (33)
scaled by $\operatorname{lcm}(1,\ldots,12)^h$ to use integer arithmetic.
For each partition $\lambda$ of length $h$, let $b_{\lambda j}$ be
the row across all these columns of the coefficient of $p_\lambda y^j$.
Where $N>|\lambda|+K$, the marker $p_{N-|\lambda|}$ identifies its
root part uniquely. Thus the available row in (35) is

$$
 M_\lambda(N)=\sum_j \frac{b_{\lambda j}}{N-j}.
$$

Choose as many independent sample rows as columns, using $N=101$ and
modular arithmetic solely for selection. Let $c$ be the maximum
$|\lambda|+K$ of the chosen rows. For $N>c$, clear each row's
denominators by multiplying by the product of its distinct $N-j$
and remove any fixed positive integer content. These factors are
nonzero. The square determinant $D(N)$ has degree at most the sum
of the maximum entry degrees of its rows. Evaluate it exactly at
one more than that bound of consecutive integers beginning at
$\max(22,c+1)$. The forward differences give the Newton expansion
$D(r+z)=\sum_j \Delta^jD(r)\binom zj$. Shift the base $r$ forward,
checking the skipped values and using Pascal's rule, until all the
differences have one weak sign and the constant is nonzero. This
proves nonvanishing for every integer $N\ge r$.

For $22\le N\le c$ or any skipped root of the minor, the program
uses the full matrix. It imposes the separate zero coefficients for
weights at least $N$. Below that weight it adds all rows with the same
partition after adjoining $N-|\lambda|$ and clears denominators. The
resulting integer matrix has full column rank in every required case.

| $h$ | Columns | $c$ | Degree bound | Degree | Newton ray starts | Full merged matrices |
|---:|---:|---:|---:|---:|---:|---|
| 2 | 28 | 21 | 24 | 19 | 22 | none |
| 3 | 78 | 24 | 218 | 214 | 25 | 22 to 24 |
| 4 | 136 | 26 | 780 | 776 | 1019 | 22 to 26 |
| 5 | 142 | 26 | 1063 | 1059 | 130 | 22 to 26 |
| 6 | 75 | 24 | 489 | 483 | 163 | 22 to 24 |
| 7 | 17 | 21 | 63 | 59 | 37 | none |
| 8 | 1 | 18 | 0 | 0 | 22 | none |

Including the eight one-vertex patterns, this accounts for all
485 nonsingleton tree types through order nine.

## 13. Four levels with branches of unbounded order

The [full four-level argument](FOUR_LEVELS.md) removes the restriction
on largest branch size from the theorem below. We include this shorter
argument to display the leading term and explain how the height
restriction can be recognized.

**Theorem.** A tree on $N$ vertices of height at most four, with
vertices counted along a longest root path, is distinguished from every
rooted tree by $R$ if each branch at the root has order at most $N/3$.
No computation is needed.

More generally, in the replacement problem of Section 8, suppose
$F$ has height at most three and its largest component has order $K$.
If $N\ge3K$ is the total order of the affected tree, equality of $R$
forces $G=F$ without an initial height or component bound on $G$.
For the empty forest the conclusion is immediate.

### The leading term for a selected star

Consider a connected pattern with root weight $w$ and $l\ge1$
children of weights $i_1,\dots,i_l$, with no further selected vertices.
Put $d=w+\sum i_j$. Its highest-weight term in (33) is

$$
 (-1)^l \frac{y^w-1}{w} p_w
             \prod_{j=1}^{l}\frac{y^{i_j}-1}{i_j}p_{i_j}.
 \tag{36}
$$

To see this, at the minimum ordinary degree for the selected vertices
write $A_j=(y^{i_j}-1)p_{i_j}/i_j-L$ for their individual contributions.
Differentiating the logarithm with respect to the root variable at
zero gives the squarefree coefficient in the child variables of

$$
 \frac{\mathcal D_w\left(\prod_j(1+z_j A_j)\right)}
      {\prod_j(1+z_j A_j)} .
$$

Any nonempty set of child variables taken from the numerator puts
their parts into the block of total weight $w$ produced by
$\mathcal P_w$, lowering total weight below $d$. The subtraction
in $\mathcal D_w$ contributes only the constant $-L$ to the quotient.
Thus the top weight comes from $\mathcal P_w(1)$ and the linear
terms of all the reciprocal factors, giving (36).

The root weight exceeds the sum of the child weights. In particular
$d\le2K-1$, and the multiset of parts in (36) identifies the pattern
uniquely. Under $\mathcal J_N$ the new root marker has size
$N-d>K$. It cannot occur inside a pattern. The integral of the
unsigned coefficient in (36) is strictly positive, since every factor
$((1/x)^i-1)/i$ is positive on $0<x<1$ and $N>d$ ensures integrability.
Consequently any nonzero combination of these star columns of a
fixed ordinary degree survives projection. Choose a nonzero summand
of greatest weight $d$ and use its unique marked monomial.

### The height condition is detectable

The profiles of $F,G$ coincide by canceling the unchanged exterior in
Section 6. In particular all their components have order at most $K$.
For $h=2$ every connected pattern is a star as above, even with no
height assumption. Thus (34) to (36) imply equality of all the
ancestor-pair counts among internal vertices. For each internal
subtree order $i$ we now know both the number of vertices of that
order and the sum of their depths **in the forest**, since
$d_v-1$ counts their strict ancestors, all of which are internal.

Equality of record means gives equality of the shifted sums
$\sum_v 1/(a+d_v)$ on $F,G$. For either forest one has

$$
 \sum_v\frac1{a+d_v}
 =\frac{m}{a+1}-
 \sum_{v\text{ internal}}\frac{s_v-1}{(a+d_v)(a+d_v+1)} .
 \tag{37}
$$

Indeed each strict ancestor accounts for one step in telescoping
the reciprocal along a vertex path. The function
$\phi(j)=1/((a+j)(a+j+1))$ is strictly convex for $j\ge1$. Its
secant through 1 and 2 is a lower bound at positive integers, with
equality only at those two. The sum of that affine lower bound for
each internal order class is known from the counts and sums of depths.
Every internal vertex of $F$ has depth one or two. Thus $F$ achieves
the lower bound for the subtracted sum in (37), and equality forces
the same restriction on $G$.

Both forests now have only stars as connected selections of two or
more internal vertices. Apply (34) to (36) successively for every
$h\ge3$ to recover all pattern counts. Section 12 then recovers the
forest. Taking $a=1$ and no side forest proves the theorem for trees.

## 14. A modular certificate adds branch order ten

The conclusion of Section 12 holds with **ten** in place of nine.
We keep the calculation there as a second way to certify the first
nine orders. We use the same patterns and (34) to (35). The additional
program is [bounded.py](verification/bounded.py).

### All orders greater than 32

For each $2\le h\le9$ use only rows with weight at most 22. For
$N>32$ the part $N-|\lambda|$ exceeds every allowed pattern label
and identifies the marker. In a row
$\sum_{j\in J} b_{\lambda j}/(N-j)$, let $J$ contain precisely the
exponents with nonzero integer coefficient vector, after the common
scaling in Section 12. Clear denominators by $\prod_{j\in J}(N-j)$.
For every residue $z$ modulo 101 compute the row over that field.
When $z\notin J$ we can use the original fractions, since the
multiplier is invertible. When $z\in J$ the cleared row is just
$b_{\lambda z}$ times $\prod_{j\in J\setminus\{z\}}(z-j)$, an invertible
factor since $0\le j\le22$. The support test uses integer nonvanishing
before reduction.

Every one of the 101 resulting matrices at each stage has full
column rank. Hence the cleared integer matrix has full column rank
over $\mathbb Q$ for every eligible integer $N$, with no appeal to a
random evaluation. The successive column counts are
$36,118,256,356,287,120,21,1$. With the nine one-vertex patterns
already recovered, this accounts for all 1,204 nonsingleton types
through order ten.

### Orders 22 through 32

Use the merged rows and the forced zeros above the available weight
as in Section 12. Work modulo $p=2^{61}-1$, greater than every
denominator. Where the kernel is nontrivial, a stronger test uses the
fact that the unknowns in (34) are integers.

For a branch cap $K$ write $N-1=qK+s$, $0\le s<K$. The total number
of selections of $h$ internal vertices lying in one component of the
insertion is bounded by

$$
 U=q\binom{K-1}{h}+\binom{\max(0,s-1)}h.
$$

A component of order $b$ contributes at most $\binom{b-1}h$.
The increments of this bound are nondecreasing by Pascal's identity,
so the largest total is bounded by filling components up to the cap
one at a time. The insertion has at most $N-1$ vertices. Thus a
difference vector has Euclidean norm bounded by its sum of absolute
values, at most $2U<p$.

Suppose the matrix modulo $p$ has nullity $d>0$. Use reduced row
echelon form to write selected pivot coordinates as $xA\bmod p$ for
the row vector $x$ of all $d$ free coordinates. Keeping just $e$
selected pivots suffices if the projected integer vector is already
impossible. The projected vector lies in the row lattice of

$$
 B=\begin{pmatrix} I_d&A\\0&p I_e\end{pmatrix}.
$$

If the original integer vector is nonzero it cannot reduce to zero
modulo $p$ because of the norm bound. Hence some free coordinate is
nonzero modulo $p$, and the projected vector is nonzero.

The verifier uses lattice reduction to propose a basis $C=TB$ and
checks the matrix equation and $|\det T|=1$ exactly. No correctness
assumption about the quality of reduction is needed. A nonzero
lattice point $z$ satisfies
$1\le\|zC^{-1}\|_2\le\|z\|_2\|C^{-1}\|_{\mathrm F}$. In each
exceptional case the exact rational test
$(2U)^2\|C^{-1}\|_{\mathrm F}^2<1$ rules out such a point.
The choice of pivot subset can affect how well this test works,
but a passing bound is deterministic.

Only the following stages had nontrivial modular kernels.

| Selection size | Orders and nullities |
|---:|---|
| 3 | $(22,20),(23,17),(24,11),(25,1)$ |
| 4 | $(22,29),(23,28),(24,25),(25,12),(26,3)$ |

Here each pair is $(N,d)$. All other cases had full rank. Orders
through 21 use the direct independent calculation in Section 12.
Induction on $h$ therefore applies at every total order.

## 15. Mixing the finite and infinite component families

**Theorem.** Conjecture 6.13 holds within the class of forests in
which each component is either of order at most 20 or one of the
three types in Section 4, with no restriction on the orders of those
three types or on any multiplicities.

The full rank test of Section 5 through order 20 uses 20,247,374
columns. The leading factors above degree eight were all distinct.
There were 11,843 remaining columns and just one elimination was needed.
For example the 16-vertex tree consisting of a stem of three vertices
ending in two singletons and a path of order eleven has both
$t^2+3t+6$ and $13t^2-8t+35$ as factors. The former occurs in a
smaller tree. A repeated factor by itself does not give a dependence.

To combine the two results, discard the 208 types through order 20
that already belong to Section 4. In all other columns project away
every row corresponding to any of the following factors, up to scalar.

* $t+j$ for any integer $j\ge0$.
* Any cyclotomic polynomial of order at least two.
* The quadratic of (17) for any positive integers $a,b$.

The characterizations in Section 4 make this a finite decision even
for the unbounded families. For a quadratic $c+dt+et^2$ normalized
with $e>0$, require $d>0$, $s=2c/d$ integral, and $a=(s+1)d/(2e+d)$
integral with $1\le a<s$. These are exactly the ratios in (17).
For the cyclotomics, every column here already has a factor $t$, so
the remaining factors have degree at most 19. If $\varphi(r)\le19$,
then $r\le2\cdot19^2$, since for a prime power $p^l$ the ratio
$\varphi(p^l)^2/p^l=p^{l-2}(p-1)^2$ is at least one except at
$2^1$, where it is $1/2$. Multiply over prime powers.

The projected calculation in [mixed.py](verification/mixed.py)
finds 20,235,527 distinct retained high pivots and 11,639 independent
remaining columns, giving rank 20,247,166. A high pivot can be
discarded only if cyclotomic, and every such occurrence was a tree
already in Section 4. Consequently a relation in the enlarged family
has coefficient zero on every nonfamily type. Section 4 eliminates
the rest. In particular every **finite** subcollection of this enlarged
family satisfies the hypothesis of Section 11.

## 16. Extension to branches of order eleven

The conclusion of Section 12 holds with **eleven** in place of nine.
The extra verification is [eleven.py](verification/eleven.py). This
extension uses both the bounded-component method for $R$ and the
unbounded-exterior obstruction for $Q$. It can be replayed without
the authors' large enumeration.

Orders through 21 use the direct calculation in Section 12. For
$N\ge22$ the differences of ancestor-pair counts of the insertion
are those of the final trees, as shown at the start of
[FOUR_LEVELS.md](FOUR_LEVELS.md). A changed outer size could be at most
eleven. Thus the ascending and half-size arguments there already
give agreement through pattern size two. No height restriction is
used for this implication.

### Matrices and memory

Apply the rank and short-vector tests of Section 14 to the connected
pattern matrices with $K=11$. For $h=3$ start at $N=22$. For the
subsequent stages start at $N=29$. The separate argument below covers
the intervening orders. The weight cap $c$ means that the modular
test uses rows of weight at most $c$ for $N>11+c$. The remaining
orders use the merged matrix.

| $h$ | Columns | Weight cap $c$ | Orders for the merged test |
|---:|---:|---:|---|
| 3 | 170 | 24 | 22 through 35 |
| 4 | 441 | 24 | 29 through 35 |
| 5 | 772 | 27 | 29 through 38 |
| 6 | 850 | 27 | 29 through 38 |
| 7 | 549 | 24 | 29 through 35 |
| 8 | 182 | 24 | 29 through 35 |
| 9 | 26 | 17 | none |
| 10 | 1 | 17 | none |

For the larger stages one can discard a term of weight $w$ and
length $l$ whenever $w-l$ exceeds the final required weight minus
$h$. This difference is additive and nonnegative on products. Every
application of (29) increases the length by one and the weight by at
least one, so the discarded terms can never contribute. The final
weight used is at least $c$ and at least $N-1$ for every merged test.
Higher weights, if present, could only add separate zero constraints.
The two residue representations are streamed to disk in batches. The
small-field storage uses a separate nonzero marker for integer
coefficients that are multiples of 101. This preserves the true
row denominators at pole residues.

### Orders 22 through 28

At this point counts of connected selections of sizes one, two and
three agree. Let $m$ be the inserted forest order. For $m\le19$ use
Section 8. Otherwise $20\le m\le27$. The number of size-eleven
components is known from the original profile and is at most two.
If it is zero, apply Section 14.

For a size-eleven component call a selection **anchored** if it
contains its root. The anchored counts through size three, summed
over those components, are available by taking the patterns with
largest label eleven. To screen possible equalities use the same
linear combination of pattern counts on each side, reduced modulo
$2^{61}-1$, with fixed weights from seed 657. A difference rules
out equality. Every tie is retained. The weights do not need to be
independent.

* **One component of order eleven.** If the two such components agree,
  they can be canceled and the remaining order is at most 16. Otherwise
  only one pair among the 1,842 possible components has matching
  anchored signatures. For this pair enumerate all multisets of
  smaller branches of each remaining order from 9 to 16. Group by
  additive signature of all patterns through size three, allowing for
  the offset from the two fixed size-eleven components.
* **Two components of order eleven.** The anchored counts determine
  the combined subtree sizes and ancestor pairs in these two components.
  Indeed adding their component root to any internal vertex or pair of
  internal vertices gives an anchored selection of size at most three,
  unless the root was already present. The selected order tells whether
  two vertices are comparable. Leaf counts follow by subtraction from
  total sizes, including the $j-1$ descendants per size-$j$ subtree.
  Thus the two remaining forests, each of order at most five, also
  agree on their size and pair counts. A direct check of every forest
  through five verifies that this determines the remainder. Cancel it.
  Enumerate all unordered pairs with repetition of size-eleven types
  and retain equal sums of the **full** signatures through size three.

Cancel all further common components into the nearest side forest.
Among the comparisons requiring a test above order 19 there are
85 with residual order 21, 551 with residual order 22 and one with
residual order 27. For every one of these, the second integral in (23)
has no positive integer root $b$ with $m_{\rm residual}+b\le28$.
Hence none gives a collision. This completes the small-order argument
and the extension.
