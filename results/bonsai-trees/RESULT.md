# A conditional formula and near-collisions

These calculations concern [Lillo and Rosas, Conjecture 6.9](https://arxiv.org/pdf/2612.18870v1#page=20). The near-collisions in this note illustrate how few coordinates can distinguish two trees. See [the main proof](PROOF.md) for pairs with all coordinates equal.

## Conditional calculation

Write $B(F)$ for the tree obtained by adjoining a root to a forest $F$. Products of forests mean disjoint union. Use two formal variables $x,y$ and put $p=1-y$. Define
$$
 P_{\varnothing}=1,\qquad P_{FG}=P_F P_G,\qquad
 P_{B(F)}=y+x P_F,\qquad
 D_{FG}=D_F+D_G,\qquad D_{B(F)}=xP_F+pD_F,
$$
where $D_{\varnothing}=0$. In particular $P$ is the usual percolation polynomial with the root also subject to deletion. Compare [Eisenstat, Gordon and Redlich, Definitions 3.5 and 3.7 and Theorem 3.9](https://www.davideisenstat.com/cv/EisenstatGR08.pdf#page=7) and [Burghart](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i4p37/pdf/).

Replace a bijection by the ranks of independent uniform labels from $[0,1]$. Ties have probability zero and exchangeability makes the ranks uniform. If a vertex $v$ at depth $d$ (root depth one) has label $p$, its strict ancestors all lie below $p$ with probability $p^{d-1}$. Conditional on this event, a descendant is in its bonsai exactly when every vertex strictly below $v$ on the connecting path has label less than $p$. At each child the branch either stops, contributing $1-p$, or continues, contributing $pz$ times its children's product.

For $T_v=B(F_v)$ this gives the joint probability of a record and a bonsai of order $m$ as
$$
 f_m(d,T_v)=\sum_{b\ge0}
   \frac{[x^m y^b]P_{T_v}}
        {(d+m-1)\binom{d+m-1+b}{b}}.
$$
Indeed, each summand integrates $p^{d+m-2}(1-p)^b$. Thus
$$
 E_T(z):=\sum_{m\ge1} E_m(T)z^m
   =\sum_v\sum_{m\ge1} f_m(d(v),T_v) z^m
   =\int_0^1 D_T(pz,1-p)\,\frac{dp}{p}.
$$
Each record heads exactly one component. The factor $x$ in every term of $D_T$ makes the integrand a polynomial, including at the removable endpoint.

## Why some replacement strategies fail

The complete collection of root contributions over all possible depths determines $P_T$. Indeed, for each fixed $m$ it supplies all moments of the polynomial $p^{m-1}[x^m]P_T(x,1-p)$. A polynomial orthogonal to every power of $p$ on $[0,1]$ is orthogonal to itself, hence zero. For trees of order at most $n$, depths 1 through $n$ already suffice since each such polynomial has degree at most $n-1$.

For a tree of order $s$, $P_T$ is monic in $x$, reduces to $x^s$ modulo $y$, and has constant coefficient $y$. It is irreducible by Eisenstein at $y$ in $\mathbb Q[y][x]$. Factoring $(P_T-y)/x$ thus recovers the multiset of child polynomials and recursively the whole tree. In particular, two different rooted tree shapes cannot be substituted freely while preserving their root contributions at every depth.

## Two useful operations

Throughout, $\Delta$ means the first object minus the second. If $T=B(F),U=B(G)$, join the two original roots by an edge and root the result at either endpoint. The ordered pair is
$$
 \mathcal M(T,U)=(B(FU),B(GT)).
$$
Direct expansion gives
$$
 \Delta P'=y\Delta P,\qquad \Delta D'=y\Delta D-p\Delta P.
$$
Consequently $k$ repetitions give $\Delta D^{(k)}=y^k\Delta D-kp y^{k-1}\Delta P$ for $k\ge1$. The two trees in the resulting pair are rootings of the same unrooted tree. Their order doubles at each repetition when the initial orders agree.

For four forests $A,B_0,C,D_0$, take the ordered pair
$$
 T=B\big(B(AC)B(B_0D_0)\big),\qquad
 U=B\big(B(AD_0)B(B_0C)\big).
$$
Set $g=(P_A-P_{B_0})(P_C-P_{D_0})$. The contributions of the four forests occur at identical depths on the two sides. Expansion of the two remaining levels gives
$$
 \Delta P=x^2 y g,\qquad \Delta D=x(p+xy)g.
$$

## Three consecutive coordinates can carry the entire difference

**Claim.** For every integer $d\ge1$ there are two rootings of the same finite tree having equal depth profiles, whose expectation polynomials differ by
$$
 c_d z^d(z-1)^2,\qquad c_d=\frac{((d+2)!)^2}{(2d+5)!}.
$$
In particular, discarding any specified three consecutive coordinates can destroy injectivity even if the unrooted tree and all level sizes are supplied separately.

To construct the four forests, start with the one-vertex tree as a forest and the empty forest. Their polynomial difference is $x-p$. On forest pairs the operation
$$
 (R,S)\longmapsto(R B(S),S B(R))
$$
multiplies the difference by $y$. Replacing each forest by its grafted tree as a singleton forest multiplies the difference by $x$. Apply the first operation once to get $(C,D_0)$ and $d$ times to a separate starting pair, followed by $d-1$ grafts, to get $(A,B_0)$. Thus $g=x^{d-1}y^{d+1}(x-p)^2$.

Form the four-forest pair above, then apply $\mathcal M$ once. Its two originals have the same depth profile because all four forests hang at the same level. Joining their roots and choosing either endpoint therefore also gives equal depth profiles. The resulting difference of expectation polynomials is
$$
 z^d(z-1)^2\int_0^1 p^{d+2}(1-p)^{d+2}
 \big(1+z(1-2p)\big)\,dp.
$$
The term proportional to $z$ in the integral vanishes under $p\mapsto1-p$. The remaining beta integral gives $c_d>0$, also proving nonisomorphism. The first construction, $d=1$, has 22 vertices and difference $(z-2z^2+z^3)/140$.

## Even two coordinates suffice for an infinite family of differences

Start instead with the three-vertex star rooted at its center versus the three-vertex path rooted at an end. Here $\Delta P=xy(x-p)$ and $\Delta D=x[-p(x-p)+xy]$. After $k\ge0$ applications of $\mathcal M$ the orders are $3\cdot2^k$, with
$$
 \Delta D=x y^k[-(k+1)p(x-p)+xy],\qquad
 \Delta E=\frac{2z-z^2}{(k+2)(k+3)}.
$$
This follows by applying the recurrence and integrating the two coefficients. The difference has the smallest possible nonempty support at fixed order, since $\sum_m m E_m(T)=|T|$. In the preceding claim, three is also the smallest possible nonempty support for equal depth profiles, which additionally force equal $\sum_m E_m(T)=\sum_v1/d(v)$.

## A cyclic construction that cancels all proper descendants

For arbitrary forests $A,B_0,C$ with polynomials $a,b,c$, take the three children of one root to be $B(A B(B_0)), B(B_0 B(C)), B(C B(A))$ and reverse the cycle for the other root. The two sets of child forests have the same total $D$ because the three polynomials $a(y+xb), b(y+xc), c(y+xa)$ have the same sum in either orientation, and all lower terms merely permute. The product of these three polynomials is also orientation independent. The difference of their second elementary symmetric functions is $xy(a-b)(b-c)(c-a)$ up to orientation. Thus
$$
 \Delta D=\Delta P=\pm x^4 y^2 (a-b)(b-c)(c-a).
$$
The integral of this expression, possibly after further transformations, is the remaining constraint for this family.

## Reconstruction on two families

We consider injectivity *within* each family. Neither argument rules out equality with an arbitrary tree outside that family.

For a child branch $V$ of size $j$ put $L_V(w,y)=w^j P_V(1/w,y)$. If $T$ has $n$ vertices and these branches are $V_i$, then the root's contribution to $E_{n-k}(T)$ is obtained by taking $[w^k]\prod_i L_{V_i}(w,y)$, putting $y=1-p$, and integrating against $p^{n-k-1}\,dp$. This follows from the coefficient formula above. The contribution from any fixed branch is the same in both trees whenever that branch is present at the same depth.

**Height at most two edges.** Write $t$ for the root degree. The expected total number of components is $1+t/2+(n-1-t)/3$, so the vector determines $t$. All branches are stars rooted at their centers, including a singleton as a degenerate star. Their orders are enough to identify them. The factor for order $j$ is
$$
 (1+yw)^{j-1}+yw^j.
$$
After pulling out the common factor $(1+yw)^{n-1-t}$ from their product, the remaining factors are $1+yw^j/(1+yw)^{j-1}$. These can be viewed as formal power series in $w$.

Suppose two different lists of orders have their first multiplicity difference $\delta$ at order $s$. After removing branches of order less than $s$ from both lists, the remaining counts and total orders agree, so at least two branches remain on each side. Their largest order is at most $n-1-s$. At $k=s$ no such branch contributes a nonroot component of size $m=n-s$. The difference of the root polynomials at $w^s$ is precisely $\delta y$, so the difference at $E_m$ is $\delta/(m(m+1))\ne0$.

**Paths as branches.** Here every branch is a path rooted at an endpoint, and the factor for order $j$ is
$$
 1+y(w+\cdots+w^j).
$$
The case $n=1$ is immediate. For $n>1$ and $t$ branches, the root contribution at $m=n-1$ is $t/(m(m+1))$. One must add $1/(m+1)$ exactly when $t=1$, from the root's sole child. Thus multiplying $E_{n-1}$ by $m(m+1)$ gives $n$ for $t=1$ and $t$ otherwise. This recovers $t$.

Consider the first differing multiplicity $\delta$ at order $s$ as before. Let $S$ be the sum of orders of the shorter branches and $r$ the number remaining on either side. Again $r\ge2$. At $k=s+1$ the difference of the two product coefficients is $-\delta y$, since all surviving factors agree through degree $s$ and precisely the branches longer than $s$ contain $yw^{s+1}$. Set $m=n-s-1$. The remaining branches have size at most $n-1-S-(r-1)s\le m$. If the bound is strict, $E_m$ differs by $-\delta/(m(m+1))$. Equality in the bound requires $S=0,r=2$. In that case $m>s$, since distinct lists are impossible if both lengths must equal $s$. Each occurrence of a length-$s$ branch is paired with a length-$m$ branch. The latter contributes $1/(m+1)$ from its first vertex, so the net difference is $\delta(m-1)/(m(m+1))\ne0$. This also handles two branches of equal length on one side.
