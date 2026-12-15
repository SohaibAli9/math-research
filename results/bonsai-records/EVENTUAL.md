# Eventual reconstruction for any fixed bound on branch size

**Theorem.** Fix $K\ge1$. There are only finitely many pairs of
nonisomorphic rooted trees with equal commutative record symmetric
functions in which one tree has every branch at its root of order
at most $K$.

This is a partial result on Conjecture 6.8. It gives no numerical bound
on possible exceptions. It uses no enumeration or computation. We use
the polynomials $V_C$ and the maps $\mathcal P_k,\mathcal J_N$ of
[PROOF.md, Section 9](PROOF.md#9-a-marked-threshold-for-the-commutative-invariant).

## 1. From arbitrarily large trees to an identity of analytic functions

Suppose there are infinitely many such pairs. Equal invariants give
equal orders and the same profile of descendant subtree orders by
Section 6 of the proof. Thus both trees have all branches of order at
most $K$. There are finitely many rooted trees of any given order, so
we can take their common orders $N$ tending to infinity. Let
$\mathcal C$ be the finite set of all rooted tree types of orders
$1,\ldots,K$. Write $m_C$ and $m'_C$ for the branch multiplicities
of the two trees in a pair. Pass to a subsequence so that each of these
finitely many coordinates is either a fixed nonnegative integer or
tends to infinity.

For each fixed partition $\lambda$ put

$$
 B_\lambda(y,\mathbf u)=
 [p_\lambda]\prod_{C\in\mathcal C} V_C(y,\mathbf p)^{u_C}
 =\sum_{j=0}^{|\lambda|} b_{\lambda j}(\mathbf u)y^j .
$$

Since each $V_C$ has constant term 1 in $\mathbf p$, the formal
binomial expansion makes each $b_{\lambda j}$ a polynomial over the
rationals in the finitely many $u_C$. Only finitely many terms
contribute to a fixed monomial. The degree bound in $y$ follows
from (29).

For $N>K+|\lambda|$, the part $N-|\lambda|$ in the monomial
$p_{N-|\lambda|}p_\lambda$ must be the root part in (30), since no
branch has that many vertices. We need only partitions with parts at
most $K$. Thus for every such fixed $\lambda$ the following holds
eventually on the sequence.

$$
 \sum_{j=0}^{|\lambda|}\frac{b_{\lambda j}(\mathbf m)}{N-j}
 =
 \sum_{j=0}^{|\lambda|}\frac{b_{\lambda j}(\mathbf m')}{N-j}.
 \tag{A}
$$

We now turn all these eventual identities into simultaneous exact ones.
Enumerate the countably many polynomials over $\mathbb Q$ in the
coordinates $N,\mathbf m,\mathbf m'$. For each polynomial in succession
pass to an infinite subsequence on which it is either always zero or
always nonzero. Taking an increasing diagonal subsequence gives this
dichotomy eventually for every polynomial. Polynomials eventually zero
form a prime ideal, since a product of two eventually nonzero polynomials
is eventually nonzero. Take the fraction field of the resulting
integral domain. In it $N$ and every diverging coordinate are
transcendental over $\mathbb Q$, since a nonzero univariate polynomial
has finitely many roots.

Embed this field in $\mathbb C$ with $N$ sent to a negative real
transcendental $-\alpha$. Indeed extend $N$ to a transcendence basis,
choose algebraically independent complex values for the remaining
basis elements, then extend over the finite algebraic extension since
$\mathbb C$ is algebraically closed. The field is finitely generated
so only finitely many choices are needed. Denote the images of the
multiplicities by $\mu_C,\nu_C$. Each is either a nonnegative integer
from a constant coordinate or transcendental. The cleared equations
(A) hold in the field and all denominators remain nonzero.

Substituting $N=-\alpha$ and using
$1/(\alpha+j)=\int_0^1 y^{\alpha+j-1}\,dy$ gives equality near
$\mathbf p=\mathbf0$ of the two analytic functions

$$
 I_{\boldsymbol\mu}(\mathbf p)
 =\int_0^1 y^{\alpha-1}\prod_{C\in\mathcal C}
              V_C(y,\mathbf p)^{\mu_C}\,dy
 = I_{\boldsymbol\nu}(\mathbf p).
 \tag{B}
$$

Indeed (A) gives each Taylor coefficient, with a minus sign on both
sides. All factors are uniformly near 1 on $0\le y\le1$ for small
$\mathbf p$, so the powers use the logarithm near 1, and integration
of the convergent expansions is valid because $\alpha>0$.

## 2. Isolating a single branch type

We show that (B) determines the exponent of each type $T$ for which
at least one of $\mu_T,\nu_T$ is not a nonnegative integer. Fix $T$,
write $k=|T|$ and set $z=p_k$. For $|C|=k$ write

$$
 V_C(y,\mathbf p)=A_C(y)+\frac{y^k-1}{k}z
$$

with $A_C$ depending only on the smaller variables. We choose real
values of those variables so that

1. all factors of size less than $k$ are strictly positive on $[0,1]$,
2. the $A_C(0)$ are positive and pairwise distinct,
3. for $k>1$ all $A_C$ have strictly positive derivative on $[0,1]$.

For $k>1$ take $p_1$ small and positive and the other smaller variables
of magnitude less than $p_1^2$. The derivative is
$N_1(C)p_1+O(p_1^2)$ uniformly, by the degree-one formula in Section 9.
There is at least one leaf. The polynomials $A_C(0)$ are distinct by
endpoint reconstruction and the identical $-p_k/k$ terms. A finite
union of zero sets of nonzero polynomials cannot cover the open region
of choices, so the values can be made distinct. For $k=1$ the only
factor of that order is $1+(y-1)z$, with no choices needed.

Put $z_*=kA_T(0)$ and choose $M>z_*$. When $z=z_*$ the target factor
has a simple zero at $y=0$ and is strictly positive on $(0,1]$. Every
other factor of order $k$ is nonzero at 0. Any zeros of those factors
on $(0,1)$ are simple, with positive derivative in $y$.

The variables $p_j$ for $j>k$ can be chosen real and sufficiently
negative to keep all larger factors strictly positive on $[0,1]$ for
all $z\in[0,M]$. Choose them in increasing order of $j$. For each
factor of order $j$ the coefficient of $p_j$ is $(y^j-1)/j$, strictly
negative for $y<1$. The rest has value 1 at $y=1$, uniformly positive
in a neighborhood of 1 by compactness, and is bounded on the remaining
compact set. In making this choice allow all already chosen higher
variables $p_l$, $k<l<j$, to vary between their chosen values and zero,
and the small variables to vary on the segment from zero to their chosen
values. These ranges are compact. The choices can then be reached
from the origin along a path with all factors positive at $z=0$.
First set the larger variables in decreasing order, then set the
smaller ones along their segment. During the first step each newly
varied factor has all lower variables zero and is at least 1.

Consequently (B) continues to the resulting one-variable germs at
$z=0$. Continue $z$ along the upper side of $[0,M]$ in a thin strip.
The larger factors have positive real part by compactness. For $y<1$
the size-$k$ factors have negative imaginary part when $\Im z>0$, so
the logarithms continue with no zero on the integration interval.
This gives equality in that strip.

## 3. Separating endpoint and interior zeros

For $z$ close to $z_*$, choose a small $\epsilon>0$ so that on
$[0,\epsilon]$ all factors other than the target stay nonzero. Their
powers there have local analytic branches, with the determinations
fixed by continuation from $\Im z>0$.

The contribution from $[\epsilon,1]$ extends holomorphically to a
neighborhood of $z_*$. Here are details accounting for other factors
that may vanish inside that interval. At $z_*$ surround the distinct
interior zeros with small disjoint complex disks, entirely away from
0 and 1, grouping coincident zeros of different factors together.
Take the disks small enough to exclude all other zeros of the finitely
many polynomials at $z_*$. In each disk the relevant simple zeros vary
holomorphically with $z$. A zero $y_0$ has derivative in $z$ equal to

$$
 \frac{1-y_0^k}{k\,\partial_y V_C(y_0,\mathbf p)}>0
$$

at the real point. These zero branches are real for real $z$ nearby,
and the real parts of their derivatives remain positive after shrinking
the neighborhood. Hence they lie in the upper half of the disk for
$\Im z>0$ sufficiently near $z_*$. Deform each segment across a disk
onto its lower semicircle. This crosses no zero for those $z$. The
factor $y^{\alpha-1}$ is holomorphic throughout these small disks with
the branch positive on the real segment. The deformed contour avoids
all zeros even at $z_*$, and the continued powers admit local
holomorphic branches along it for $z$ in a disk about $z_*$. By contour
deformation the resulting integral agrees with the upper-strip
continuation and is holomorphic on this disk. If there are no interior
zeros no deformation is needed.

This argument isolates the singularity at the lower endpoint without
assuming that $T$ gives the first zero on the original real path.

## 4. Recovering a nonintegral exponent

Write $\delta=z_*-z>0$ and take the continuation just described.
Up to addition of a function holomorphic at $\delta=0$, each side has
the form

$$
 \int_0^\epsilon y^{\alpha-1}
       \big(v(y)+c(y)\delta\big)^\xi H(y,\delta)\,dy,
 \tag{C}
$$

where $\xi$ is the exponent of $T$, $v(0)=0$, $v'(0)=B>0$,
$c(0)=A=1/k>0$, and $H$ is holomorphic with $H(0,0)\ne0$.
The target base is positive for real small $\delta>0$ and comparable
to $y+\delta$. The other factors may give complex values of $H$.

Choose an integer $r$ larger than
$1+\alpha+\max(0,\Re\mu_T,\Re\nu_T)$. If $\xi$ is a nonnegative
integer, (C) has bounded $r$th derivative down to $\delta=0$. Otherwise
the $r$th derivative of the full continued integral is

$$
 C_\xi\,\delta^{\alpha+\xi-r}(1+o(1)),
 \qquad
 C_\xi =
 \xi(\xi-1)\cdots(\xi-r+1)
 H(0,0) A^r\int_0^\infty t^{\alpha-1}(A+Bt)^{\xi-r}\,dt
 \ne 0.
 \tag{D}
$$

For the term with all derivatives on the target factor, put $y=\delta t$
and apply dominated convergence using a constant times
$t^{\alpha-1}(1+t)^{\Re\xi-r}$. Terms with a derivative on $H$ are
of lower order, bounded in absolute value by a constant times
$\delta^{\alpha+\Re\xi-r+1}$ after the same comparison with the
exponent increased by one. The holomorphic part also has bounded
derivative. The integral in (D) equals

$$
 A^{\alpha+\xi-r}B^{-\alpha}
 \frac{\Gamma(\alpha)\Gamma(r-\xi-\alpha)}{\Gamma(r-\xi)} .
$$

All gamma arguments have positive real part. Nonvanishing follows
from [Euler's beta integral](https://dlmf.nist.gov/5.12.E1) and the
[absence of zeros of the gamma function](https://dlmf.nist.gov/5.2.i).

If exactly one exponent is a nonnegative integer, boundedness and
divergence contradict equality. Otherwise equality of the two
asymptotics in (D) forces the two real parts to agree, and then
$\delta^{\mu_T-\nu_T}$ must tend to a nonzero limit. For a nonzero
purely imaginary exponent this is impossible as $\delta\downarrow0$.
Thus $\mu_T=\nu_T$ whenever at least one exponent comes from a diverging
coordinate.

## 5. Returning to integer multiplicities

The field embedding was injective. For each branch type with a
diverging multiplicity, the original multiplicities on the two sides
are therefore eventually equal on the chosen subsequence. There are
only finitely many types. Cancel all these common multiplicities.
The two trees now have the form

$$
 B(FH_i),\qquad B(GH_i)
$$

for fixed forests $F,G$ of equal order and common forests $H_i$ whose
orders tend to infinity. If $F=G$ the two trees are isomorphic. If
$F\ne G$, equality of their commutative functions implies equality of
the record-count polynomials, contradicting the finite list of
possible surrounding orders in Section 8 of the proof. This finishes
the argument.

## 6. A terminating search for a cutoff

One can strengthen the conclusion to a computable bound. The proof
here gives a termination argument, not a practical complexity estimate.
It needs no chosen subsequence.

Use the polynomial ring over $\mathbb Q$ in indeterminates
$N,\mathbf u,\mathbf u'$. Let $I$ be the ideal generated by all the
cleared equations (A), using partitions with parts at most $K$.
For a fixed branch type $T$ put $d=u_T-u'_T$. We claim that $I$
contains an element of the form

$$
 P(N)\prod_{j=1}^s(d-c_j),\qquad
 0\ne P\in\mathbb Q[N],\quad c_j\in\mathbb Z .
 \tag{E}
$$

The set of such elements, allowing an empty product, is multiplicatively
closed. If it missed $I$, there would be a prime ideal containing $I$
and disjoint from this set. For completeness, enumerate the countable
polynomial ring and adjoin each successive element to the current
ideal when doing so preserves disjointness. The union is a maximal
ideal subject to disjointness. If neither $f$ nor $g$ belongs to the
union, adjoining each separately gives an element of the multiplicative
set. Multiplying the two elements shows that $fg$ cannot already
belong to the union. This proves primality. The argument is for
existence only and does not require deciding disjointness.

Take the fraction field modulo this prime. Then $N$ is transcendental
and $d$ is not any integer. Embed as in Section 1 with $N=-\alpha<0$.
All the cleared equations hold and (B) follows. Sections 2 to 4 apply
to arbitrary complex exponents. For the target $T$ either the
exponents coincide or both are nonnegative integers. In either case
their difference is an integer, a contradiction. This proves (E).

For each $T$ enumerate finite lists of partitions, rational polynomial
multipliers, nonzero $P$, and integer lists in (E) until an exact
polynomial identity expresses (E) as a combination of the listed
generators of $I$. Dovetail by bounding the description lengths.
Ideal membership in (E) guarantees eventual success. The polynomials
in (A) are computable by finite binomial expansion and (28).

Take $N$ greater than $K$ plus all weights in these finitely many
certificates and greater than all positive integer roots of the
finitely many $P$. For a genuine collision, (A) holds at each listed
partition, so each branch-multiplicity difference belongs to a
specified finite set of integers. An empty set already excludes
collisions at these orders. Otherwise cancel the common branches.
There are only finitely many possible remaining ordered pairs $F,G$,
obtained by taking positive and negative parts of those difference
vectors and requiring equal order $m$. Skip the zero vector.
For each remaining pair compute the polynomial $D_0$ of Section 8
of the proof and clear the denominators in the second equation of
(23). This gives a nonzero polynomial in $b=N-m$ whose positive
integer roots are computable. Increasing the cutoff beyond every
$m+b$ on these finite lists proves the effective assertion.

In particular, for any specified $K$, checking a finite set of orders
is in principle enough to decide whether there is an exception with
root branches of order at most $K$. There is no uniform cutoff supplied
here for unbounded $K$.
