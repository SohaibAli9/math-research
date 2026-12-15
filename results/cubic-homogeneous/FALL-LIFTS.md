# Almost all lifts admit three colours

**Theorem.** For any fixed nonempty finite simple cubic base H, let G
be its random N-sheeted lift. Match the N vertices over the ends
of each base edge by independent uniform bijections. Put
$n=N|V(H)|$ and let $Z_3$ count the fall three-colourings of G,
with colours named. Then as N tends to infinity,

$$
 \frac{\log Z_3}{n}\ \longrightarrow\ \frac12\log(3/2)
 \quad\text{in probability}.
$$

In particular, even over any of the seven exceptions in
[PROOF.md](PROOF.md), almost all lifts have exponentially many
three-colour solutions. For those bases the lifts are bridgeless,
and connected with probability tending to one by the last
paragraph of [LIFTS.md](LIFTS.md). A special sequence of covers
can still have measure tending to zero.

Here is a more precise assertion. Write B for the nonbacktracking
matrix on directed edges of H, and let Q have states $(i,j)$
with $i\ne j$ in a three-element set. From $(i,j)$ go to $(k,i)$
with probability $1/3$ for $k=j$ and $2/3$ for the third label.
Set

$$
 \begin{split}
 \lambda_j&=\operatorname{tr}(B^j)/(2j),\qquad
 \delta_j=\operatorname{tr}(Q^j)-1,\\
 W&=\prod_{j\ge3}(1+\delta_j)^{N_j}e^{-\lambda_j\delta_j},\\
 K&=\det(I-B\otimes Q_0)^{-1/2},
 \end{split}
$$

where $N_j$ are independent Poisson variables of means $\lambda_j$,
and subscript 0 removes the one constant direction. Then
$Z_3/(3/2)^{n/2}$ converges in law **and in all fixed positive
integer moments** to $KW$. Use the positive real square root.
The product W converges almost surely to a positive finite value.
These formulas keep the compensation, since the nontrivial
eigenvalues of Q can have modulus larger than $1/2$.

We use the lift count and factorial moment method of LIFTS.md.
The new issues are a local entropy bound valid for the three
different incident edges and the Gaussian determinant when the
neighbour slots are correlated. The following proof also supplies
a second entropy argument for the [ordinary random cubic
model](FALL.md), valid for every fixed moment.

## 1. Two views of the same neighbourhood

Take r independent copies in the uniform reference law of the
star for a fall three-colouring. The centre I is uniform on
$s=3^r$ labels. Each slot $X_j$ has $d=2^r$ choices given I.
In each copy the slots are uniform on the six nonconstant triples
of the other two labels. The star has $18^r$ equiprobable states.
Write D for divergence from the corresponding uniform law on
the indicated support. For an arbitrary star distribution $\rho$,
write p for its centre law, $p_j$ for its three neighbour laws
and $\pi_j$ for its three joint laws of centre and neighbour.

First, conditioned on I, the following inequality holds with
probability norms for any three nonnegative functions.

$$
 \mathbb E\prod_{j=1}^3 f_j(X_j)
 \le\prod_{j=1}^3\|f_j\|_{4/3}.
 \tag{1}
$$

For one copy label the two choices by signs. Ignore the immediate
zero case and write the mean-one functions as $1+a_j x$.
The expectation is

$$
 1-\tfrac13\sum_{j<k}a_j a_k
 =\operatorname{Re}\prod_j(1+\mathrm i a_j/\sqrt3)
 \le\prod_j\sqrt{1+a_j^2/3}.
$$

For $|a|\le1$ the mean of $(1\pm a)^{4/3}$ is at least
$1+2a^2/9$, by the second derivative bound from convexity of
$x^{-2/3}$ and continuity at zero. This last quantity is
at least $(1+a^2/3)^{2/3}$, strictly for $a\ne0$, by concavity.
Thus (1) holds, strictly for nonzero functions if any is
nonconstant. Tensorization follows by applying the inequality
one coordinate at a time. Equality for nonzero functions
requires the outer slice norms to be constant by induction.
They are then positive. Every slice occurs in some allowed
triple, so equality in the inner inequalities forces each
slice to be constant too.

Use (1) on the conditional neighbour densities raised to the
power $3/4$. The relative entropy variational inequality,
or Jensen as in Section 3 of RANDOM.md, gives

$$
 D(\rho)\ \ge\ D(p)+\tfrac34\sum_j(D(\pi_j)-D(p)).
 \tag{2}
$$

Equality requires the uniform conditional star law at each
centre of positive probability. Indeed a nonuniform conditional
marginal makes (1) strict, and when all these marginals are
uniform equality needs zero conditional divergence.

Second, **forget the centre**. In each copy the three neighbours
are uniform on the 18 ordered triples of three labels using
exactly two. The centre is the missing third label. Thus (1)
of LIFTS.md, including its integer coefficient proof, gives a
separate-function inequality with exponent $6/5$ for this
unconditional law. It tensorizes in exactly the same way, so

$$
 D(\rho)\ \ge\ \tfrac56\sum_j D(p_j).
 \tag{3}
$$

Take two thirds of (2) and one third of (3). This yields

$$
 D(\rho)\ \ge\ \tfrac12\sum_jD(\pi_j)
       +\tfrac5{18}\sum_j\big(D(p_j)-D(p)\big).
 \tag{4}
$$

At every base vertex use its empirical star law among the N
vertices in the fibre. Matching requires the edge tables to be
transposes and the neighbour laws to be the corresponding centre
laws. The last terms of (4) cancel on summation. Consequently

$$
 \sum_{v\in V(H)}D(\rho_v)\ \ge\ \sum_{e\in E(H)}D(\pi_e),
$$

with equality only for uniform laws. Indeed equality in (2)
would give $p_u=p_v P$ and $p_v=p_u P$ along each edge, where
P is the r-fold tensor power of the uniform off-diagonal
transition on three labels. Its nonconstant eigenvalues have
modulus at most $1/2$. This forces uniform centres and then
uniform stars.

By the count of Section 2 of LIFTS.md this proves that the
unique maximum of the moment exponent occurs at uniformity.
There are polynomially many types for fixed base and r. The
contribution outside any fixed neighbourhood is exponentially
small compared with the exponential factor

$$
 \left(\frac{(18^r)^{|V(H)|}}{(sd)^{|E(H)|}}\right)^N
       =(3/2)^{rn/2}.
$$

## 2. Count spaces and their lattices

Put $b=|V(H)|$, $m=|E(H)|$, $q=sd$, $\ell=m(q-1)$ and
$\tau=N/q$. At each directed base edge record the $q$ counts
of ordered label pairs $(i,j)$ differing in every copy. Subtract
the common value $\tau$. The deviation vector y belongs to the
Euclidean space E of dimension $2\ell$ consisting of one
sum-zero space per directed edge. Let $\Lambda$ be its integer
lattice. We use two linear subspaces.

* M imposes equal row sums at the three outgoing slots at every
  base vertex. Here a row fixes the centre label. Its codimension
  in E is $k=2b(s-1)$.
* L imposes reversal of the label pair when the direction of
  a base edge is reversed. It has dimension $\ell$ and is the
  fixed space of the orthogonal involution R reversing both
  base edges and label pairs.

Write $D_*=L\cap M$ and $\Lambda_U=\Lambda\cap U$ for a subspace U.
The difference lattice for independent draws of stars in the b
fibres is exactly $\Lambda_M$. In a fixed row we can change one
slot between any two allowed labels by first choosing the other
two slots different in each copy. Taking differences between
stars with different centres then supplies every unit transfer
of centre counts simultaneously at the three slots.

We have $L+M=E$. In fact the orthogonal projections of $\Lambda$
and $\Lambda_L$ on $M^\perp$ are identical. To see this,
prescribe the row sums of an integer deviation table independently
at the two ends of each edge. They have zero total at each end.
They can be realized together by a single table with these
row and column sums. The bipartite graph of allowed positions
is connected, since every two row labels have a common column,
and every column occurs. Use a spanning tree and successively
fill leaf entries, allowing signed integers. This proves the
projection claim and gives $\dim D_*=\ell-k$. It also supplies
a compatible affine lattice translate for any N by prescribing
integer centre counts of total N and solving for the margins
on each edge. These integer tables need no initial positivity.
Near uniformity the local limit theorem applies on this translate.

Let $L_1=L\ominus D_*$ and let G be the Gram matrix of
orthogonal projection onto $M^\perp$ on an orthonormal basis
of $L_1$. It is positive definite by the direct kernel calculation
and has order k. We temporarily use G for this matrix only.
For Euclidean lattice covolumes,

$$
 \frac{\operatorname{vol}\Lambda_M}
      {\operatorname{vol}\Lambda_{D_*}}
 = \frac{q^{m/2}}{2^{\ell/2}\sqrt{\det G}}.
 \tag{5}
$$

Indeed $\operatorname{vol}\Lambda=q^m$ since each sum-zero
integer lattice has volume $\sqrt q$. Duplicating the table in
the reverse direction gives
$\operatorname{vol}\Lambda_L=2^{\ell/2}q^{m/2}$.
The projection of $\Lambda$ onto $M^\perp$ has volume
$\operatorname{vol}\Lambda/\operatorname{vol}\Lambda_M$.
For $\Lambda_L$ one can first project along $D_*$ to $L_1$,
then apply the map of volume factor $\sqrt{\det G}$. Thus the
same volume equals
$\sqrt{\det G}\operatorname{vol}\Lambda_L/
\operatorname{vol}\Lambda_{D_*}$. The volume quotient rule
follows by adjoining lifts of a projected lattice basis to a
basis of the kernel.

## 3. Covariance and Gaussian determinant

On ordered label pairs let T keep the centre i and send neighbour
j to the colour at another position conditional on $(i,j)$.
Within one copy its block has diagonal $1/3$ and off-diagonal
$2/3$. For r copies use the tensor power, including the centre
in the index. On base slots let A join distinct outgoing
slots at the same vertex. The covariance of y from independent
uniform stars in all fibres is $\tau C$ on E, with

$$
 C=I+A\otimes T.
$$

This follows by taking the same-slot and distinct-slot second
moments. Constant terms vanish on the sum-zero space of each
slot. The kernel is $M^\perp$, since the support differences
span M. Let $C_M$ denote the restriction to M.

After division by $(3/2)^{rn/2}$, a central summand of the lift
moment consists of the probability of y and the product over
base edges of $q^N\prod_{ij}M_e(i,j)!/N!$, where $M_e$ is the
actual count table in one orientation. By the lattice local
limit argument of RANDOM.md their respective asymptotics,
uniformly for $\|y\|\le K'\sqrt N$ at fixed $K'$, are

$$
 \frac{\operatorname{vol}\Lambda_M}
      {(2\pi\tau)^{(2\ell-k)/2}\sqrt{\det C_M}}
 e^{-y^{\mathsf T}C_M^{-1}y/(2\tau)},\qquad
 \frac{(2\pi\tau)^{\ell/2}}{q^{m/2}}
 e^{\|y\|^2/(4\tau)} .
$$

The second formula is Stirling's formula, with the exponent
halved because y counts both directions. Let V be the
compression of $C_M^{-1}-I/2$ to $D_*$ in an orthonormal
basis. Once V is positive definite, summing the Gaussian on
the translate of $\Lambda_{D_*}$ gives the constant

$$
 \frac{1}
      {2^{\ell/2}\sqrt{\det C_M\det V\det G}} .
 \tag{6}
$$

Indeed the Riemann sum contributes
$(2\pi\tau)^{(\ell-k)/2}/(\operatorname{vol}\Lambda_{D_*}
\sqrt{\det V})$ and (5) cancels the volumes. The tails
between a fixed rescaled window and a sufficiently small fixed
neighbourhood of uniformity are covered by the same tilted
Fourier bound as in RANDOM.md on M. The error in the exponent
is $O(\|y\|^3/N^2)$ and is absorbed by the positive quadratic
on $D_*$. The prefactor is $O(N^{-(\ell-k)/2})$ per point,
which gives a vanishing tail as $K'$ grows. Section 1 covers
the rest.

For $0\le t<1$ put $C_t=(1-t)I+tC$ and let J be the isometric
inclusion of L into E. Since $JJ^{\mathsf T}=(I+R)/2$,

$$
 \begin{split}
 \det C_t\det\big(J^{\mathsf T}(2C_t^{-1}-I)J\big)
 &=\det(C_t+(2I-2C_t)JJ^{\mathsf T})\\
 &=\det(I-t(A\otimes T)R)\\
 &=\det(I-tB\otimes (Q^{\otimes r})_0).
 \end{split}
 \tag{7}
$$

For the last equality a slot is sent to another outgoing slot
and then reversed, giving $B^{\mathsf T}$ on base indices under
the convention of B in LIFTS.md. Transposition preserves its
spectrum. On label indices the corresponding operation gives
$Q^{\otimes r}$, with the one constant removed in every slot.

The right side of (7) never vanishes for $0\le t\le1$.
By the determinant identity of Section 4 in LIFTS.md the
eigenvalues of B are real of magnitude at most two or have
modulus $\sqrt2$. By Section 3 of FALL.md, besides 1 the
eigenvalues of Q are $1/3$ and
$z=(-1+\mathrm i\sqrt2)/3,\bar z$, the latter two each twice.
An eigenvalue of $(Q^{\otimes r})_0$ is either z or $\bar z$
or has modulus at most $1/3$. Its product with a base eigenvalue
can therefore never be real and at least one.

The compressed matrix in the left side of (7) starts at I
and stays positive definite for $t<1$. Set $\epsilon=1-t$.
On $M^\perp$ the inverse $C_t^{-1}$ is $I/\epsilon$. In the
orthogonal decomposition $L=D_*\oplus L_1$, the lower diagonal
block of the compression in (7) is
$2G/\epsilon+O(1)$, the off-diagonal blocks are bounded,
and the upper diagonal block tends to $2V$. Since
$\det C_t\sim\epsilon^k\det C_M$, multiplying the last k
rows of the compression by $\epsilon$ and taking the limit
in (7) gives

$$
 2^\ell\det C_M\det V\det G
      =\det(I-B\otimes (Q^{\otimes r})_0).
 \tag{8}
$$

In particular V is positive definite by continuity and
nonsingularity.
Combining (6) and (8) gives, for every fixed positive integer r,

$$
 \mathbb E Z_3^r\ \sim\ (3/2)^{rn/2}
 \det(I-B\otimes(Q^{\otimes r})_0)^{-1/2}.
 \tag{9}
$$

## 4. Conditioning

For r copies the nontrivial spectrum comprises r copies of
the nontrivial spectrum of Q and the products containing two
or more such factors. For the latter the logarithm series in
(9) converges absolutely since $2|z|^2=2/3<1$. Thus (9) implies

$$
 \frac{\mathbb E Z_3^r}{(\mathbb E Z_3)^r}\ \longrightarrow\
 \exp\left(\sum_{j\ge3}\lambda_j
       \big((1+\delta_j)^r-1-r\delta_j\big)\right).
 \tag{10}
$$

This is exactly $\mathbb E W^r$. Indeed finite products give
the corresponding partial sums by the Poisson formula. There
is convergence of the compensated log series as in Section 4
of FALL.md, since $1+\delta_j>0$ for $j\ge3$ and
$\sum\lambda_j\delta_j^2<\infty$. The same formula at exponent
$2r$ bounds the second moments of the rth powers of the finite
products, justifying passage to the limit.

As in Section 5 of LIFTS.md the cycle counts have joint Poisson
limits for every fixed list of lengths. Under weighting by
$Z_3/\mathbb E Z_3$ the means are multiplied by $1+\delta_j$.
For this last claim each prescribed centre and preceding
colour costs $1/6$ in the uniform star law, cancelled by the
factor six for matching a prescribed directed label pair.
The next colour is read from Q. Thus the sum around the j-cycle
gives $\operatorname{tr}(Q^j)$. The uniform empirical law used
in this computation follows from the strict entropy bound in
Section 1. The disjoint and overlapping counts are exactly
those of LIFTS.md. Equation (10) at $r=2$ now gives the
second moment identity for the conditioning proof of
Section 5 of RANDOM.md. This proves convergence in law to
the asserted positive limit. Equation (10) gives the moment
claim directly. Taking logarithms proves the theorem.

## 5. Higher moments in the other models

The argument gives the following refinements of the three
earlier asymptotic counts.

* In the pairing model of FALL.md, (4) holds at each empirical
  star law. Average its three neighbour marginals in the
  positive divergences by convexity. Consistency under pairing
  makes the averaged neighbour law equal to the centre law.
  This gives $D(\rho)\ge(3/2)D(\pi)$ for the averaged oriented
  edge law. Equality again requires all conditional stars
  uniform, then $p=pP$ and hence uniformity. This works at
  **every** fixed moment order r. The lattice proof in that
  file is unchanged, with the same unit changes at fixed
  centres. In Section 3 its conditional T has nonconstant
  within-row eigenvalues $(-1/3)^a$ for $1\le a\le r$.
  Thus $I+2T$ is still positive definite, and the spectral
  argument for $I-t Q^{\otimes r}$ on the sum-zero space
  still holds for $0\le t\le2$. The rth moment divided by the
  rth power of the first again tends to (10), now including
  $j=1,2$ and taking $\lambda_j=2^j/(2j)$. For the simple
  model condition the distributional limit on absence of
  loops and double edges. Uniform integrability of each
  power follows from the next higher moment in the pairing
  model and the positive limiting probability of simplicity.
* For four-colour solutions and proper four-colourings, the
  inequalities in Section 1 of LIFTS.md tensorize to every
  fixed r. Their strictness proof for the edge estimate works
  inductively as in (1). The lift entropy and determinant
  calculation then applies with nonconstant label eigenvalues
  $(-1/3)^a$ of multiplicity $\binom ra3^a$. For the ordinary
  pairing model use the same local bounds, averaging the
  three edge marginals as above and using the edge inequality
  for the two equal centre marginals. Explicitly
  $D(\rho)\ge(5/2)D(\pi)-(3/2)D(p)$ and
  $D(\pi)\ge(3/2)D(p)$, the latter strict for nonuniform p.
  This gives the required entropy bound and equality case.
  The covariance and lattice argument of RANDOM.md is unchanged
  with that same tensor spectrum. In these two models (10)
  therefore holds with $\delta_j=3(-1/3)^j$ and the appropriate
  means. Conditioning the pairing model on simplicity again
  preserves moment convergence.

All these moment statements refer to labelled inputs. The
positive-probability assertions need only the first two moments
and the cycle argument.

The checks in [fall_lifts.py](verification/fall_lifts.py) compare
the count-space calculation with direct local covariance and
exact constrained Gaussian arithmetic on a small base. They
are independent controls on the normalization in (9).
