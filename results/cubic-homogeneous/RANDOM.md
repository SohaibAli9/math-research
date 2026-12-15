# Almost all cubic graphs have exponentially many solutions

Let `Z(G)` count the 2-homogeneous proper colourings of G with named
palette `{0,1,2,3}`, and let `P(G)` count all proper colourings with
this palette. There is no surjectivity requirement. Count each simple
cycle once, without a chosen starting point or direction. Put

$$
 L(G)=\prod_{C\ {\rm cycle\ of}\ G}
          \left(1+3(-1/3)^{|C|}\right).
$$

**Theorem.** For a uniformly random labelled simple cubic graph on
even order n tending to infinity,

$$
 \frac{Z(G)}{3^{n/2}L(G)}\ \longrightarrow\ 1,\qquad
 \frac{P(G)}{(3\sqrt3/2)^n L(G)}\ \longrightarrow\ 1
$$

in probability. In particular

$$
 Z(G)=(1+o_{\mathbb P}(1))(2/3)^n P(G),\qquad
 \frac{1}{n}\log Z(G)\ \longrightarrow\ \tfrac12\log 3
$$

in probability, taking the logarithm of zero to be minus infinity.
The same assertions hold for a uniform isomorphism class and also
on restricting either model to connected bridgeless cubic graphs.

Thus at almost every order-n input, four colours suffice without
assuming any initial solution. **An exceptional set of density zero can
still contain infinitely many connected bridgeless graphs.** This
argument settles neither universal problem.

The proof uses the configuration model and small subgraph conditioning.
For background see [Wormald, Sections 2 to 4](https://users.monash.edu.au/~nwormald/papers/regsurveyfull.pdf)
and [Greenhill, Janson and Ruciński](https://arxiv.org/abs/0907.0958).
We give the moment, lattice and conditioning arguments below. The
local property that makes the two counts agree after rescaling is
pairwise independence at a vertex. The main global issue is to
exclude other maxima in the second moment calculation.

## 1. Configurations and local states

Give each of n named vertices three ordered half-edges. Pair all
3n half-edges uniformly. Allow loops and multiple edges temporarily,
counting neighbour colours through the paired incidences. A loop
prevents properness. Conditioning on simplicity gives the uniform
simple graph since each such graph has the same number of pairings.

Write Y for either Z or P. We compute the first and second moments
together. For $r=1,2$, take r ordered copies of the colouring on the
same pairing. A centre has label $i\in\{0,1,2,3\}^r$. Its neighbours
must have labels in the graph F on these labels where i and j are
adjacent when they differ in every coordinate. Write

$$
 s=4^r,\quad d=3^r,\quad 2h=sd,\quad q=3/(2h).
$$

Thus F has s vertices, degree d and h undirected edges. A local
state consists of a centre and three ordered neighbour labels.
For Z impose the two-colour condition in each copy. In one copy
with the centre fixed there are $3\cdot2\cdot3=18$ allowed triples.
For P there are 27. The total number of local states for r copies is

$$
 A=72^r\ \text{for Z},\qquad A=108^r\ \text{for P}.
$$

With the uniform distribution on local states and centre fixed,
any two neighbour positions are independent and uniform on the d
neighbours in F. Indeed in one copy for Z every ordered pair of
positions and their two prescribed values allows exactly two values
at the remaining position. This also proves the assertion for r
copies by independence.

A half-edge at label i intended for label j has type $i\to j$. Draw
n independent uniform local states and let N count their $2h$ directed
types in total. For a vector m indexed by unordered edges of F let
$\widetilde m$ have entry $m_{ij}$ at both orientations of ij.
Only totals $N=\widetilde m$ can be paired. Then the two sets of
half-edges at each edge of F can be matched by an arbitrary bijection,
independently. This counts every colouring of every pairing exactly
once in each copy. Hence

$$
 {\mathbb E}Y^r=
 \frac{A^n}{(3n-1)!!}
 \sum_{\sum_e m_e=3n/2}
 \Pr(N=\widetilde m)\prod_e m_e!.
 \tag{1}
$$

## 2. Two inequalities for local distributions

All reference measures in this section are uniform on the indicated
finite sets. Norms are probability norms. We first prove the following
bound for three nonnegative functions of the three neighbour positions
with the centre fixed. It holds in either model in one or two copies.

$$
 {\mathbb E}\prod_{i=1}^3 f_i(X_i)
 \ \le\ \prod_{i=1}^3\|f_i\|_{4/3}.
 \tag{2}
$$

The independent model P follows from Hölder. For a single copy of Z
name the three available colours by the field of three elements.
The allowed triples are precisely those with nonzero sum. Normalize
each function to have mean one, the zero case being immediate.
With $\omega$ a primitive complex cube root of unity, put

$$
 z(f)=\tfrac13\sum_{x=0}^2 f(x)\omega^x,\qquad u=|z(f)|.
$$

The density of the allowed law with respect to the independent law
is $1-\operatorname{Re}\omega^{X_1+X_2+X_3}$. Thus the left side of
(2) is at most $1+\prod_i |z(f_i)|$. By Hölder on the two summands
it suffices to show

$$
 \|f\|_{4/3}^3\ge 1+u^3.
 \tag{3}
$$

Here $0\le u\le1$ and the three values of f have variance $2u^2$.
Each value is at most $1+2u$ by the zero sum of its centred values.
Among triples with these two moments, the average of $x^{4/3}$ is
at least

$$
 M(u)=\big((1+2u)^{4/3}+2(1-u)^{4/3}\big)/3.
$$

Indeed for $0<u<1$ interpolate $x^{4/3}$ by the quadratic taking its
value and derivative at $1-u$ and its value at $1+2u$. The interpolation
error has the sign of a negative third derivative times
$(x-1+u)^2(x-1-2u)$, hence is nonnegative on the relevant interval.
At zero use continuity. The quadratic average is fixed by the two
moments and gives the stated bound. The endpoints $u=0,1$ are
immediate from the moment conditions.

Since $M(0)=1$ and $M'(0)=0$, the following estimate gives
$M(u)\ge1+3u^2/8$.

$$
 M''(u)=\frac4{27}
 \left(\frac4{(1+2u)^{2/3}}+\frac2{(1-u)^{2/3}}\right)
 \ge \frac4{27}\frac{(4^{3/5}+2)^{5/3}}{3^{2/3}}>\frac34.
$$

The first inequality is Hölder, with denominators based on
$1+2u,1-u,1-u$ of sum three. For the strict bound use
$4^{3/5}>9/4$. Taylor's inequality at 1 now gives

$$
 M(u)^{9/4}\ge 1+\tfrac{27}{32}u^2+\tfrac{405}{2048}u^4
 \ge 1+u^3.
$$

For the last step $27/32+(405/2048)u^2-u$ is decreasing and
positive on $[0,1]$. This proves (3). For two copies apply (2) to
the first coordinate while fixing the second, then to the second
coordinate with the resulting first-coordinate norms as functions.
The iterated norms are the required norms on pairs.

The second inequality concerns an oriented edge $(I,J)$ uniform in F.
For nonnegative f on its vertices,

$$
 {\mathbb E} f(I)f(J)\ \le\ \|f\|_{6/5}^2,
 \tag{4}
$$

with strict inequality for a nonconstant function. In one copy this
follows by averaging over different labels, which gives at most the
square of the mean. For two copies put the values $x_{ij}$ of f in
a four by four array with mean one. Let $R_i,C_j$ be row and column
sums. Inclusion and exclusion give

$$
 {\mathbb E} f(I)f(J)=
 1+\frac{\sum(x_{ij}-1)^2-\sum(R_i-4)^2-\sum(C_j-4)^2}{144}.
$$

For $x\ge0$ one has, with equality only at 1,

$$
 x^{6/5}\ \ge\ 1+\tfrac65(x-1)+
 \tfrac1{15}\big((x-1)^2-(x-4)_+^2\big).
 \tag{5}
$$

On $[0,4]$ the second order Taylor remainder divided by $(x-1)^2$
is decreasing, by the integral formula and the decreasing second
derivative. At 4 the claim reduces to $4^{6/5}>26/5$. For $x>4$
the excess of the right side over the left, multiplied by 15, is
$24x-18-15x^{6/5}$. Its maximum there is $4(4/3)^5-18<0$.
In each row $\sum_j(x_{ij}-4)_+^2\le(R_i-4)^2$. Average (5), then
use the tangent at 1 for the power $5/3$. This proves (4).

## 3. The global maximum

Let $\rho$ be any empirical distribution on local states. Its centre
law is p and the law on a uniformly chosen directed incidence is
$\pi$. Only symmetric $\pi$ can contribute to (1). Write D for
relative entropy from the corresponding uniform reference, with
natural logarithms. For example $D(\pi)=\log(2h)-H(\pi)$.

Inequality (2) implies

$$
 D(\rho)\ \ge\ D(p)+\tfrac94(D(\pi)-D(p)).
 \tag{6}
$$

To see this condition on each centre of positive mass. Let $g_i$ be
the density of the law of the ith neighbour with respect to the
uniform neighbour law. Taking $f_i=g_i^{3/4}$ in (2) gives an
expectation at most one under the reference triple law. If a
nonnegative function H has reference expectation at most one, the
relative entropy of a new law is at least its expectation of $\log H$.
This follows from Jensen applied to H divided by the density of
the new law on its support. Thus the conditional relative entropy
is at least three quarters of the sum of the three neighbour
relative entropies. Convexity allows us to replace those three by
their average marginal. The chain rule now gives (6).

In (4) use the centre density to the power $5/6$. Both marginals
of $\pi$ are p, so the same argument gives

$$
 D(\pi)\ \ge\ \tfrac53 D(p),
 \tag{7}
$$

strictly when p is nonuniform, by dividing the test function on
edges by its reference expectation if that expectation is below one.

The contribution of a type $\rho$ to (1), including its multinomial
coefficient, has logarithm

$$
 n\left(H(\rho)-\tfrac32 H(\pi)\right)+O(\log n).
$$

This follows directly by Stirling's formula, including zero counts.
The difference of the uniform exponent per vertex and this exponent
per vertex, ignoring the error, is

$$
 D(\rho)-\tfrac32D(\pi)\ \ge\
 \tfrac34D(\pi)-\tfrac54D(p)\ \ge\ 0.
$$

Equality requires p uniform, then $\pi$ uniform and then $\rho$
uniform. There are polynomially many types since the state space
is fixed. Compactness therefore makes the contribution outside
any fixed neighbourhood of the uniform state exponentially small
relative to $(A/(2h)^{3/2})^n$. This proves the global assertion
including types on the boundary of the probability simplex.

## 4. The central sum

The main calculation gives, with Q the transition matrix of simple
random walk on F,

$$
 {\mathbb E}Y^r\ \sim\
 \left(\frac{A}{(2h)^{3/2}}\right)^n
 \prod_{\lambda\ne1}(1-2\lambda)^{-1/2},
 \tag{8}
$$

where eigenvalues of Q are taken with multiplicities. We give
the lattice details because missing divisibility factors here
would affect the conclusion from the second moment.

**Directed counts.** The one-vertex count vector X has mean
$q{\bf1}$. On the hyperplane of coordinate sum zero its covariance is

$$
 \Sigma=q(I+2P_0),
$$

where $P_0$ projects orthogonally to vectors constant on each outgoing
row. Indeed the three positions are pairwise independent given the
centre. For a test vector t of sum zero, the diagonal terms of
$\mathbb E(t\cdot X)^2$ give $q\|t\|^2$ and the six cross terms
give $2q\|P_0t\|^2$. The rank of the projection on this hyperplane
is $s-1$.

The difference lattice of X is precisely the integer vectors of
sum zero with each row sum a multiple of three. Within a fixed row
any unit difference of coordinates is possible by changing just
the third neighbour. In a copy of Z to allow both values a and b
with $a\ne b$ choose the other two entries to be a and b. For
identical values choose any prefix allowing that value. Do this
independently in each copy. In P there is no restriction. Differences
of states at distinct centres transfer three units between rows.
These facts generate the asserted lattice. Its covolume in the
hyperplane is $\sqrt{2h}\,3^{s-1}$. The unrestricted sum-zero
integer lattice in k coordinates has covolume $\sqrt k$ by the
basis of differences from the last coordinate. The extra congruences
here have index $3^{s-1}$.

Write $m=nq{\bf1}+u$, where u has sum zero. At compatible lattice
points with $\|u\|\le K\sqrt n$ for fixed K, the local central limit
estimate is

$$
 \Pr(N=\widetilde m)\ \sim\
 \frac{\sqrt{2h}\,3^{(s-1)/2}}{(2\pi nq)^{(2h-1)/2}}
 \exp\left(-\frac{\|\widetilde u\|^2-
 (2/3)\|P_0\widetilde u\|^2}{2nq}\right).
 \tag{9}
$$

For clarity, this estimate only needs finite-support lattice sums.
Use a basis of the difference lattice after subtracting one possible
X. Fourier inversion on the coordinate torus gives the probability.
The characteristic function has modulus less than one away from
zero there, since equality would give phase one on all differences.
Near zero the centred characteristic function is
$1-t^{\mathsf T}\Sigma' t/2+O(\|t\|^3)$ in these coordinates,
with $\Sigma'$ positive definite. Rescaling by $\sqrt n$ and
dominating by a Gaussian gives the ordinary Gaussian density times
$n^{-(2h-1)/2}$, uniformly on bounded rescaled displacements.
Returning to Euclidean measure multiplies the density by the
covolume above. The determinant of $\Sigma$ on the hyperplane
is $q^{2h-1}3^{s-1}$, giving (9).

**Symmetric counts.** Let B be the unsigned vertex-edge incidence
matrix of F. The remaining conditions on m are exactly the fixed
total and $Bm\equiv0\pmod3$. The index of the resulting lattice
inside the integer lattice of sum zero is $3^{s-1}$. In fact B
has full row rank over the field of three elements, since F is
connected and contains an odd cycle. A left null vector has
opposite entries on adjacent vertices and hence vanishes. The
identity $\sum_i(Bu)_i=2\sum_e u_e$ shows that on the sum-zero
space its image modulo three is the whole sum-zero space. A
modular sum-zero lift can be adjusted by a multiple of three in
one coordinate to achieve exact sum zero. The coset for m is
nonempty because $3n/2$ is a multiple of three. Its covolume
is $\sqrt h\,3^{s-1}$.

In the same central region Stirling gives

$$
 \frac{\prod_e m_e!}{(3n-1)!!}
 \ \sim\
 \frac{(2\pi nq)^{h/2}}{\sqrt2}\,(2h)^{-3n/2}
 \exp\left(\frac{\|u\|^2}{2nq}\right).
 \tag{10}
$$

Use $\|\widetilde u\|^2=2\|u\|^2$ and
$\|P_0\widetilde u\|^2=\|Bu\|^2/d$. Thus the combined exponent in
(9) and (10) is $-u^{\mathsf T}Vu/(2nq)$, where on the sum-zero
space

$$
 V=I-\frac{2}{3d}B^{\mathsf T}B.
$$

Since $BB^{\mathsf T}=d(I+Q)$, the nontrivial eigenvalues of Q
give the eigenvalues $(1-2\lambda)/3$ of V. All other eigenvalues
of V are 1. In one copy Q has nontrivial eigenvalues $-1/3$
three times. In two copies it is the tensor square, with $-1/3$
six times and $1/9$ nine times. In particular V is positive
definite.

**Tail control.** The bounded-window estimate suffices. Here are
details ruling out a contribution between that window and the
fixed neighbourhood used in Section 3. For small
$t=\widetilde u/n$ in the sum-zero space, tilt the one-vertex law
by an exponential factor $\exp(\theta\cdot X)$ and normalize, to
give mean $q{\bf1}+t$. This is possible by the inverse function
theorem since the derivative of the mean at zero is $\Sigma$.
Taylor expansion of the log normalizer gives rate
$t^{\mathsf T}\Sigma^{-1}t/2+O(\|t\|^3)$ for the change back to
the original law at that total. The Fourier bound used in (9)
on the tilted probability is uniformly $O(n^{-(2h-1)/2})$.
Indeed all atom probabilities stay bounded away from zero,
so both the strict modulus bound off zero and the local positive
covariance bound hold uniformly. Stirling in (10) has a bounded
prefactor ratio and an additional $O(\|u\|^3/n^2)$ in the exponent.
For a small enough fixed neighbourhood the combined exponential
therefore has an upper bound $\exp(-c\|u\|^2/n)$ with $c>0$.
After the factors in (1), the bound relative to
$(A/(2h)^{3/2})^n$ is a constant times
$n^{-(h-1)/2}\exp(-c\|u\|^2/n)$ per point. Its sum outside
$K\sqrt n$ tends uniformly to zero as K grows. The part farther
away was already excluded in Section 3.

We can now use a Gaussian Riemann sum. The multiplier from summing
the combined exponential is asymptotic to

$$
 \frac{(2\pi nq)^{(h-1)/2}}{\sqrt h\,3^{s-1}\sqrt{\det V}}.
$$

The translated lattice has fixed spacing before rescaling, so no
choice of even subsequence affects this step. Multiplication by
(9) and (10) cancels the powers of $2\pi nq$ and leaves
$3^{-(s-1)/2}/\sqrt{\det V}$. This proves (8).

## 5. Short cycles and the lower tail

Let $X_j$ count cycles of length j in a pairing, counting a loop
at length one and an unordered pair of parallel edges at length two.
For fixed lengths their joint limiting law consists of independent
Poisson variables $N_j$ of means

$$
 \lambda_j=2^j/(2j).
$$

Under weighting of pairings by $Y/{\mathbb E}Y$ the corresponding
means are $\lambda_j(1+\delta_j)$, where

$$
 \delta_j=3(-1/3)^j.
$$

Here is a direct proof. Compute joint factorial moments by choosing
ordered lists of distinct cycles at each length. In the unweighted
model a single specified j-cycle on distinct vertices has six ordered
choices of the two half-edges at each vertex, a divisor $2j$ for
starting position and direction, and pairing probability

$$
 \prod_{i=1}^j(3n-2i+1)^{-1}.
$$

With $(n)_j$ ordered choices of vertices this gives the stated
mean in the limit. The count also holds at lengths one and two.
For disjoint cycles the same calculation has the total length
in the falling factorial and pairing probability, yielding the
product of the limiting means. Overlapping distinct cycles have
a union with more edges than vertices in at least one component.
For fixed lengths there are finitely many overlap types, and
$O(n^v)$ choices with pairing probability $O(n^{-e})$ for a union
with v vertices and e edges. These terms vanish.

Under the weighting, first choose the local states with probability
proportional to the number of compatible pairings in (1), then take
a uniform such pairing. Section 3 gives exponential concentration
of the empirical law at the uniform state for any fixed tolerance.
Given the empirical law the states on any fixed list of vertices
are sampled without replacement. Thus they converge jointly to
independent uniform states. Conditional on the states, a fixed list
of compatible matched pairs with $b_e$ pairs at each edge type e
has probability $\prod_e 1/(m_e)_{b_e}$, since the corresponding
bijections are uniform. With exponentially small exceptions all
$m_e$ are bounded below by a positive multiple of n, and
$m_e/n\to q$ in probability. Hence the same overlap bound applies.

At a cycle vertex the two specified positions are independent
conditional on the centre, as proved in Section 1. In one copy
write $Q_1$ for transition on the four colours. The limiting
factor for one disjoint j-cycle relative to the unweighted count
is

$$
 \left(\frac{3}{q}\right)^j
 \frac{\operatorname{tr}((3Q_1)^j)}{(4\cdot 3^2)^j}
 =\operatorname{tr}(Q_1^j)=1+\delta_j,
$$

using $q=3/12$. The trace counts closed sequences of proper centre
colours before division by $3^j$. The denominator in the fraction
gives the centre probability and the two specified neighbour
probabilities at each vertex. This includes length two, when
the two specified neighbours have the same colour. Length one
contributes zero. The factors multiply over disjoint cycles.
Joint factorial moments therefore give the claimed independent
Poisson laws in both models.

For completeness we derive the conditioning conclusion. Put
$W=Y/{\mathbb E}Y$. By (8) the unweighted second moment satisfies

$$
 {\mathbb E}W^2\ \longrightarrow\
 (9/7)^{9/2}=\exp\left(\sum_{j\ge1}\lambda_j\delta_j^2\right).
 \tag{11}
$$

For a fixed k and a fixed vector a of the first k cycle counts,
the conditional mean of W on that event tends to

$$
 w_k(a)=\prod_{j=1}^k(1+\delta_j)^{a_j}\exp(-\lambda_j\delta_j),
$$

with $0^0=1$. Indeed the conditional mean is the ratio of weighted
to unweighted probabilities, whose limits were just proved. The
unweighted limiting probability is positive at each such vector.
The second moment of $w_k(N_1,\ldots,N_k)$ is
$\exp(\sum_{j\le k}\lambda_j\delta_j^2)$ by the Poisson formula.

Let $B_k$ be the conditional mean of W given the first k counts
at order n. Summing over any finite set of count vectors and then
increasing it shows

$$
 \liminf_n {\mathbb E}B_k^2\ \ge\
 \exp\left(\sum_{j\le k}\lambda_j\delta_j^2\right).
$$

Since $\mathbb E(W-B_k)^2=\mathbb E W^2-\mathbb E B_k^2$, (11)
makes this error arbitrarily small in the successive limits n then
k. For fixed k, $B_k-w_k(X_1,\ldots,X_k)$ tends to zero in probability
by tightness and convergence at each count vector. Thus W is
approximated in probability by that finite product in the same
successive limits. This proves the needed small subgraph conditioning
statement without a positivity assumption at loops.

## 6. Simple graphs and the product over all cycles

Simplicity is $X_1=X_2=0$, of limiting probability $e^{-2}>0$.
The probability approximations just proved persist after conditioning
on it. From (8) the first-moment constant is

$$
 (3/5)^{3/2}=\exp\left(\sum_{j\ge1}\lambda_j\delta_j\right).
$$

Thus after normalizing Y by its exponential base to the nth power,
this constant cancels the limiting deterministic exponential in
$w_k$. The base is $\sqrt3$ for Z and $3\sqrt3/2$ for P.

To replace the finite cycle product by $L(G)$, the unweighted
count above gives for every $3\le j\le n$

$$
 {\mathbb E}X_j=\lambda_j
 \prod_{i=1}^j\frac{3(n-i+1)}{3n-2i+1}\ \le\ 2\lambda_j.
$$

Only the first factor can exceed one. The bound increases by just
a constant under conditioning on simplicity. The series
$\sum_j\lambda_j|\delta_j|$ converges, and for $j\ge3$ the logarithm
of $1+\delta_j$ is bounded in absolute value by $2|\delta_j|$.
Consequently the tail log product tends to zero in probability
uniformly as k increases. Also $\log L(G)$ is tight, so the product
and its reciprocal are bounded in probability. This converts the
additive approximations for the normalized counts to the ratios
in the theorem. In particular the limiting random factor has the
law of the almost surely positive finite product
$\prod_{j\ge3}(1+\delta_j)^{N_j}$.

Finally simple labelled cubic graphs are 3-connected with probability
tending to one. Structural events of probability tending to one
also transfer to the uniform unlabelled model. Both facts are
recorded in [Wormald, Sections 2.6 and 3.1](https://users.monash.edu.au/~nwormald/papers/regsurveyfull.pdf#page=13).
Apply them to each fixed tolerance in the ratios, which are invariant
under isomorphism. Conditioning on connectedness and bridgelessness
therefore preserves all the conclusions.

## Checks

[The finite checks](verification/moments.py) verify the local
state counts, pairwise marginals, difference-lattice generators,
arithmetic inequalities and second-moment determinants. They
also compare the type sum to direct enumeration of small labelled
pairings. The asymptotic argument is the proof above.

