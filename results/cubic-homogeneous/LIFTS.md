# Random covers of every fixed cubic graph

**Theorem.** Fix any nonempty finite simple cubic graph H, even
one with no 2-homogeneous colouring. Over each vertex put N labelled
vertices. For each base edge join the two corresponding fibres
by an independent uniform perfect matching. Write G for this
random lift and $n=N|V(H)|$. With four named colours let Z be
the number of solutions and P the number of proper colourings.
Then as N tends to infinity,

$$
 \frac{Z}{3^{n/2} L(G)}\ \longrightarrow\ 1,\qquad
 \frac{P}{(3\sqrt3/2)^n L(G)}\ \longrightarrow\ 1
$$

in probability. Here $L(G)=\prod_C(1+3(-1/3)^{|C|})$ over
unoriented simple cycles without a chosen starting point.
The log of $L(G)$ is tight. Thus for every fixed base, almost
all these covers have exponentially many 4-solutions.

For a connected bridgeless base the lifts are bridgeless and
connected with probability tending to one. In particular every
one of the seven obstructions in [PROOF.md](PROOF.md) has
connected bridgeless four-soluble covers of every sufficiently
large covering degree. This does not exclude special families
of insoluble covers.

The [three-colour extension](FALL-LIFTS.md) obtains a fall
three-colouring with probability tending to one. It also extends
the moment estimates here to every fixed positive integer order.

For background on small subgraph conditioning for lifts see
[Greenhill, Janson and Ruciński](https://arxiv.org/abs/0907.0958)
and [Nir and Pérez Giménez](https://arxiv.org/abs/2109.13347).
The proof uses the framework of [RANDOM.md](RANDOM.md). A
difference here is that neither the fibres nor the three
positions at a vertex can be treated as exchangeable in the
entropy argument. We prove the needed separate-function bounds.

## 1. Two norm bounds

All norms use uniform probability measures and all functions
are nonnegative. Let X,Y,Z be uniform on the 18 ordered triples
of three available labels using exactly two of them. Then

$$
 \mathbb E f(X)g(Y)h(Z)\le
 \|f\|_{6/5}\|g\|_{6/5}\|h\|_{6/5}.
 \tag{1}
$$

To prove this, use labels modulo three. Allowed triples have
nonzero sum. Order the fifth roots of the values of f as
$(x+y+z,x+y,x)$ and the fifth roots for g similarly with
new variables, all nonnegative. Denote the two ordered triples
of roots by a,b. The index permutations are affine maps on
the field. Conditional on the third label, the six terms of
the sum in the other two labels can thus be written

$$
 H_k=\sum_{i+\epsilon j\ne k} a_i^5 b_j^5
$$

for a common $\epsilon\in\{1,-1\}$ and k ranging over the
three values. Hölder against h proves (1) if the sixth power
mean of $H_k/6$ is at most the sixth power of the first two
norms multiplied together. Equivalently,

$$
 64\left(\sum_i a_i^6\right)^5\left(\sum_j b_j^6\right)^5
       -27\sum_k H_k^6\ \ge\ 0.
 \tag{2}
$$

After substituting the ordered roots above **every coefficient
is nonnegative**. [lifts.py](verification/lifts.py) checks this
with integers. There are $\binom{32}2^2=246016$ coefficients
for each sign. Here is the full recipe. For each triple of
root variables index a monomial by the exponents i,j of y,z,
the remaining exponent of x being $30-i-j$. For a product of
degree 30 in the roots with exponents $pu,pv,30-pu-pv$, its
coefficient is

$$
 \binom{pu}{j}\binom{p(u+v)-j}{i}
$$

with out-of-range terms zero. Use $p=6$ and multinomial
coefficients of order five for the first term in (2). For
the second, multiply the six-term polynomial by itself six
times counting the multiplicities of indices 0 and 1 on
each side. Use $p=5$ in the same coefficient formula. The
program checks all pairs of monomials, including the nine
zero coefficients for each sign, and independently evaluates
the sum of coefficients. This proves (1) by a finite check.

For a uniform directed edge $(U,V)$ of $K_4$ we also have

$$
 \mathbb E f(U)g(V)\le\|f\|_{4/3}\|g\|_{4/3},
 \tag{3}
$$

strict if both functions are nonzero and either is nonconstant.
Indeed normalize f to have mean one. Conditional on V, the
mean of $f(U)$ is $(4-f(V))/3$. On $0\le x\le4$ put $y=x-1$.
Then

$$
 x^{4/3}\ \ge\
 1+\tfrac43 y+\tfrac29 y^2-\tfrac4{81}y^3+\tfrac1{243}y^4
$$

strictly off 1. The third-order Taylor remainder divided by
$y^4$ decreases with x by the integral formula, since the
fourth derivative decreases. At 4 the right side is six,
strictly below $4^{4/3}$. Use continuity at zero. Averaging
and taking the tangent for the third power at 1 gives

$$
 (\mathbb E f^{4/3})^3\ \ge\
 \mathbb E(1-(f-1)/3)^4 .
$$

This proves (3) by Hölder and the constant case by Jensen.
Both (1) and (3) tensorize to two independent copies by applying
the bounds successively in the two coordinates. For strictness in (3),
equality first forces both outer slice norms to
be constant by scalar (3). They are then positive, and equality
on every allowed pair of slices forces each slice to be constant.

## 2. A unique entropy maximum

Use $r=1,2$ copies. As in RANDOM.md write $s=4^r$, $d=3^r$,
and F for the compatible-label graph on the $s$ centre labels.
There are $A=72^r$ possible ordered states at a vertex in the
Z model and $A=108^r$ for P. A state consists of the centre
and the three neighbour labels in the order of the three base
links there. In the P model (1) holds by independence.

Let $\rho_v$ be the empirical state distribution on the N vertices
over base vertex v, with centre law $p_v$. The joint law of
the centre and the intended neighbour on each incident edge e
is $\pi_e$, with the transpose used at its other end. Only
such consistent laws can be matched. The number of ways to
choose the states in each fibre is the multinomial coefficient.
The probability that the matching on e respects the states
is $\prod_{ij}(N\pi_e(i,j))!/N!$. Thus the exponent per N
in the moment sum is

$$
 \sum_v H(\rho_v)-\sum_e H(\pi_e),
$$

with an $O(\log N)$ error in the logarithm of each term. Let
D again denote relative entropy from each uniform reference.
Conditioning on the centre, (1) applied to the three different
neighbour densities to the power $5/6$ gives

$$
 D(\rho_v)\ \ge\ \tfrac56\sum_{e\ni v}D(\pi_e)-\tfrac32D(p_v).
$$

The Jensen step is the one in Section 3 of RANDOM.md, applied
to the three separate marginals. On $e=uv$ use (3) with the
two centre densities to the power $3/4$, obtaining

$$
 D(\pi_e)\ \ge\ \tfrac34\big(D(p_u)+D(p_v)\big).
$$

The latter is strict if either centre distribution is nonuniform.
Summing gives $\sum_vD(\rho_v)-\sum_eD(\pi_e)\ge0$ by cubicity.
Equality forces all centres uniform, then every edge law uniform,
then the uniform state law in every fibre. The number of types
is polynomial in N for this fixed base, so the part outside any
fixed neighbourhood of uniformity is exponentially negligible.

## 3. Comparing local count laws

Write $b=|V(H)|$ and $m=|E(H)|=3b/2$. Draw N independent
uniform local states in each fibre. Record centre counts
$a_v(i)$ and counts $M_e(i,j)$ of the oriented incidence types.
At a vertex v the three outgoing tables have the same row
totals $a_v$. Matched ends require transpose tables, so the
column totals on $e=uv$ are $a_v$ when the row totals are
$a_u$. Let $p_N(a)$ be the multinomial probability at a for
N uniform centre labels. Given the centre counts, for each
centre label i the three rows of neighbour counts arise from
$a_v(i)$ independent draws from the conditional neighbour
triple law. These draws are independent across i and v.

In each such law the counts in two different slots have zero
cross-covariance, by pairwise independence. The covariance
on the three sum-zero row spaces for a single draw is $I/d$,
in both models. Also in both cases the difference lattice
is the full product of the three integer sum-zero lattices.
We can change one neighbour entry between any two allowed
labels while leaving the other two slots fixed, by choosing
a prefix admitting both in each copy. Thus in any fixed
$K\sqrt N$ window about the uniform counts, the local central
limit estimates for the conditional counts in the two models
are asymptotically identical, uniformly. Use the Fourier
argument of Section 4 in RANDOM.md on these three row spaces.

We make explicit why it is enough to sum on these windows.
Define $U_e=M_e-N{\bf1}/(sd)$ on the allowed directed labels
of F and $t_v=a_v-N{\bf1}/s$. Norms on edge tables sum over
just the $sd$ allowed entries. The negative quadratic exponent
of the count probabilities and pairing factors together,
apart from their common exponential base, is

$$
 -\frac{s}{2N}\left(d\sum_e\|U_e\|^2-
                          2\sum_v\|t_v\|^2\right).
 \tag{4}
$$

In fact the centre laws contribute $-s\sum_v\|t_v\|^2/(2N)$.
Each directed incidence from v contributes
$-sd(\|U_e\|^2-\|t_v\|^2/d)/(2N)$ from its conditional
row laws. The factorials on e add $sd\|U_e\|^2/(2N)$ once.
These computations use pairwise independence only to second
order.

For fixed marginal deviations $t_u,t_v$, minimize $d\|U_e\|^2$
on a single edge subject to those row and column sums. If Q
is the transition matrix of F, the minimum is the quadratic
form on $(t_u,t_v)$ of the inverse of

$$
 \begin{pmatrix} I&Q\\ Q&I\end{pmatrix}
 \tag{5}
$$

on the two sum-zero spaces. Indeed the matrix of the map from
the allowed entries to the two margins multiplied by its transpose
is d times (5). The other directions add a positive squared norm.
For every nonconstant eigenvalue $\lambda$ of Q, (4) after
this minimization has the base-vertex precision matrix

$$
 K_\lambda=\frac{(1+2\lambda^2)I-\lambda A_H}{1-\lambda^2}
$$

with the factor $s/N$ understood and $A_H$ the base adjacency
matrix. It is positive definite since $|\lambda|\le1/3$,
$1+2\lambda^2>3|\lambda|$ and H is cubic. Hence the full
quadratic form inside the parentheses in (4) is positive
definite.

For a fixed sufficiently small neighbourhood of uniform counts
the tilted Fourier estimate in RANDOM.md applies uniformly to
each row and centre probability. The resulting errors in the
exponent are at most a constant times the cube of the full
displacement divided by $N^2$. The positive form in (4)
absorbs these errors. The powers of N accompanying this
Gaussian bound are $N^{-D/2}$ after division by the exponential
base, where

$$
 D=b(s-1)+m(sd-2s+1).
$$

Indeed each vertex contributes $s-1$ centre dimensions,
each directed incidence $s(d-1)$ conditional dimensions, and
the factorials give back $sd-1$ per edge. D is also the
dimension of the sum over compatible counts. For each edge
the support between row and column labels is a connected
bipartite graph. This follows since F is connected and
non-bipartite. Thus its margin equations have rank $2s-1$,
by a spanning tree. One can use the first $s-1$ counts at
each vertex and the entries off such a tree on each edge as
free integer coordinates, solving for the rest along the
tree. Consequently the sum of the normalized bounds outside
$K\sqrt N$ tends uniformly to zero as K increases. Beyond
the fixed neighbourhood use Section 2.

This proves that the two moment sums agree asymptotically
after removing their respective factors $A^{Nb}$. Indeed
each is that factor times the sum of local count probabilities
times $\prod_e (\prod_{ij}M_e(i,j)!/N!)$ with the denominators
taken once per edge. The normalized base for the rth moment
is $(A^b/(sd)^m)^N$.

## 4. The central sum in the proper-colouring model

We now compute the common constant. Let $p_{2,N}(a,a')$ be
the probability of the two margins of N independent uniform
directed edges of F. In the P model the three rows in Section 3
are genuinely independent given the centres. Equivalently, for
fixed centre counts a and $a'$ on two fibres, the probability
that a uniform matching is proper in every copy is

$$
 \left(\frac ds\right)^N
 \frac{p_{2,N}(a,a')}{p_N(a)p_N(a')}.
$$

To see this, first draw both lists of labels independently
uniformly and pair them. Properness conditions each paired
sample to be a uniform directed edge of F. Apply Bayes' formula
to the margins. Matching probabilities for different base edges
multiply conditional on the centre labels, and these probabilities
depend only on the margins. Thus after extracting the exponential
base the moment of P is exactly

$$
 \sum_{(a_v)}\left(\prod_v p_N(a_v)\right)
       \prod_{uv\in E(H)}
       \frac{p_{2,N}(a_u,a_v)}{p_N(a_u)p_N(a_v)} .
$$

The covariance for the edge margins after rescaling by
$\sqrt{N/s}$ is (5). Their difference lattice is the product
of the two ordinary integer sum-zero lattices. The spanning-tree
argument of Section 3 proves this by taking differences of
integer tables of total N, or use length-two walks between
labels on the same side of the support. Hence the lattice
volumes cancel in the displayed ratios. Use the local Gaussian
limits and sum in the vertex deviations. Section 3 bounds the
tails even when just the margins leave a bounded rescaled window.

For each nontrivial eigenvalue of Q the edge factors contribute
$(1-\lambda^2)^{-m/2}$, and the vertex Gaussian sum contributes
$(\det K_\lambda)^{-1/2}$. The product is

$$
 \left((1-\lambda^2)^{m-b}
 \det\big((1+2\lambda^2)I-\lambda A_H\big)\right)^{-1/2}
 =\det(I-\lambda B)^{-1/2},
$$

where B is the matrix for following a directed edge of H by
another without immediate reversal. For the identity write
$S,T$ for the tail and head incidence matrices with directed
edges as rows, and R for reversal. Then
$B=TS^{\mathsf T}-R$. Factor out $I+\lambda R$, of
determinant $(1-\lambda^2)^m$, and use
$(I+\lambda R)^{-1}=(I-\lambda R)/(1-\lambda^2)$
and the identity for $\det(I+AB)$ and $\det(I+BA)$.
The remaining determinant uses $S^{\mathsf T}T=A_H$
and $S^{\mathsf T}RT=3I$, giving the displayed formula.

In particular for $Y=Z$ or P, with the corresponding
exponential base per vertex $\mu=\sqrt3$ or $3\sqrt3/2$,

$$
 \mathbb EY\sim \mu^n\det(I+B/3)^{-3/2},\qquad
 \frac{\mathbb EY^2}{(\mathbb EY)^2}\longrightarrow
             \det(I-B/9)^{-9/2}.
 \tag{6}
$$

Here Q has eigenvalues $-1/3$ three times besides 1 in
one copy. In two copies the nontrivial eigenvalues are
$-1/3$ six times and $1/9$ nine times.

## 5. Cycle fluctuations

Put $\lambda_j=\operatorname{tr}(B^j)/(2j)$ for $j\ge3$ and
$\delta_j=3(-1/3)^j$. For any finite set of lengths the cycle
counts converge jointly to independent Poisson variables of
means $\lambda_j$. Under weighting by $Y/\mathbb E Y$ the
means become $\lambda_j(1+\delta_j)$.

Here are details. A cycle with starting point and direction
projects to a closed nonbacktracking walk, including the last
transition back to the first edge. These are counted by the
trace even for walks that are powers of shorter ones. For a
fixed such walk let $k_v$ count its visits to v and $l_e$ its
traversals of the undirected base edge e. The expected number
of injective lifts of the positions along that walk is

$$
 \frac{\prod_v(N)_{k_v}}{\prod_e(N)_{l_e}}.
$$

Indeed the numerator selects distinct vertices in each fibre
and the denominator specifies matching probabilities. With
no immediate reversal, requested pairs in a matching have
distinct endpoints. For fixed length the expression tends
to one. Divide the total over all walks by $2j$ for the
choice of start and direction in the lift. The same calculation
for ordered lists with disjoint lifted vertices gives the
product of the means in each joint factorial moment.
Overlapping distinct cycles have a union with more edges than
vertices. As in RANDOM.md they contribute $o(1)$.

Under the weighting, first choose the local states with weight
proportional to the number of compatible matchings and then
sample the matchings. The empirical state laws in every fibre
concentrate exponentially at the uniform law by Section 2.
Given their counts the states in each fibre are exchangeable.
Thus on fixed distinct vertices they converge jointly to
independent uniform states. Conditional on the states each
requested matching on one edge-label type is a uniform bijection.
For a fixed list of compatible pairs the ratio to unrestricted
matching probability per pair tends to $sd$ in one copy,
since the type has $N/(sd)+o_{\mathbb P}(N)$ entries. The
ratios for fixed lists are bounded when all entries exceed a
fixed positive multiple of N, and the exceptional probabilities
are exponentially small. This also handles overlaps. Along
one j-cycle each prescribed pair of positions given its centre
has probability $1/d^2$ by pairwise independence. Summing over
proper centre sequences gives the total multiplier

$$
 \frac{(sd)^j}{(s d^2)^j}
           \operatorname{tr}((dQ)^j)=1+\delta_j
 \quad(s=4,\ d=3).
$$

This proves the two Poisson claims by factorial moments.
Lengths with zero mean are absent and can be omitted.

Since the row sums of B are two, the logarithm series for
both determinants in (6) converge absolutely. The two
constants there are respectively
$\exp(\sum_j\lambda_j\delta_j)$ and
$\exp(\sum_j\lambda_j\delta_j^2)$. The conditional expectation
proof of Section 5 of RANDOM.md therefore gives the stated
approximation using bounded cycle lengths, in successive limits.

For the full product, the expected number of injective lifts
of the positions of any projected walk is at most one even
at growing length. If any $k_v>N$ it is zero. Otherwise
$l_e\le k_v$ at each incidence and $\sum_{e\ni v}l_e=2k_v$.
Since $\log (N)_i$ is concave in the integer index i and is
zero at zero, we have
$\sum_{e\ni v}\log (N)_{l_e}\ge2\log (N)_{k_v}$, also true
for $k_v=0$. Sum over v to bound the ratio above. Consequently
$\mathbb E X_j\le\lambda_j$ at every length. The absolute
convergence of $\sum_j\lambda_j|\delta_j|$ proves tightness
and the claimed full-product formula as in RANDOM.md.

Finally, a covering of a bridgeless graph is bridgeless since
cycles lift to unions of cycles. For connected H relabel each
fibre along a spanning tree to make those matchings the identity.
The other $m-b+1$ matchings are still independent uniform
permutations. Disconnection requires a common invariant subset
of size at most $N/2$. By a union bound its probability is at most
$\sum_{i=1}^{\lfloor N/2\rfloor}\binom Ni^{-(m-b)}=o(1)$
since $m-b=b/2\ge2$. This proves the final assertion.

