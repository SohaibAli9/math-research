# Almost all cubic graphs have a fall three-colouring

A proper three-colouring in which every vertex sees the other
two colours is a **fall three-colouring**. Equivalently the three
classes are independent dominating sets. Use three named colours.
Write $Z_3(G)$ for the number of such colourings.

**Theorem.** For a uniformly random labelled simple cubic graph
on n vertices, as even n tends to infinity,

$$
 \frac1n\log Z_3(G)\ \longrightarrow\ \frac12\log(3/2)
 \quad\text{in probability}.
$$

In fact $Z_3(G)/(3/2)^{n/2}$ converges in distribution to a
strictly positive finite random variable specified in Section 4.
The probability statement about the logarithm also holds for
a uniform isomorphism class and for either model restricted to
connected bridgeless inputs. In particular **almost all cubic
graphs have minimum homogeneous palette three**. Fewer than three
colours are impossible at any cubic vertex.

This is an asymptotic result. It leaves open the existence of
arbitrarily large exceptional graphs. The method is small subgraph
conditioning, as in [RANDOM.md](RANDOM.md). That file gives the
configuration count and the lattice and conditioning arguments.
We derive all changes needed here. In particular the three-colour
local law lacks the pairwise independence used there.

The [random lift extension](FALL-LIFTS.md) gives another proof
of the entropy inequality. It allows arbitrary fixed moment order
and works even when the three incident edges are distinguished.

## 1. The entropy estimate on triples

Use one or two ordered copies, $r=1,2$. The graph F of compatible
centre labels is now the r-fold tensor power of $K_3$. Thus

$$
 s=3^r,\quad d=2^r,\quad 2h=sd,\quad q=3/(2h),\quad A=18^r.
$$

The local law with centre fixed in one copy is uniform on the
six nonconstant triples of the two remaining colours, which we
denote by signs. Different copies are independent. In the entropy
proof one can use the same test function at all positions, since
we only need the law at a uniformly selected position. We prove,
for any nonnegative f on the possible neighbour labels, that

$$
 {\mathbb E}\prod_{i=1}^3 f(X_i)
 \ \le\ \|f\|_{11/9}^3 .
 \tag{1}
$$

Normalize f to have mean one, the zero case being immediate.
In two copies write $f(x,y)=1+ax+by+cxy$. Here $|c|\le1$.
For a nonconstant uniform sign triple the mean of each entry
and of the product of all three is zero. The product at two
different positions has mean $-1/3$. Expanding gives

$$
 {\mathbb E}\prod_{i=1}^3 f(X_i)
 =1-a^2-b^2+c^2/3+2abc/3\ \le\ 1+c^2/3.
$$

One copy is included by taking $b=c=0$. Put $p=11/9$. Averaging
first given xy and using Jensen gives

$$
 {\mathbb E} f^p \ge \tfrac12\big((1+c)^p+(1-c)^p\big)
 \ge 1+\tfrac12p(p-1)c^2 .
$$

Indeed the second derivative of the middle expression is at
least $p(p-1)$ by convexity of $x^{p-2}$ and continuity gives
the endpoint bounds. Raising to the power $3/p$ and taking the
tangent at 1 proves (1).

## 2. The entropy estimate on edges

For a uniform oriented edge $(I,J)$ in F, and any nonnegative
f on its vertices, we claim

$$
 {\mathbb E} f(I)f(J)\ \le\ \|f\|_{21/16}^2
 \tag{2}
$$

strictly for nonconstant f. One copy is immediate by averaging
over unequal labels. For two copies set $p=21/16$ and write
$x_{ij}$ for the nine values of f, normalized to mean one.
Let $R_i,C_j$ be row and column sums. We have

$$
 {\mathbb E} f(I)f(J)=
 1+\frac{\sum(x_{ij}-1)^2-\sum(R_i-3)^2-\sum(C_j-3)^2}{36}.
$$

It suffices to show for every row of three nonnegative entries
$x_i$ that

$$
 \sum_i x_i^p\ \ge\
 3+p\sum_i(x_i-1)+\frac p8
 \left(\sum_i(x_i-1)^2-\Big(\sum_i(x_i-1)\Big)^2\right),
 \tag{3}
$$

with equality only when they are all one. Indeed sum over the
rows, divide by nine and apply the tangent for the power $2/p$.

**Proof of the row inequality.** The left side minus the right
side equals

$$
 F(x)=\sum_i x_i^p+\tfrac p4\sum_{i<j}x_ix_j
        -\tfrac{3p}{2}\sum_i x_i-3+\tfrac{15p}4 .
$$

It tends to infinity as the norm tends to infinity in the
nonnegative orthant. Set $d_0=p-1=5/16$ and $t=\sum x_i$.
At a minimum each positive entry must satisfy

$$
 x_i^{d_0}+(t-x_i)/4=3/2.
 \tag{4}
$$

A zero entry would require $t\ge6$ by the one-sided derivative.
With exactly one positive entry this contradicts (4), since
$6^{d_0}>3/2$. With two, summing (4) gives
$3=x_1^{d_0}+x_2^{d_0}+t/4\ge t^{d_0}+t/4>3$ after reordering.
The all-zero point also violates the derivative test.

The strictly concave function $x^{d_0}-x/4$ takes any specified
value at most twice on the positive axis. If there are two
distinct entries, its derivative is negative at the larger
value. Two entries at that larger value would give a negative
second derivative of F in the direction increasing one and
decreasing the other. Hence the entries would have to be
$a,b,b$ with $a>b>0$. Equation (4) implies $b<1$ and

$$
 a=(3/2-b/2)^{1/d_0},\qquad
 H(b)= b^{d_0}+\tfrac14\big((3/2-b/2)^{1/d_0}+b\big)-3/2=0.
$$

But $H(1)=0$ and $H'(b)>0$ on $0<b<1$. To check the sign put
$u=1-b$ and write

$$
 H'(b)=\tfrac5{16}(1-u)^{-11/16}+\tfrac14
          -\tfrac25(1+u/2)^{11/5}.
$$

Taylor expansion through degree three at zero gives a lower
bound, since the fourth derivative of the first power is positive
and of the last power before subtraction is negative. The four
coefficients of this lower bound are

$$
 \tfrac{13}{80},\quad -\tfrac{1441}{6400},\quad
 \tfrac{50457}{1024000},\quad \tfrac{12942677}{81920000}.
$$

For $0\le u\le2/3$ the first two terms alone are positive. For
$2/3\le u\le1$ drop the quadratic term and use
$u^3\ge4u/9$ to obtain a positive linear lower bound. This
proves the derivative claim. Thus all three entries at a minimum
are equal, and (4) forces them to be one. This proves (3) and (2).

**Global consequence.** Use the notation of Section 3 of RANDOM.md,
now writing m for the centre law and $\pi$ for the symmetric law
of an oriented incidence. With the density of the averaged
neighbour law raised to the power $9/11$ at each position,
(1) gives

$$
 D(\rho)\ \ge\ D(m)+\tfrac{27}{11}\big(D(\pi)-D(m)\big).
$$

With the centre density raised to $16/21$, (2) gives
$D(\pi)\ge(32/21)D(m)$, strictly for nonuniform m. Therefore

$$
 D(\rho)-\tfrac32D(\pi)
 \ \ge\ \tfrac{21}{22}D(\pi)-\tfrac{16}{11}D(m)\ \ge\ 0.
$$

Equality requires the entire local law to be uniform. This proves
exactly the strict global maximum needed for the type sum.

## 3. Covariance and determinants

Keep (1) of RANDOM.md, with $Y=Z_3$. The directed difference
lattice has the same description as there. At a fixed centre the
first two neighbours can be chosen different in every copy, leaving
the last neighbour unrestricted among compatible values. This
gives every unit difference within one outgoing row. Centre
changes generate the transfers of three units. The label graph
is connected and contains a triangle in each case, so the two
covolumes are unchanged as functions of s and h.

Let T be the block diagonal matrix on oriented edges of F that
keeps the initial label i and sends $i\to j$ to $i\to k$
with the conditional probability of seeing k at a second slot
given j at the first one. Each block is the r-fold tensor power
of the matrix with diagonal $1/3$ and off-diagonal $2/3$.
Let R be the permutation matrix reversing an oriented edge.
Use subscript 0 to denote restriction to the sum-zero space
in the relevant dimension. The one-vertex covariance there is

$$
 \Sigma=q C_0,\qquad C=I+2T.
$$

This follows by summing the three equal-position terms and
the six ordered distinct-position terms in the second moment.
C is positive definite since the possible eigenvalues of T
are $1,-1/3,1/9$.

Define the isometry U from undirected counts to symmetric directed
counts by $Uu=\widetilde u/\sqrt2$. On the respective sum-zero
spaces the combined Gaussian precision after Stirling is
$V=2U^{\mathsf T}C_0^{-1}U-I$. In fact the local probability
exponent is $-\widetilde u^{\mathsf T} C_0^{-1}\widetilde u/(2nq)$
and the factorials add $\|u\|^2/(2nq)$. The local probability
prefactor now has the covariance factor
$1/\sqrt{\det C_0}$ in place of $3^{-(s-1)/2}$ in the general
lattice formula before cancellation with the covolume.
The full prefactor after summing and cancelling both covolumes
is $1/\sqrt{\det C_0\det V}$.

We compute this determinant and check positivity. With
$UU^{\mathsf T}=(I+R)/2$ on the sum-zero space, use
$\det(I+AB)=\det(I+BA)$ to obtain

$$
 \det C_0\det V
 =\det\big(C+(2I-2C)UU^{\mathsf T}\big)_0
 =\det(I-2TR)_0.
 \tag{5}
$$

The same identity holds if 2 in $C=I+2T$ is replaced by any
$t\in[0,2]$, with right side $\det(I-tTR)_0$. The coefficient
2 multiplying $U^{\mathsf T} C_0^{-1} U$ in V stays fixed.

Put $Q=TR$ for **one** copy. For r copies the corresponding
matrix is $Q^{\otimes r}$. In one copy Q goes from $(i,j)$
to $(k,i)$, returning to $k=j$ with probability $1/3$ and
using the third label with probability $2/3$. Its eigenvalues are

$$
 1,\quad 1/3,\quad z,z,\bar z,\bar z,\qquad
 z=(-1+i\sqrt2)/3.
$$

For example index a state by $i\pmod3$ and the sign $j-i=\pm1$.
On functions constant in i the transition keeps the sign with
probability $2/3$ and reverses it otherwise. On each nonconstant
Fourier mode in i the two by two matrix has trace $-2/3$ and
determinant $1/3$, giving the other eigenvalues. In either tensor
power used here every real eigenvalue away from the constants
is at most $1/3$. Consequently (5) stays nonzero along the
whole interval of t. The symmetric matrix V is the identity at
zero and remains positive definite at two. This also supplies
the positive Gaussian bound required for the intermediate tail
estimate in Section 4 of RANDOM.md. All other steps of that
estimate apply unchanged.

Thus with $\mu=\sqrt{3/2}=18/6^{3/2}$,

$$
 \mathbb E Z_3^r\ \sim\ \mu^{rn}
 \prod_{\lambda\ne1,\ \lambda\in\operatorname{spec}(Q^{\otimes r})}
 (1-2\lambda)^{-1/2},
$$

where the product uses multiplicity and takes the positive
inverse square root of the determinant. In particular
$\mathbb E Z_3\sim(3\sqrt3/11)\mu^n$.

## 4. Conditioning

Put $\lambda_j=2^j/(2j)$ and

$$
 \delta_j=\operatorname{tr}(Q^j)-1
          =3^{-j}+2z^j+2\bar z^j.
$$

The joint factorial moment proof of Section 5 of RANDOM.md still
applies, with one change in the cycle calculation. Given a cycle
centre i and the preceding colour j, the next colour k now has
conditional probability $Q_{(i,j),(k,i)}$. At a prescribed pair
of incident slots the factor for the centre and the first neighbour
is $1/6$ before that transition. The pairing ratio $3/q=6$
cancels it. Summing around a cycle gives $\operatorname{tr}(Q^j)$
at length j. Thus the limiting Poisson means under weighting by
$Z_3/\mathbb E Z_3$ are $\lambda_j(1+\delta_j)$.
The loop factor vanishes, $\delta_2=-1/3$, and for $j\ge3$ we
have $\delta_j>-1$ by $4|z|^j\le4/3^{3/2}<1$.

The eigenvalues in the two-copy determinant consist of the two
copies of the nontrivial one-copy eigenvalues, their pairwise
products and the constant eigenvalue. Write $\alpha,\beta$ for
nontrivial one-copy eigenvalues. Since $|2\alpha\beta|\le2/3$,

$$
 \lim_n\frac{\mathbb E Z_3^2}{(\mathbb E Z_3)^2}
 =\left(\prod_{\alpha,\beta}(1-2\alpha\beta)\right)^{-1/2}
 =\exp\left(\sum_{j\ge1}\lambda_j\delta_j^2\right)<\infty.
$$

The last identity follows by the absolutely convergent logarithm
series for the products of eigenvalues. This is the second moment
identity used in the conditional expectation proof in RANDOM.md.

Let $N_j$ be independent Poisson variables of means $\lambda_j$.
Conditioning on no loops or parallel pairs gives the limit law

$$
 \frac{Z_3}{\mu^n}\ \Longrightarrow\
 \frac{3\sqrt3}{11}\ e^{4/3}
 \prod_{j\ge3}(1+\delta_j)^{N_j}e^{-\lambda_j\delta_j}.
$$

Indeed the first two exponential factors give $e^{4/3}$ when
those two counts vanish. The finite products approximate the
order-n variable in the successive limits by the conditional
expectation argument. The infinite compensated product converges
to a positive finite variable almost surely. Its log from length
three onward is a convergent deterministic sum of
$\lambda_j(\log(1+\delta_j)-\delta_j)$ plus independent centred
terms of summable variances $\lambda_j\log^2(1+\delta_j)$. Use
the square-summable independent series theorem, or the $L^2$
martingale convergence theorem. Keeping the compensation matters
here since $\sum\lambda_j|\delta_j|$ need not converge.

This gives the assertion about the logarithm and hence the
existence result. Transfer to unlabelled and connected bridgeless
graphs is as in Section 6 of RANDOM.md. The arithmetic, local laws,
determinants and small pairing totals have exact checks in
[moments.py](verification/moments.py).

## 5. Separate check of the first moment

For an even n in the pairing model choose class sizes $n_0,n_1,n_2$
with sum n. The number of edges between the two classes other
than i must be $e_i=3(n/2-n_i)$ by the three degree equations.
At a vertex of class j there are two incident colours, one
repeated. In that class the number where the label opposite the
pair indexed by i and j is repeated is $e_i-n_j$ for $i\ne j$.
Hence a separate exact formula is

$$
 \mathbb E Z_3 =
 \frac{3^n n!}{(3n-1)!!}
 \sum_{n_0+n_1+n_2=n}
 \frac{\prod_i e_i!}{\prod_{i\ne j}(e_i-n_j)!}.
$$

Terms with any negative count are omitted. The multinomial for
the three classes cancels the three numerator class factorials
from choosing the two multiplicity groups in each class. Each
vertex then has three choices for the singleton position. Pairing
the directed incidences gives the three factorials $e_i!$.

For n equal to 100, 200 and 400 the exact expectations divided by
$(3/2)^{n/2}$ are respectively 0.470775398, 0.471573879 and
0.471975055 to nine decimals, compared with $3\sqrt3/11$
approximately 0.472377493. The direct pairing sums at n equal
to six are 113,374,080 for $Z_3$ and 1,637,625,600 for $Z_3^2$,
before dividing by the number of pairings. Both agree with the
directed type enumeration.

