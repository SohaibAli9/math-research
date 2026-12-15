# Record counts distinguish trees within three levels

**Theorem.** Two rooted trees of height at most three with equal
record-count polynomials are isomorphic. Height counts vertices along
a longest root path. The conclusion is within this class, and uses
only the single variable of Conjecture 6.13.

More generally, let $F,G$ be forests of stars rooted at their centers,
allowing singleton components. Insert them separately into the same
exterior in the sense of [Section 8 of the main proof](PROOF.md),
with either one or two new ancestors. If the final $Q$ polynomials
agree then $F$ and $G$ are isomorphic. The theorem uses one ancestor
and no side forest.

## 1. Recovering a sequence of power sums

Write $a=1$ or $2$ for the number of added ancestors. Equality of
degrees fixes the common order $m$ of the inserted forests. If the
inserted forest has $k$ components, its contribution to the mean
record count is

$$
 \frac{k}{a+1}+\frac{m-k}{a+2}.
$$

Hence $k$ agrees. Write $b_1,\ldots,b_k$ for the numbers of leaves
attached to the star centers. A singleton has parameter $b_i=0$.
The sum of these parameters is $m-k$.

For a star with parameter $b$ and threshold $x$, let $U$ be the
uniform label of the center, $R=\mathbf1_{U>x}$ and
$Z=1-\max(x,U)$. Given $U$, the number of counted leaves is binomial
with parameters $b,Z$. Thus

$$
 f_{S_{b+1}}(x,1+s)=\mathbb E[(1+s)^R(1+sZ)^b].
$$

For each $r\ge1$ its coefficient of $s^r$ is a polynomial in $b$
of degree at most $r$ whose coefficient of $b^r$ is
$\mathbb E[Z^r]/r!$. On taking the formal logarithm the degree bound
is unchanged, and the coefficient of $s^r b^r$ is
$[z^r]\log\mathbb E e^{z Z}$. Indeed a product contributing to the
highest possible degree must take the highest possible degree in
every factor.

Suppose two different parameter multisets exist. Let $r$ be the
first differing power sum, with difference $\Delta_r$. Then
$2\le r\le k$ by Newton's identities. Take the sum of the logarithms
over components and exponentiate. All coefficients below $r$ agree,
and at order $r$ the difference is exactly

$$
 [s^r]\,(f_F-f_G)(x,1+s)
   =\Delta_r [z^r]\log\mathbb E e^{zZ}.
$$

Write $X_x=(U-x)_+$ and

$$
 M_x(z)=\mathbb E e^{zX_x}=x+\frac{e^{(1-x)z}-1}{z},\qquad
 I_{a,r}=\int_0^1 x^{a-1}[z^r]\log M_x(z)\,dx .
$$

Since $Z=1-x-X_x$, the order-$r$ term of its log moment generating
function is $(-1)^r[z^r]\log M_x(z)$ for $r\ge2$.
The first-difference calculation at $t=1$ in Section 8 applies
unchanged even with arbitrary common side forests. It gives the
difference at $s^r$ of the final polynomials as

$$
 a(-1)^r\Delta_r I_{a,r}.
 \tag{1}
$$

We prove below that $I_{a,r}\ne0$ for every $r\ge2$ and $a=1,2$.
This contradicts equality and proves the theorem.

## 2. Zeros of the truncated-uniform moment generating function

Fix $0<x<1$ and put $c=x/(1-x)$. Apart from the removed zero at the
origin, the zeros of $M_x$ are given by $w=(1-x)z$ with
$e^w=1-cw$. Real zeros of $M_x$ are impossible since it is a positive
expectation on the real axis. Write $w=A+iB$ with $B>0$.
The imaginary part requires $\sin B<0$, and the real and imaginary
parts together give

$$
 A=\log\frac{-cB}{\sin B}=\frac1c+B\cot B.
$$

On $((2j-1)\pi,2j\pi)$ the difference of the middle and right hand
expressions increases from $-\infty$ to $+\infty$, since its
derivative is $((1-B\cot B)^2+B^2)/B$. Thus there is exactly one
upper-half-plane zero $z_j(x)$ per interval. They are simple since
$e^w+c$ cannot vanish at a solution with nonzero imaginary part.
The others are their conjugates.

Each zero varies smoothly in $x$ and tends to $2\pi i j$ as
$x\downarrow0$. For instance the simple zero at $x=0$ continues
locally by the implicit function theorem, and the sign of $\sin B$
places it in the stated interval. We have
$|z_j(x)|>(2j-1)\pi/(1-x)$, so $|z_j(x)|$ tends to infinity as
$x\uparrow1$.

The entire function $M_x$ has order at most one by
$|M_x(z)|\le e^{|z|}$, and $M_x(0)=1$. By
[Hadamard factorization, Theorem 24.1.1](https://bpb-us-w2.wpmucdn.com/faculty.umaine.edu/dist/1/19/files/2022/08/analyticnumbertheory.pdf#page=63),
its genus-one product has only a linear exponential correction in
the logarithm. Consequently for $r\ge2$,

$$
 [z^r]\log M_x(z)=-\frac2r\sum_{j\ge1}\operatorname{Re} z_j(x)^{-r}.
 \tag{2}
$$

The bound on the zeros gives uniform absolute convergence on the open
interval, sufficient for termwise integration.

## 3. A contour on which every contribution has the same sign

Fix $j$ and let $\tau=2\pi j$. For $u=x z_j(x)$ the equation for
the zero implies

$$
 z_j(x)=F(u)=i\tau+u+\operatorname{Log}(1-u)
$$

using the principal logarithm. Indeed the imaginary part of
$(1-x)z_j$ lies between $\tau-\pi$ and $\tau$ and $1-u$ is in the
lower half-plane. Throughout the upper half-plane of $u$,
$\operatorname{Im}F(u)>\tau-\pi>0$. Thus $F$ is holomorphic there
and has no zeros there.

The path $\Gamma$ of $u$ goes from 0 to infinity in the upper
half-plane. Differentiating $x=u/F(u)$ gives

$$
 \int_0^1 x^{a-1}z_j(x)^{-r}\,dx
   = \frac{r}{a+r}\int_\Gamma
               \frac{u^{a-1}}{F(u)^{a+r}}\,du .
 \tag{3}
$$

The omitted exact differential is
$d(u^a/F(u)^{a+r})/(a+r)$, with zero boundary values at both ends.

Deform $\Gamma$ to the path

$$
 u(v)=-v+i\,w(v),\qquad w(v)=\sqrt{e^{2v}-(1+v)^2},\qquad v>0 .
$$

Both paths start at 0, where the integrand is regular. The integrand
has a primitive in the upper half-plane. For the unbounded end, join
points of equal large modulus by a circular arc there. Since
$F(u)=u+O(\log|u|)$ uniformly on such arcs for fixed $j$, the added
integral is $O(|u|^{-r})$ and tends to zero. The new path reaches
each positive radius because $v$ and $w(v)$ increase from zero to
infinity.

By construction $|1-u|=e^v$, so $F(u)$ has zero real part. Its
imaginary part is positive. Write it as $iH(v)$, $H(v)>0$.
We have $w'>0$ and $ww'=e^{2v}-1-v>v$. For $a=1$ the complex number
$u^{a-1}u'=-1+iw'$ is strictly in the second quadrant. For $a=2$,

$$
 u u'=v-ww'-i(w+vw')
$$

is strictly in the third quadrant. The real part of
$i^{-a-r}u^{a-1}u'$ therefore has a fixed nonzero sign depending only
on $a,r$, independent of $j$ and $v$. The remaining multiplier
$H(v)^{-a-r}$ is positive. The integral is convergent, since
$w(v)\sim v$ at zero and $w(v)\sim e^v$ at infinity.

Each term in the integrated sum (2) thus has the same strict sign.
In fact $\operatorname{sgn} I_{a,r}=(-1)^{\lfloor(r-2)/2\rfloor}$ for
$a=1,2$. This gives the required nonvanishing.

## 4. Allowing a fixed additional forest at every center

The same argument permits an arbitrary fixed forest $H$ hanging from
every star center, in addition to the variable number $b$ of leaves,
provided the number of centers is fixed. In other words compare
products of $k$ trees $B(H P_1^{b_i})$ in the same exterior with
$a=1$ or $2$. The inserted order determines $\sum_i b_i$ since $k$
and $H$ are fixed. In the conditional expectation in Section 1 the
extra factor is $f_H(\max(x,U),1+s)$. This has constant term 1 in
$s$ and does not depend on $b$. Hence the leading coefficient in
$b$ at every order $r$ is unchanged. The power-sum proof goes through
verbatim, with no bound on the height of $H$.

## 5. Limits of the argument

This calculation does not allow an arbitrary number of new ancestors.
For example $I_{7,4}=I_{26,5}=0$. These are failures of this particular
coefficient test. Neither zero establishes equality of the full record
polynomials.
Expanding the logarithm gives an exact check.

$$
 I_{a,r}=\sum_{l=1}^r
 \frac{(-1)^{l-1}(a-1)!(r+l)!}{l(a+r+l)!}
 [z^{r+l}]\,(e^z-1-z)^l.
$$

The script [three_levels.py](verification/three_levels.py) tests this
formula against differences of exact record polynomials.
