# All sufficiently large odd class numbers

**Asymptotic result for Kourovka 20.51.** Every odd integer
$t\ge 30\cdot9^{10^{10}}$ is the number of conjugacy classes of a finite
nonabelian group of odd order. In fact one can use only the primes 3 and
7 in the group order. When $t\bmod16$ is $1,3,9$ or $11$, one can use a
3-group of exponent three and nilpotency class two.

This is a written proof with [small exact checks](verification/check_matrices.py).
The [overall proof](CLASS_THEOREM.md) uses other groups at smaller targets.
The cutoff here is a sufficient bound from the
proof, with considerable slack. The construction is an existence argument
and does not require storing a group of the indicated size.

The approach is to realize a class count as a sum of powers of nine.
A family of Hankel matrices controls its leading part. A second matrix
can change individual summands by a factor of nine. We arrange three
types of changes whose integer combinations fill the remaining gap.

## 1. Two group constructions from the same matrix

All matrices in the construction are over $\mathbb F_3$. Suppose $M(\xi)$
is an $m$ by $m$ matrix of homogeneous linear forms in $N$ coordinates of
$\xi$, including a coordinate $u$. Put $\nu(M)=m-\operatorname{rank}M$
and $W(M)=9^{\nu(M)}$. For each of the pairs

$$
 (\lambda_0,\lambda_1)=(1,1)\quad\text{or}\quad(15,7)
$$

we can realize the class count

$$
 K=\sum_{\xi\in\mathbb F_3^N} \lambda_{[u\ne0]} W(M(\xi)).
 \tag{1}
$$

For the first pair take the group $P(M)$ of triples
$(a,b,c)\in\mathbb F_3^m\times\mathbb F_3^m\times \mathbb F_3^N$
with product

$$
 (a,b,c)(a',b',c')=(a+a',b+b',c+c'+F(a,b')),
 \qquad \xi\cdot F(a,b')=a^\mathsf T M(\xi)b'.
$$

Bilinearity gives associativity, the zero identity, inverse
$(-a,-b,-c+F(a,b))$ and exponent three. The commutator is central with
last coordinate $F(a,b')-F(a',b)$. For a fixed $(a,b)$ the classes over it
are cosets in the last coordinate of the image of this commutator map.
Their number is the size of the annihilator of that image. Summing first
over $\xi$ counts the left and right kernels of $M(\xi)$ independently,
giving (1). When $M$ is not identically zero the group is nonabelian.

For the other pair put $Q=P(M\oplus[u])$, adjoining one scalar block
using the **same** central coordinates. Let $G=C_7\rtimes Q$ act through
the extra left coordinate of $Q$ by multiplication by powers of 2 modulo 7.
The kernel of this action is $P(M)\times C_3$. Write $K_0,K_1$ for the
unweighted sums with $u=0$ and $u\ne0$. Then $k(Q)=9K_0+K_1$ and
[the one-summand formula](PROOF.md#32-coprime-semidirect-products) gives

$$
 k(G)=9K_0+K_1+2\cdot3(K_0+K_1)=15K_0+7K_1 .
$$

The orders are $3^{2m+N}$ and $63\cdot3^{2m+N}$, respectively. Their
residues modulo 16 are $\pm3^{2m+N}$, with the positive sign for $P$.
These are also the residues of (1). Indeed $9^j\equiv1\bmod8$ and
nonzero parameters pair under negation, so $K_0+K_1$ is congruent to
$9^m+3^N-1\equiv9^m3^N\bmod16$. Also $K_1$ is even.

## 2. A matrix with prescribed singularities on one affine slice

Given $\ell\ge2$ scalar inputs $X=(X_1,\ldots,X_\ell)$, a further scalar
$y$, and an arbitrary subset $E\subseteq\{0,1\}^{\ell}$, there is a square
matrix $D_E(X,y)$ of homogeneous linear forms of size

$$
 4(2^{\lfloor\ell/2\rfloor}+2^{\lceil\ell/2\rceil})-7
 \tag{2}
$$

with the following properties.

* For $y\ne0$, its nullity is one if $X/y\in E$ and zero otherwise.
* For $y=0$, the entire matrix is independent of $E$.

To construct it work first with $y=1$. The indicators of $z=0$ and $z=1$
on $\mathbb F_3$ are $(1-z)(1+z)$ and $z(2-z)$. Split the inputs into
two lists of lengths $\lfloor\ell/2\rfloor,\lceil\ell/2\rceil$. For the
first list take a full binary tree, directed from root to leaves. At
level $i$ replace the edge for bit $b$ by two consecutive edges carrying
the linear factors of the corresponding indicator. For the second list
make such a tree with all edges reversed. For each member of $E$ put one
edge of weight $-1$ from the indicated first leaf to the indicated second
leaf. Put a direct edge of weight one from the first root to the second root.

In the resulting directed acyclic graph the sum of products along paths
from the source to the sink equals $1-\mathbf1_E(X)$. If $T$ is the
weighted adjacency matrix in topological order (row for the starting
vertex), this sum is the source-sink entry of $(I-T)^{-1}$ by the finite
geometric series. Delete the sink row and source column of $I-T$. By
cofactors the resulting determinant is the indicated entry up to sign.
Deleting one row and one column of an invertible matrix reduces rank by
at most two, giving the asserted nullity. A tree of depth $a$ after
subdivision has $4\cdot2^a-3$ vertices, proving (2).
Replace each constant by that constant times $y$. This homogenization gives
the stated behavior and makes all edges depending on $E$ vanish at $y=0$.

## 3. Leading digits from a family of matrices

For $s\ge1$ and bits $\delta_1,\ldots,\delta_s$, let $T_\delta(a)$ be
the $s$ by $s$ matrix with entries $a_{i+j-1}$ (indices starting at one),
using zero when the subscript exceeds $s$. Replace its first row by
$((1-\delta_j)a_j)_j$. If $i$ is the largest index with $a_i\ne0$, its
rank is $i-\delta_i$. Indeed the first $i$ rows and columns form a
matrix triangular after reversal of the columns. If the first-row
antidiagonal entry is missing, column $i$ vanishes and rows $2,\ldots,i$
on columns $1,\ldots,i-1$ still give an invertible minor.

With $I=I_s$, define the $4s$ by $4s$ block

$$
 H_\delta(a,u,v)=
 \begin{pmatrix}T_\delta(a)&(u+v)I\\(u+v)I&0\end{pmatrix}
 \oplus
 \begin{pmatrix}\operatorname{diag}(a)&vI\\vI&uI\end{pmatrix}.
 \tag{3}
$$

At $u=v=0$, the rank is the rank of $T_\delta$ plus the number of
nonzero entries of $a$. Thus, writing $\rho=11/81$,

$$
 9^{-4s}\sum_{a\in\mathbb F_3^s} W(H_\delta(a,0,0))
 = S(\delta)=1+\frac{2}{81}\sum_{i=1}^{s}(1+8\delta_i)\rho^{i-1}.
 \tag{4}
$$

Indeed each earlier coordinate contributes $1+2/9$, and the nonzero
$i$-th coordinate contributes $2\cdot9^{-1-i+\delta_i}$ including the
rank of $T_\delta$.

Use 16 such blocks, with separate $a$ variables and separate bits, but
common $u,v$. Let $r=16s$, $H$ be their direct sum and
$A_{uv}=\sum_{a\in\mathbb F_3^r}W(H(a,u,v))$. Then

$$
 A=A_{00}=9^{4r}\prod_{j=1}^{16} S(\delta^{(j)}),\quad
 A_{10}=11^r,\quad A_{01}=3^r .
 \tag{5}
$$

For $(1,0)$ the first matrix in (3) is invertible, and the second leaves
only the diagonal entries $a_i$ to count, giving $9+2=11$ per coordinate.
For $(0,1)$ both matrices are invertible. For all $(u,v)\ne(0,0)$,
the rank of $H$ is at least $r$ by the bottom diagonal blocks when
$u\ne0$, or the first matrices when $v\ne0=u$. Hence
$A_{uv}/9^{4r}\le3^{-r}$.

**Approximation lemma.** With $l=36/35$ and $h=44/35$, every number
$z\in[l^{16},h^{16}]$ admits bits giving

$$
 0\le z-\prod_{j=1}^{16}S(\delta^{(j)})\le200\rho^s.
 \tag{6}
$$

Indeed the infinite sums in (4) range between $l$ and $h$. Fix prefixes
in the 16 factors and bracket the remaining products by the values with
all later bits zero and all later bits one. At position $i$ changing a
bit increases its factor by $\Delta=(16/81)\rho^{i-1}$. After this position
the unfixed tail in each factor has width
$\Delta\rho/(1-\rho)=11\Delta/70$.
Starting with all 16 current bits zero, turn them on successively.
Each new lower endpoint is at most the preceding lower endpoint times
$1+\Delta/l$. The preceding upper endpoint is at least the preceding
lower endpoint times
$(1+11\Delta/(70h))^{16}\ge1+\Delta/l$.
The 17 intervals therefore overlap consecutively and cover the preceding
bracket. Keep one containing $z$, and repeat. Truncating after $s$ steps
loses at most $16h^{15}(9/35)\rho^s<200\rho^s$. This argument requires
no assertion that an individual factor alone fills its interval.

## 4. Dimensions, residues and remaining blocks

Choose the first weight pair in (1) if $t\bmod16$ is in $\{1,3,9,11\}$,
and the second otherwise. Choose the integer $m$ such that

$$
 2\le\tau=\frac{t}{\lambda_0\,9^m}<18 .
$$

Since $\lambda_0\le15$ and $t\ge30\cdot9^{10^{10}}$, we have $m\ge10^{10}$.
Choose dimensions

$$
 B=256\lceil\sqrt m\rceil,\quad s=2B,\quad r=16s=32B,\quad
 L=m-4r-B=m-129B.
$$

Then $m\ge300B$, $L\ge171B$, and in particular $L\ge4r+5$.
Let $b$ satisfy $2^{b-1}\le L<2^b$. The parameters of $M$ will be

$$
 (a,x,z,u,v,y)\in
 \mathbb F_3^r\times\mathbb F_3^b\times\mathbb F_3^d\times\mathbb F_3^3 .
$$

Choose $d$ from $3,4,5,6$ to give $N=r+b+d+3$ the desired residue
modulo four. This makes $\pm3^{2m+N}\equiv t\pmod{16}$ with the sign of
Section 1, since the four powers of three modulo 16 are distinct.

The first $4r$ rows and columns are the block $H$ in Section 3.
The next $L$ are a diagonal block $J(x)$ containing $w_i$ copies of $x_i$,
where

$$
 w_i=2^{i-1}\ (i<b),\qquad w_b=L-(2^{b-1}-1).
$$

These positive weights have every subset sum from zero to $L$, since
$1\le w_b\le2^{b-1}$. For every $0\le j\le L$ fix a binary vector
$x(j)$ with $\nu(J(x(j)))=j$. These vectors are distinct.

The last $B$ rows and columns constitute $R_E(x,z,u,v,y)$. Use
$D_E$ from Section 2 with inputs $X=(x,z,u,v)$ and homogenizing variable
$y$. For each of the $b+d$ entries $q$ of $(x,z)$ include $b+6$ copies of

$$
 \begin{pmatrix}y&q\\0&y\end{pmatrix}.
$$

Fill unused dimensions with diagonal entries $y$. All these are direct
sums. Since $\ell=b+d+2\le b+8$ and $2^b\le2m$, (2) is at most
$192\sqrt m$ (separate even and odd $\ell$). The two by two blocks take at
most $2(b+6)^2\le64\sqrt m$. For instance $b\ge30$ and
$2(b+6)^2\le64\cdot 2^{(b-1)/2}$ already at $b=30$ and thereafter by the
ratio of consecutive terms. In particular $b+6\le B$.

Thus $M=H\oplus J\oplus R_E$ has size $m$. It is a nonzero matrix of
homogeneous linear forms. For $y\ne0$, $R_E$ has nullity precisely the
indicator of $(x,z,u,v)/y\in E$. For $y=0$ it is independent of $E$ and
has rank at least $b+6$ whenever $(x,z)\ne0$.

## 5. Selecting the leading part

First use $E=\varnothing$, so $R_E$ is invertible for every $y\ne0$.
Define

$$
 \Gamma=9^{-(L+B)}
 \sum_{x,z,y} W(J(x))\, W(R_\varnothing(x,z,0,0,y)).
$$

This does not involve the bits from Section 3. At $x=z=y=0$ the summand
gives one after normalization. For $y=0$ and $(x,z)\ne0$ use the rank
bound just proved, and for $y\ne0$ use invertibility. Thus

$$
 1\le\Gamma\le1+3^{b+d}9^{-(b+6)}+2\cdot3^{b+d}9^{-B}<11/10.
$$

For the unprogrammed class count $K_\varnothing$ the contribution with
$(u,v)=(0,0)$ is $\lambda_0 A\,9^{L+B}\Gamma$. The other eight pairs
have $A_{uv}/9^{4r}\le3^{-r}$ and $\lambda_1\le\lambda_0$, so

$$
 0\le
 \frac{K_\varnothing}{\lambda_0 9^m}
 -\Gamma\prod_{j=1}^{16}S(\delta^{(j)})
 \le 8\cdot3^{b+d+1-r}\le24\cdot3^{-31B}.
 \tag{7}
$$

Take $z_*=(\tau-9^{-B})/\Gamma$ in (6). Indeed
$l^{16}<8/5<(2-9^{-B})/(11/10)$ and $18<h^{16}<40$.
With the resulting bits, the error from (6) after multiplication by
$\Gamma$ is at most $220\rho^{2B}<9^{-B}/5$, and the right side of
(7) is less than $9^{-B}/10$ (both already for $B\ge10$). Consequently

$$
 \tfrac12\cdot9^{-B}
 \le\frac{t-K_\varnothing}{\lambda_0 9^m}
 \le 2\cdot9^{-B}.
 \tag{8}
$$

## 6. Filling the exact difference

There are at least eight distinct binary labels $z$ because $d\ge3$.
For each of the three pairs $(u,v)=(0,0),(1,0),(0,1)$ and each $j$,
we can put into $E$ any number from zero to eight of the vectors
$(x(j),z,u,v)$ with distinct labels. No two selected vectors coincide.

For one vector, in the slice $y=1$ the nullity of the last block increases
by exactly one, adding $8\lambda_{[u\ne0]} A_{uv} 9^j$ to (1). Its negative
in the slice $y=-1$ contributes the same increase by homogeneity. At
$y=0$ nothing changes. By base-nine expansion the attainable increases
therefore include every

$$
 16(c_0 i+c_1 j+c_2 k),\qquad 0\le i,j,k<9^{L+1},
 \qquad
 (c_0,c_1,c_2)=(\lambda_0 A,\ \lambda_1 11^r,\ \lambda_0 3^r).
 \tag{9}
$$

By the residue choice, $D=(t-K_\varnothing)/16$ is an integer. Since
$1\le A/9^{4r}<40$, (8) gives

$$
 1<\frac{9^L}{1280}\le\frac D{c_0}\le\frac{9^L}{8}.
$$

Set $i=\lfloor D/c_0\rfloor-1$, so $c_0\le R=D-i c_0<2c_0$.
For either weight pair we have $\gcd(c_1,c_2)=1$ and
$c_1c_2\le105\cdot33^r<9^{4r}\le c_0$.
Choose $0\le j<c_2$ with $c_1j\equiv R\bmod c_2$ and let
$k=(R-c_1j)/c_2$. This gives nonnegative integers. The digit bounds in
(9) hold since $j,k<2c_0<1200\cdot9^{4r}<9^{L+1}$ and $i<9^{L+1}$.
Equation (9) now gives class count exactly $t$. This proves the
asymptotic statement. $\square$

The construction uses finite matrix algebra and rational inequalities.
Its size bound is far above the finite checks. No assumption about primes
represented by a quadratic polynomial is needed for the asymptotic statement.

## 7. A general consequence for groups of prime-power order

The method above also identifies the eventual class-number spectrum of
$p$-groups. This addresses the role of prime powers without using any
hypothesis about divisibility of $k(P)$ by $p$.

**Proposition.** Fix a prime $p$ and let $q=p^2$,
$e=(p-1)(p^2-1)$. For all sufficiently large integers $t$, depending on
$p$, a finite $p$-group with $t$ classes exists if and only if $t$ is
congruent to a power of $p$ modulo $e$. In the positive direction one
may use nilpotency class two and, for odd $p$, exponent $p$.

*Necessity.* For the standard congruence, see also the
[discussion of Hall-type bounds on MathOverflow](https://mathoverflow.net/questions/77517/the-number-of-conjugacy-classes-and-the-order-of-the-group).
Here is a short argument. Let $|P|=p^a>1$. Ordinary irreducible characters
take their values in $\mathbb Q(\zeta_{p^a})$. Its Galois group permutes
them preserving degrees. For $p$ odd the subgroup of order $p-1$ acts
freely on nontrivial characters. Indeed, in the faithful quotient by the kernel,
a central element of order $p$ acts as a primitive $p$-th root times the
identity, by Schur's lemma. Each nonidentity element of the subgroup
moves that root. For $p=2$ the factor $p-1$ is one. The nontrivial degrees
are powers of $p$, so summing degree squared minus one gives the required
congruence, with degree one contributing zero.

*Sufficiency.* Use the unweighted construction of Sections 1 to 6 over
$\mathbb F_p$. The same annihilator proof gives $\sum q^{\nu(M(\xi))}$.
The following details give the parameter choices and bounds for arbitrary
fixed $p$.

* In the two-tree construction, use the indicators $1-(x-a)^{p-1}$
  for bits $a=0,1$. Each is a product of $p-1$ affine-linear factors
  up to a nonzero constant since its roots are the other field elements.
  Thus the size for $\ell$ inputs is $O_p(2^{\ell/2})$. The rank statement
  on $y\ne0$ and independence of the table at $y=0$ are unchanged.
* In (3), for the same $s$ and a single block the normalized sum at
  $u=v=0$ is now
  $1+(p-1)q^{-2}\sum_{i=1}^s(1+(q-1)\delta_i)\rho^{i-1}$,
  where $\rho=(q+p-1)/q^2$. The limiting lower and upper endpoints are
  $l=1+(p-1)/(q^2(1-\rho))$ and $h=1+(p-1)/(q(1-\rho))$.
  Choose a fixed number $R$ of blocks with
  $(h/l)^R>q$ and $R\rho l\ge(1-\rho)h$.
  The interval-overlap proof of (6) works with these constants since
  if a bit changes a factor by $\Delta$, its tail has width
  $\Delta\rho/(1-\rho)$. Thus the approximation from below on
  $[l^R,h^R]$ has error $O_p(\rho^s)$.
* Choose a fixed $a$ with $l^R<a<qa<h^R$, and $m$ with
  $a\le t/q^m<qa$. Set $B=\lceil C_p\sqrt m\rceil$, $s=2B$, $r=Rs$,
  $L=m-4r-B$, and $b=\lfloor\log_2 L\rfloor+1$.
  Use the binary diagonal weights of Section 4. Take
  $d\ge\lceil\log_2(q-1)\rceil$ from a fixed interval of
  $\operatorname{ord}_{e}(p)$ consecutive choices to obtain
  $p^{2m+r+b+d+3}\equiv t\bmod e$. This uses the hypothesis on $t$.
  With $C_p$ large enough the last block fits in $B$ positions, since
  the two trees need $O_p(\sqrt m)$ and the extra two by two blocks
  need $O_p((\log m)^2)$. Use $b+d$ repetitions per coordinate here.
* The analogue of (5) gives $A=q^{4r}\prod S(\delta)$, where $S$ denotes
  the new normalized sums, and gives $A_{10}=(q+p-1)^r$, $A_{01}=p^r$.
  The contribution of nonzero $(u,v)$ to the total divided by $q^m$ is
  at most $(p^2-1)p^{b+d+1-r}=o(q^{-B})$ by the rank bound $r$.
  The factor $\Gamma$ in Section 5, with $q$ in place of nine, is
  $1+o(1)$ because the error is bounded by
  $p^{b+d}q^{-(b+d)}+(p-1)p^{b+d}q^{-B}$.
  Approximate $(t/q^m-q^{-B})/\Gamma$ by the product of the $R$ sums.
  This lies in the required interval for large $m$ by the strict margins
  in the choice of $a$. The approximation error is $o(q^{-B})$ since
  $q\rho^2<1$. Therefore $t-K_\varnothing=(1+o(1))q^{m-B}>0$.
* Each switch contributes $e$ times the relevant weight times $q^j$ since
  all $p-1$ nonzero slices of $y$ contribute. The three weights are now
  $c_0=A$, $c_1=(q+p-1)^r$, $c_2=p^r$. The last two are coprime
  and their product is less than $q^{4r}\le c_0$. With
  $D=(t-K_\varnothing)/e$, an integer by necessity, we have
  $D/c_0=(1+o(1))q^L/(e\prod S(\delta))$.
  This tends to infinity and is below $q^{L+1}$. Also $2c_0<q^{L+1}$
  for large $m$. The three-coefficient argument of Section 6 applies,
  now with digits $0,\ldots,q-1$ available by the choice of $d$.

The matrix is nonzero and the group has class two. For $p=2$ the triple
law gives exponent four, which suffices for the proposition. $\square$
