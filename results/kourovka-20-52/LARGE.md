# A constructive large-target theorem for Kourovka 20.51

**Theorem.** For every odd $t\ge9^{144}$ there is a finite nonabelian
group $G$ of odd order with exactly $t$ conjugacy classes. The construction
can be made with $|G|=O(t\log t)$.

[SKEW.md](SKEW.md) lowers the two cutoffs to $9^{20}$ and
$9^{120}$ respectively. The [overall proof of 20.51](CLASS_THEOREM.md)
uses this theorem for the infinite range.
See [construct.py](verification/construct.py) for explicit integer parameters
and [selector.py](verification/selector.py) for coefficient matrices.
A separate [construction](CLASS_COUNTS.md) restricts the prime divisors
of $|G|$ at a higher cutoff. Section 6 below also proves that every multiple
of 16 at least $9^{199}$ occurs as a conjugate deficiency.

## 1. Groups and two integer weights

All matrices below have entries in $\mathbb F_3$. For an $m$ by $m$ matrix
$M$ of homogeneous linear forms in $n$ coordinates $\xi$, one of them
called $u$, write

$$
 W(M)=9^{m-\operatorname{rank}M},\quad
 A=\sum_\xi W(M(\xi)),\qquad B=\sum_{\xi:\,u=0} W(M(\xi)).
$$

Suppose $s>1$ is an odd integer prime to 3 of the form $U^2+3V^2$.
There is an abelian group $Y$ of order $s$ admitting an action of $C_3$
free away from zero. Indeed use the additive group of the Eisenstein
integers modulo $U+V\sqrt{-3}$ with generator acting by a primitive cube
root $\omega$. In the basis $1,\omega$, one has $\sqrt{-3}=1+2\omega$.
Multiplication by $U+V\sqrt{-3}$ has determinant $s$, so the quotient
has the asserted order. Since $(1-\omega)(1-\omega^2)=3$ acts invertibly,
both nonidentity powers act freely off zero.

We will construct a group with

$$
 k(G)=s A+8 B,\qquad |G|=9s\,3^{2m+n}.
 \tag{1}
$$

For details, form the group $P(M)$ of triples over
$\mathbb F_3^m,\mathbb F_3^m,\mathbb F_3^n$ using
$(a,b,c)(a',b',c')=(a+a',b+b',c+c'+F(a,b'))$ where
$\xi\cdot F(a,b')=a^\mathsf T M(\xi)b'$. Bilinearity gives associativity
and inverse $(-a,-b,-c+F(a,b))$. Classes over $(a,b)$ are cosets of
the image of $(a',b')\mapsto F(a,b')-F(a',b)$ in the last coordinate.
Their number equals the size of its annihilator. Summing over $\xi$
first gives $k(P)=A$ by counting both kernels of the matrix.

Now put $Q=P(M\oplus[u])$, using the same central coordinates and
one additional scalar block. Thus $k(Q)=A+8B$. Project $Q$ onto the
extra left coordinate. This homomorphism has kernel $P(M)\times C_3$,
with $3A$ classes. In $G=Y\rtimes Q$ act through this projection.
The formula for one free action modulo its kernel, proved in
[PROOF.md, Section 3.2](PROOF.md#32-coprime-semidirect-products),
gives $k(G)=A+8B+(s-1)3A/3$, as claimed. Noncommutativity follows from
the nontrivial action.

## 2. A small matrix controlling two base-nine integers

Here is the algebraic part that makes (1) flexible. We construct a family
of matrices of a common size $m$, with unmodified sums $A,B$ as above.
For any $0\le i,j<9^{L+1}$ we can change the matrix so (1) becomes

$$
 sA+8B+16\big((s+8)i+s j\big).
 \tag{2}
$$

### 2.1 Coordinates and a diagonal block

Use coordinates $\xi=(x,u,v,w,c,y)$ where $x$ is a list of variables.
Assign each $x_h$ a radix $d_h=2$ or $3$ and a positive weight $w_h$.
Only the interpolation grid is restricted by the radix. The group sum
always uses **all** three field values for every coordinate.
Let $b$ count the binary coordinates. Form a diagonal block $J$ as follows.

* For a binary coordinate use $w_h$ entries equal to $x_h$.
* For a ternary coordinate use $w_h$ entries equal to $x_h$ and $2w_h$
  entries equal to $x_h-y$.

At $y=1$ the nullity contribution of a binary coordinate set to $0,1$
is respectively $w_h,0$. For a ternary coordinate set to $0,1,2$ it is
$w_h,2w_h,0$. Define

$$
 L=\sum_h (d_h-1)w_h,\qquad
 m_J=\sum_{d_h=2} w_h+\sum_{d_h=3}3w_h .
$$

We choose the weights in Section 4 so that sums of the contributions
attain every $k=0,\ldots,L$. For each $k$ choose one such grid vector
$x(k)$. They are necessarily distinct.

### 2.2 Prescribing the nullity on the grid

Split $x$ into two lists and let $D_1,D_2$ be the products of the radices
on the two sides. There is a square matrix $R$ of homogeneous linear forms
of size

$$
 S=2(D_1+D_2)+5+p_0,
 \tag{3}
$$

where $p_0\ge0$ is an optional number of padding positions. Its coefficients
will prescribe two independent digits from 0 to 8 at each grid vector.

Work first with $y=1$. Put

$$
 G=(1+u)(1+v)\prod_{d_h=2}(1+x_h),\qquad
 Z=G(1-(1-v)w^2).
$$

For a polynomial $P(x,u,v)$ to be specified, define

$$
 F=c+(2-c^2)\big(P(x,u,v)+c^2 Z\big).
$$

At $c=0$ the value is $2P$, and at $c=1,-1$ the two values are
$1+P+Z,-1+P+Z$. The number of zeros follows directly.

* If $Z=0$, exactly one of the three choices of $c$ gives $F=0$,
  **independently of $P$**.
* If $Z\ne0$, prescribing $P=-(e+1)Z$ for $e=0,1,2$ gives exactly
  $e$ zeros in $c$, respectively.

Here $Z\ne0$ requires that $x$ be on the grid, $u,v\in\{0,1\}$, and
either $v=w=0$ or $v=1$. In all these cases $Z=G$. At each grid $x$
and for $u=0,1$ write the desired digit for that sector as $e_0+3e_1$.
Prescribe $P(x,u,v)=-(e_v+1)G$ at $v=0,1$. Use ordinary interpolation
one coordinate at a time, of degree below $d_h$ in $x_h$ and at most
one in $u,v$. For $v=0$ one value of $w$ contributes a programmable
count. For $v=1$ all three values of $w$ do. Thus changing a digit from
zero to $d$ increases the number of zeros by exactly $d$ in that sector.
The other points, including all points outside the grid, have unchanged
counts on summing over $c$.

To realize this polynomial by a matrix, use a directed acyclic graph
with affine-linear edge weights and path sum $F$ from its source to its
sink. The following construction specifies all its edges.

1. Form a left monomial tree on the first list together with $u$,
   and a right one on the second list together with $v$. Put $u,v$
   last within their respective lists. Use one vertex for each allowed
   monomial. The constant is the root. Divide a nonconstant monomial by
   its last variable of positive exponent to choose its unique parent,
   and label the edge by that variable. Direct left edges away from the
   left root, and right edges toward the right root. Use the right root
   as the sink. Between each left and right vertex put the edge directed
   to the right whose weight is the coefficient in $P$ of the product
   of those monomials. This gives path sum $P$ between the roots.
2. Add four vertices $A_*,B_*,D_*,E_*$. Connect every left monomial
   involving only binary variables (including $u$) to $A_*$ by an edge
   of weight $c$. Connect $B_*$ to the corresponding binary-only right
   monomials by edges of weight $c$, including the constant in both
   lists. From $A_*$ to $B_*$ put a direct edge of weight one and a path
   via $D_*,E_*$ of weights $1-v,w,-w$. Since the sum of all squarefree
   monomials in binary variables is the product of one plus each
   variable, these paths add $c^2 Z$ to the sum between the roots.
3. Add a source and a further vertex. From the source to the left root
   put an edge of weight two and a path via the further vertex of weights
   $-c,c$. Also put an edge of weight $c$ directly from the source to
   the sink. This gives the required $F$.

With adjacency matrix $T$ in topological order (row for the starting
vertex), the source-sink entry of $(I-T)^{-1}=I+T+T^2+\cdots$ is $F$.
Delete the sink row and source column of $I-T$. Its determinant is $\pm F$
and the nullity is at most one since only one row and one column have
been deleted from an invertible matrix. Homogenize every entry by
multiplying constants by $y$ and take a direct sum with $y I_{p_0}$.
There were $2D_1+2D_2+6$ vertices, giving (3). At $y=1$ nullity is
the indicator of $F=0$. At $y=0$ all table-dependent edges disappear.
The case $y=-1$ follows by negating every coordinate.

### 2.3 The corrections and baseline

Take $M=J\oplus R$, $m=m_J+S$, with $n=\#\{x_h\}+5$ input coordinates.
Write $A,B$ for the sums with all **digits** zero. This need not mean
the polynomial $P$ is zero. At $y=1$ and the chosen point $x(k)$, each
additional zero increases the weight sum by $8\cdot9^k$. Its negative at
$y=-1$ doubles this increase. The sectors $u=0$ and $u=1$ receive multipliers
$s+8$ and $s$ by (1). Use the base-nine digits of $i,j$ at the corresponding
points $x(k)$ and zero elsewhere. This proves (2).

The baseline sums satisfy

$$
 9^m\le A\le3\cdot9^m,\qquad 0<B\le A,\qquad A\ \text{odd}.
 \tag{4}
$$

Here is a detailed rank check. At $y=0$ the diagonal before deletion is
zero and the coefficient edges for $P$ vanish. A parent in a monomial
tree is called active if some outgoing child variable in the original
root-to-leaf tree is nonzero. Let $r_1,r_2$ be the two numbers of active
parents. The rank of $R$ is

$$
 r_1+r_2+4[c\ne0]+[v\ne0]+2[w\ne0].
$$

Indeed the two trees contribute independent parent rows on the left and
parent columns on the right, with disjoint child supports. If $c\ne0$,
the column into $A_*$ and the row out of $B_*$ each add one rank. Each
uses a binary-only leaf (the monomial $u$ or $v$ is a leaf since the
variable is last). The source row has a fresh pivot at the extra vertex,
whose row also has a fresh pivot at the left root. The remaining three
edges on the path from $A_*$ to $B_*$ add the last two terms. Deleting
the zero sink row and source column changes none of these ranks.

Put $h_i=w_i$ on binary coordinates and $h_i=3w_i$ on ternary ones.
The choices below have $\prod_i(1+2\cdot9^{-h_i})<1.9$.
At $y=0$ we have $r_1\ge[u\ne0]$. Consequently the contribution
divided by $9^m$ is at most
$1.9(1+2/9)^2(1+2/81)(1+2/9^4)<2.91$.
For $y=\pm1$ the nullity of $R$ is at most one. For a ternary coordinate
$1+9^{w_i}+9^{2w_i}\le9^{3w_i}+2$, so both slices together contribute
at most $162\cdot1.9\cdot9^{1-S}$ after normalization. This proves (4)
since $S\ge37$. The lower bound comes from zero and oddness from the
odd number of odd summands.

## 3. Choosing the kernel order without a prime-value conjecture

Let $N=\lfloor\log_9 t\rfloor$ and require

$$
 m+\lceil4(m-L)/3\rceil+3\le N < m+L .
 \tag{5}
$$

Write $E=m-L$, $C=(t-8B)/A$. Since $E\ge S\ge37$, (4) and (5) imply

$$
 9^{\lceil4E/3\rceil+2}\le C<9^L .
$$

Indeed $C\ge9^{\lceil4E/3\rceil+3}/3-8$. Set $X=C-32C^2/A$.
We need a norm $s\le X$ with $sA+8B\equiv t\pmod{16}$ and

$$
 X-s\le100 X^{1/4}. \tag{6}
$$

Since $A$ is odd, $s$ is required in one odd class modulo 16. The following
table gives choices $s=U^2+3V^2$ in each class with $3\nmid U$.

| $s\bmod16$ | Allowed $U\bmod24$ | Allowed $V\bmod8$ |
|---:|:---|:---|
| 1 | 1, 7, 17, 23 | 0, 4 |
| 3 | 4, 8, 16, 20 | 1, 7 |
| 5 | 5, 11, 13, 19 | 2, 6 |
| 7 | 2, 10, 14, 22 | 1, 7 |
| 9 | 5, 11, 13, 19 | 0, 4 |
| 11 | 4, 8, 16, 20 | 3, 5 |
| 13 | 1, 7, 17, 23 | 2, 6 |
| 15 | 2, 10, 14, 22 | 3, 5 |

Take $U$ largest allowed at most $\sqrt X-1$, then $V$ largest
allowed at most $\sqrt{(X-U^2)/3}$. The gaps are at most ten and six,
respectively. Both choices are positive or zero, since
$X>C/2$ by $C/A\le9^{-E}$ and $X-U^2\ge 2\sqrt X-1$.
Since $X-U^2<22\sqrt X$, the error is at most
$36\sqrt{(X-U^2)/3}<100X^{1/4}$. This proves (6).

Put $D=(t-sA-8B)/16=(C-s)A/16$. The previous bounds give
$s>C/2>8$, since $32 C/A+100C^{-3/4}<1/2$. We have

$$
 s(s+8)<2C^2\le D\le2C^2+100 A C^{1/4}/16
 \le3C\,9^L<9^{L+1}s .
$$

Here $100\cdot3\cdot9^E/16<C^{3/4}$ since $9^{3/2}=27>300/16$.
Choose $0\le i<s$ with $8i\equiv D\bmod s$ and
$j=(D-(s+8)i)/s$. Then $0\le i,j<9^{L+1}$ and (2) is exactly $t$.

## 4. Checking the dimensions

### 4.1 Overlapping intervals

Take $b$ binary and $r$ ternary coordinates and set $T=3^r$.
Choose $2^{b-1}T\le L<2^b T$. Give the ternary coordinates weights
$1,3,\dots,T/3$ (empty for $r=0$). They realize every contribution from
zero to $T-1$ and cost $3(T-1)/2$ diagonal entries. Use $b-1$ binary
weights $T,2T,\ldots,2^{b-2}T$ followed by $L-2^{b-1}T+1$.
Every new weight is at most one plus the preceding reachable maximum,
so all nullities up to $L$ occur. Also

$$
 E=m-L=S+(T-1)/2.
$$

Before the final binary weight, the $h_i$ in (4) are all distinct except
possibly for a repeated $T$. Counting up to two repetitions overall gives

$$
 \prod_i(1+2\cdot9^{-h_i})
 \le (11/9)^3\prod_{i\ge2}(1+2\cdot9^{-i})
 \le (11/9)^3/(1-1/36)<1.9,
$$

since $\sum_{i\ge2}2\cdot9^{-i}=1/36$.

For binary-only choices split the variables evenly. For $(b,r)=(3,2)$
and $(5,1)$ put three binary variables on the left and the others on the
right. This gives $(D_1,D_2)=(8,9)$ and $(8,12)$, respectively. Use no
padding except as indicated below. Put $\alpha=\lceil4E/3\rceil+3$ and
choose $L$ from $\max(2^{b-1}T,\alpha+1)$ to $2^bT-1$. By (5), the
covered exponents $N$ for a fixed $L$ are
$[L+E+\alpha,\,2L+E-1]$. They join with no gap as $L$ increments
since $L\ge\alpha+1$.

| $b,r$ | $p_0$ | $E$ | $\alpha$ | $L$ | $N$ covered |
|:---|---:|---:|---:|:---|:---|
| 6, 0 | 0 | 37 | 53 | 54 to 63 | 144 through 162 |
| 6, 0 | 1 | 38 | 54 | 55 to 63 | 147 through 163 |
| 6, 0 | 2 | 39 | 55 | 56 to 63 | 150 through 164 |
| 6, 0 | 3 | 40 | 57 | 58 to 63 | 155 through 165 |
| 3, 2 | 0 | 43 | 61 | 62 to 71 | 166 through 184 |
| 5, 1 | 0 | 46 | 65 | 66 to 95 | 177 through 235 |
| 7, 0 | 0 | 53 | 74 | 75 to 127 | 202 through 306 |
| 8, 0 | 0 | 69 | 95 | 128 to 255 | 292 through 578 |
| 9, 0 | 0 | 101 | 138 | 256 to 511 | 495 through 1122 |

Continue with $r=p_0=0$ and all $b\ge10$. Write
$E_b=2(2^{\lfloor b/2\rfloor}+2^{\lceil b/2\rceil})+5$.
For $b\ge9$, $E_b+\alpha+2\le2^{b-1}$ by the row for nine and
$E_{b+1}\le2E_b-5$. Thus all subsequent ranges join too. This proves
existence for every $N\ge144$.

### 4.2 Reducing the order to $O(t\log t)$

For $N\ge40000$ put $L=\lfloor3N/5\rfloor$. Let $T=3^r$ be the largest
power of three at most $L/8$. Choose $b$ with $2^{b-1}T\le L<2^bT$,
so $4\le b\le5$. Use the weights of Section 4.1.

Assign each successive coordinate to the side with the smaller radix
product. The ratio of the two products is at most three and
$D_1D_2=2^b T\le2L$. Hence by (3) without padding,
$S\le 7\sqrt L+5\le L/16$ for $L\ge24000$. Consequently

$$
 m=L+(T-1)/2+S\le9L/8.
$$

This proves (5) since $5L/3\le N<5(L+1)/3$ and $m\ge L$. The group order
satisfies $|G|/t\le 9\cdot3^{r+b+5}=O(T)=O(\log t)$ by (1), (2) and (4).
This completes the theorem. $\square$

## 5. Executable checks

[construct.py](verification/construct.py) chooses sizes and kernel
parameters and encodes the polynomial table. For $y=0$ it sums weights
by support using the rank formula in Section 2.3. For $y=1$ the baseline
at a grid point with $u=0$ or 1 has four programmable $(v,w)$ pairs
with no zeros in $c$, and five other pairs with one zero each. Summing
over $(v,w,c)$ gives a factor $4\cdot3+5\cdot11=67$ multiplying the
diagonal weight. For $u=-1$ or $x$ off the grid it is $9\cdot11=99$.
The slice $y=-1$ has the same sums.

[selector.py](verification/selector.py) interpolates the polynomial
and constructs the literal coefficient matrices. For $9^{144}$ the
parameters are $m=91$, $L=54$, $S=37$ and $n=11$. The separate
[recount.cpp](verification/recount.cpp) performs Gaussian elimination
on the entire 37 by 37 block at each of the $3^{11}$ parameter vectors,
adding in the nullities of the diagonal entries. The counts in the two
$u$ sectors reproduce $t$ under (1), independently of the formulas for
the rank sums of the unmodified matrix.

## 6. Consequence for 20.52. Only finitely many missing multipliers

**Theorem.** Every multiple $\Delta$ of 16 with $\Delta\ge9^{199}$
is $|G|-k(G)$ for some finite nonabelian group of odd order. In
particular, every exponent $j\ge627$ works for $m=2^j$ in 20.52 since
$2^{630}<9^{199}<2^{631}$. This is compatible with the
[exclusion of $m=16384$](PROOF.md). It gives a finite upper bound on
the entire exceptional set of multipliers, including those with odd parts.

Use the sizes of Section 4.1 but put $N=\lfloor\log_9\Delta\rfloor$,
$p_0=0$, $h=b+r+7$, $P=3^h$ and

$$
 \alpha'=\left\lceil\frac{4E}3+\frac{7h}6\right\rceil+2,
 \quad \beta=\left\lfloor\frac h2\right\rfloor .
$$

Choose $L$ from $\max(2^{b-1}T,\alpha'-\beta+1)$ to $2^bT-1$. Require
$m=L+E$ and

$$
 m+\alpha'\le N<m+L+\beta .
 \tag{7}
$$

The consecutive ranges for $L$ join because $L+\beta\ge\alpha'+1$.
For $(b,r)=(5,1),(7,0),(8,0),(9,0),(10,0)$ the covered integer $N$
are respectively $199$ through $241$, $225$ through $313$, $309$
through $585$, $513$ through $1130$, and $845$ through $2186$.
For $b\ge10$ with $r=0$ we have $E_b+\alpha'+2\le2^{b-1}$,
checked at ten and then by $E_{b+1}\le2E_b-5$. Thus all remaining
exponents are covered.

With the same baseline $A,B$ and programmable increases (2), the group
order is $sP9^m$, so the starting deficiency is $sT_*-8B$, where
$T_*=P9^m-A$. Define $C=(\Delta+8B)/T_*$. From (4), (7) and $P\ge3^{13}$,

$$
 \frac{9^{\alpha'}}P\le C
 < \frac{9^{L+\beta}+24}{P-3}
 \le\frac{11}{10}\,9^L,\qquad
 C^{3/4}\ge 9^{3/2}P\,9^E .
 \tag{8}
$$

For the power estimate use $P=9^{h/2}$. The upper bound allows for
the fact that $T_*$ is slightly smaller than $P9^m$.

This time choose a norm just **above** $X=C+32C^2/T_*$.
Let $U$ be largest congruent to one modulo six with $0<U\le\sqrt X$.
Take $V$ the smallest nonnegative even integer with
$V\ge\sqrt{(X-U^2)/3}$. Then $s=U^2+3V^2$ is odd, prime to three, and
$0\le s-X\le36 X^{1/4}$, since $X-U^2<12\sqrt X$ and rounding up adds
less than two to the square root. In particular $C\le s<1.1C$ by (8)
and $T_*\ge(P-3)9^{L+E}$. The starting deficiency is divisible by 16
by Burnside's congruence, so $D=(sT_*-8B-\Delta)/16$ is integral. Now

$$
 s(s+8)<2C^2\le D
 \le 2C^2+4T_*C^{1/4}
 \le 2C^2+C\,9^L
 < 9^{L+1}s.
$$

Here $X<2C$ and the penultimate inequality follows from (8). Also
$s<9^{L+1}$. As before, choose $0\le i<s$ by $8i\equiv D\bmod s$,
then $j=(D-(s+8)i)/s$. Both are nonnegative and below $9^{L+1}$.
The increase in the class number from (2) subtracts exactly $16D$
from the starting deficiency. This proves the theorem. $\square$

The function `construct_defect` implements these steps. The independent
rank enumeration also checks the first eligible multiple $9^{199}+7$
and the first guaranteed power $2^{631}$, each over all $3^{11}$ parameter
vectors of its matrix.
