# Smaller cutoffs by a matrix recurrence

**Theorem.** Every odd $t\ge9^{41}$ is $k(G)$ for some finite nonabelian
group of odd order. Every multiple of 16 at least $9^{151}$ is
$|G|-k(G)$ for such a group.

Use [LARGE.md](LARGE.md) beyond $9^{144}$ for class counts and $9^{199}$
for deficiencies. In between, the following construction has much smaller
matrices. Its integral checks are in [chain.py](verification/chain.py).
The order bound $O(t\log t)$ from LARGE.md still holds for the first
statement. The [additional intervals](BANDS.md) lower the class-count cutoff
to $9^{26}$.

## 1. A fixed pencil

All linear algebra is over $\mathbb F_3$. Use $L\ge1$, $n=L+1$ and
variables $x=(x_1,\dots,x_n)$ and $y=(u,v,w)$. A ray of $y$ means a
one-dimensional subspace, represented by the vector with first nonzero
entry 1. Call $(1,0,0)$ the exceptional ray. Give each other ray
an index $e(y)$. Use 0 on $v=0$ and 1 on $w=0$. For the six with
$vw\ne0$ use 2 through 7 in lexicographic order on the representatives
with $0<1<2$.

Let $D(y)$ be the following $8$ by $9$ matrix of homogeneous linear
forms. The blocks below give the coefficient matrices of $u,v,w$ from
left to right. Each digit is one entry.

```text
001002110   200212212   000221102
002102000   201121212   022110220
001100010   100000202   000000211
001210110   001202020   002222220
002022000   002210000   011202002
001002010   201010112   022022102
000211020   202121110   001102110
000020210   200212101   020202212
```

Number columns from 0. At an ordinary ray column $e(y)$ vanishes and
the other eight columns are independent. At the exceptional ray
columns 0, 1 and 8 vanish and the other six are independent. This is a
finite certificate of 13 rank calculations, checked by `check_pencil`.
The pencil was found by searching coefficients subject to the vanishing
conditions. Only the displayed digits matter for the proof.

## 2. A matrix whose rank detects a first nonzero entry

Write $b=(0,x_1,\dots,x_{n-1})^{\mathsf T}$ and
$\lambda(y)=(u+w,u+v,0,0,u,u,0,0,0)$. For an $n$ by $9$ table $c$ set

$$
 M(x,y)=\begin{pmatrix}
 \operatorname{diag}(x)& b\mathbf{1}^{\mathsf T}\\
 0&D(y)\\
 b^{\mathsf T}&\lambda(y)+x^{\mathsf T}c
 \end{pmatrix}.
$$

Here $\mathbf{1}$ has nine entries, all one. The matrix has size $n+9$.
In the last column of $c$ put $c_{i,8}=1$ for every $i$. Use the last
row $(0,1,1,1,0,1,1,1,1)$. The entries $c_{i,e}$ for $i\le L$, $e<8$
will be 0 or 2.

As in [LARGE.md, Section 1](LARGE.md#1-groups-and-two-integer-weights),
let $A$ be the sum of $9^{\operatorname{nullity}M}$ over all $(x,y)$,
and $B$ its part with $u=0$. Thus an admissible norm $s=U^2+3V^2>1$
prime to 6 gives a group of order $sP$ and class number $sA+8B$, with

$$
 P=9^{n+9}3^{n+5}.
$$

We compute the two sums exactly.

* At $x=0,y=0$ the weight is $9^{n+9}$. At $x=0$ and an exceptional
  $y$, the offset adds a pivot and the weight is $9^{n+2}$.
  At $x=0$ and an ordinary $y$, writing
  $e=e(y)$, $h=\lambda_e(y)$, the weight is $9^n(1+8[h=0])$.
* Suppose $x$ has a nonzero entry followed immediately by zero.
  Write $z$ for the number of zeros in $x$. Eliminate the nonzero
  diagonal entries. The surviving top rows in the last nine columns
  span exactly the all-ones vector. This adds one rank to $D(y)$
  since its missing column is zero, or since $D(0)=0$.
  The bottom row has a fresh pivot in a zero diagonal column.
  The weight is $9^{z-1}$ for ordinary $y$, $9^{z+1}$ for exceptional
  $y$ and $9^{z+7}$ for $y=0$.
* The remaining nonzero $x$ have zeros up to position $j-1$ and
  only nonzeros from $j$ through $n$. Eliminate the nonzero diagonal
  entries. No extra top row survives. The last row in column $e$ is

$$
 h+c_{j,e}x_j+\sum_{i>j}(c_{i,e}-1)x_i .
 \tag{1}
$$

  Indeed the subtraction at $i>j$ is $x_{i-1}^2/x_i=x_i$.
  Here $h=\lambda_e(y)$. At $y=0$ and at exceptional $y$ the entry
  in column 8 equals $x_j$ and that column vanishes in $D(y)$. Thus
  the last row contributes one rank, giving weights $9^{j-1+8}$ and
  $9^{j-1+2}$ respectively. At ordinary $y$ only the missing column
  matters. The weight is $9^{j-1}$ times 9 if (1) vanishes and times
  1 otherwise.

For $\alpha(a)=2$ if $a=0\bmod3$ and $-1$ otherwise, the number of
choices of the nonzero tail making (1) zero is exactly

$$
 Z_{j,e}(h)=\frac{2^{n-j+1}+
    \alpha(h)\alpha(c_{j,e})\prod_{i>j}\alpha(c_{i,e}-1)}3.
 \tag{2}
$$

This follows by summing the three additive characters of $\mathbb F_3$.
For either nontrivial character, its sum at $za$ over $z=1,2$ is $\alpha(a)$. The two constant factors therefore add to $\alpha(h)$.

To specify the baseline calculation put
$H=\sum_{j=1}^n9^{j-1}2^{n-j+1}$ and $R=11^n-9^n-H$. The last quantity
sums $9^z$ over the second case, by expanding $(9+2)^n$. Thus the $y=0$
part is $9^{n+9}+9^8 H+9^7 R$. The exceptional representative contributes
$9^{n+2}+9^2H+9R$. Each ordinary representative contributes

$$
 9^n(1+8[h=0])+R/9+
 \sum_{j=1}^n9^{j-1}\big(2^{n-j+1}+8 Z_{j,e}(h)\big)
 \tag{3}
$$

and its negative contributes equally, as does the negative of the
exceptional representative. This computes $A$, and restricting
to $u=0$ computes $B$.

## 3. Two integers with independent digits

Changing one programmable entry $c_{j,e}$ from 2 to 0 affects only
position $j$ in (2). In an earlier position it occurs in the product,
where both choices give $\alpha(c_{j,e}-1)=-1$. In a later position it is
absent. At $j$ the change in $\alpha(c_{j,e})$ is 3.

For $e=2,3$ the unique associated ray has $u=0$. For $e=4,5,6,7$
it has $u\ne0$. At each of these rays, the product of $\alpha(h)$
and the last factor $\alpha(c_{n,e}-1)$ is respectively
$4,4,1,-2,4,4$. For each of $e=0,1$ there are three associated
rays. At the one with $u=0$ the corresponding product is $1,-2$
respectively. Across all three rays for either index,
$\alpha(h)$ sums to zero, since there is one zero and two nonzero
values of $h$. Thus the first two columns can change $B$ without
changing $A$.

The common sign is $(-1)^{L-j}$. Choose the baseline at each
entry so that changing it makes the designated contribution positive.
Explicitly, use 2 at baseline when the sign times the product above is
positive, and 0 otherwise. Denote the two sums at baseline by $A_L,B_L$.
In units of $16\cdot9^{j-1}$ the changes from flipping entries are

| $e$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|
| $A$ | 0 | 0 | 4 | 4 | 1 | 2 | 4 | 4 |
| $B$ | 1 | 2 | 4 | 4 | 0 | 0 | 0 | 0 |

For any desired digit $a=0,\ldots,11$ in $B$, use columns 0 and 1 for
$r=a\bmod4$ and columns 2 and 3 for $a-r$. Given also a digit
$b=0,\ldots,8$ in $A-B$, use the last four columns for $b+r\le11$.
Thus the two digits are independent. Digits 0 through 11 in $L$
base-nine positions give every integer up to $11(9^L-1)/8$. Greedily
take the largest allowed digit from the highest power down. If capped at
11, the remaining capacity suffices by the bound on the original integer.
Otherwise the remainder is below that power of nine.

We have thus realized, for independent $0\le i\le M_1=11(9^L-1)/8$ and
$0\le j\le M_2=9^L-1$, the class count

$$
 s A_L +8 B_L+16\big((s+8)i+s j\big).
 \tag{4}
$$

The leading group order $sP$ stays fixed. All table choices and the
literal homogeneous matrix appear in `coefficients` and `matrix`.

## 4. Finite intervals

Put $N=9^L$. We list the exact checks for applying (4). In the
class-count case put $T=A_L$, $b=8 B_L$, $c_*=25/4$. In the deficiency
case put $T=P-A_L$, $b=-8B_L$, $c_*=11/25$. For a target $t$ in either
case write $C=(t-b)/T$. The table specifies intervals for $C$.

| Target | $L$ | Lower endpoint | Upper endpoint |
|:---|:---|---:|---:|
| Class count | 16 | $N/50$ | $49N/50$ |
| Class count | 17 through 65 | $N/128$ | $49N/50$ |
| Deficiency | 56 | $N/160$ | $49N/50$ |
| Deficiency | 57 through 75 | $N/256$ | $49N/50$ |

Using (2) and (3) at the baseline, the following are finite rational
inequalities. They are checked by `region` and `intervals`.

1. For each row and each indicated $L$, one has $T\ge 9^{10}N$ and
   $9^{14}\le C\le49N/50$ throughout the interval.
2. At both endpoints $X$ of each interval,

$$
 Y=117N/50-413X/200>0,\qquad
 (c_* T)^4\le Y^4 X^3.
$$

3. Transform each interval $[l,h]$ to $[Tl+b,Th+b]$. In each target
   family the first interval contains $9^{41}$ or $9^{151}$ respectively.
   Each successive interval contains the preceding right endpoint and
   extends past it. The last reaches at least $9^{144}$ or $9^{199}$,
   respectively.

These checks include all 70 values of $L$. By convexity of
$x\mapsto x^{-3/4}$, the second check yields

$$
 \frac{413}{200}C+c_* T C^{-3/4}\le\frac{117}{50}N
 \tag{5}
$$

on the entire interval, without rounding endpoints to machine numbers.

## 5. Hitting the target

For class counts set $X=C-17C^2/T$. Choose $s=U^2+3V^2$ with
$0\le X-s\le100X^{1/4}$ and $sT+b\equiv t\bmod16$ by the explicit
residue table of [LARGE.md, Section 3](LARGE.md).
Here $T$ is odd, $t$ is odd and $b$ even. The proof of the norm gap
there uses only the size of $X$ and the requested odd residue.
We have $X>9^{13}$.

For deficiencies set $X=C+17C^2/T$. We need an approximation from above.
Choose the largest odd $a\le2\sqrt X$ not divisible by three, and
the smallest positive odd $d\ge\sqrt{(4X-a^2)/3}$. Then
$s=(a^2+3d^2)/4$ is odd and prime to three. Upon changing the sign of
$d$ if necessary, $a\equiv d\bmod4$, so
$U=(a+3d)/4$ and $V=(a-d)/4$ give $s=U^2+3V^2$.
Since $2\sqrt X-a<4$ and rounding up changes $d$ by less than two,

$$
 0\le s-X \le 4\sqrt3\,X^{1/4}+3<7X^{1/4}.
$$

In this case $sT+b$ is the deficiency of the baseline group, divisible
by 16, just like $t$.

In both cases $0.999C\le s\le1.001C$, using $C\ge9^{14}$ and
$C/T\le0.98/9^{10}$. The integer $D_*=|t-sT-b|/16$ satisfies

$$
 s(s+8)\le\frac{17}{16}C^2\le D_*
 \le\frac{17}{16}C^2+c_* T C^{1/4}
 \le s(M_1+M_2-s).
 \tag{6}
$$

For the upper norm estimate use $7(X/C)^{1/4}/16<11/25$ in the
deficiency case. To see the last step, divide by $C$ and apply (5).
This gives at most $2.34N-1.0025C$, whereas
$s(M_1+M_2-s)/C\ge0.999(2.375(N-1)-1.001C)$, which is larger.

Choose $0\le i<s$ satisfying $8i\equiv D_*\bmod s$. Then
$j=(D_*-(s+8)i)/s$ is a nonnegative integer by (6). Also $s+8<M_2<M_1$.
If $j>M_2$ replace $(i,j)$ repeatedly by $(i+s,j-s-8)$ until
$j\le M_2$. The final $j$ is then at least $M_2-s-7$, so
$i\le s(M_1+7)/(s+8)\le M_1$ by the upper bound in (6).
When no replacement is made the original $i$ already fits.
Thus (4) adds exactly $16D_*$ to the class number, or subtracts
$16D_*$ from the deficiency, as needed. This completes the proof.

Run `python3 verification/chain.py` to reproduce the interval checks,
evaluate small matrices on every assignment, and generate witnesses at
both new cutoffs. The function `witness` returns $(L,U,V,i,j)$, from which
`coefficients` and `matrix` specify the group via LARGE.md.
