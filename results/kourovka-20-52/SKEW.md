# Alternating forms and two shorter bounds

**Theorem.** Every odd $t\ge9^{20}$ is the class number of a finite
nonabelian group of odd order. Every multiple of $16$ at least $9^{120}$
is the order minus the class number of such a group.

Use [LARGE.md](LARGE.md) at and above $9^{144}$ for the first statement
and $9^{199}$ for the second. Below these thresholds we shorten the
construction of [CHAIN.md](CHAIN.md) by working with alternating forms.
All checks in this note are in [skew_counts.py](verification/skew_counts.py),
with the [list of words](verification/skew_words.txt) and the coefficient
checks in [BANDS.md](BANDS.md). The asymptotic order bound $O(t\log t)$
for class numbers is unaffected.

## 1. The group

Suppose $\Omega(\xi)$ is a $2m$ by $2m$ alternating matrix of linear forms
over $\mathbb F_3$ on $d$ parameters, including $u$. Put
$A=\sum_\xi 3^{2m-\operatorname{rank}\Omega(\xi)}$ and let $B$ be the
part with $u=0$. Each summand is $9^{m-\operatorname{rank}\Omega(\xi)/2}$
because every alternating form has even rank. Define a bilinear map by
$\xi\cdot F(a,b)=a^{\mathsf T}\Omega(\xi)b$. Make
$\mathbb F_3^{2m}\times\mathbb F_3^d$ a group by

$$
 (a,c)(b,h)=(a+b,c+h+F(a,b)/2).
$$

Bilinearity gives associativity, the identity is zero and inversion is
negation. The commutator in the last coordinates is $F(a,b)$. At fixed
$a$, the class count is the size of the annihilator of $F(a,-)$,
so summing over $\xi$ first gives exactly $A$.

Adjoin two more coordinates in the first factor, with alternating matrix
the direct sum of $\Omega$ and the block
$\left(\begin{smallmatrix}0&u\\-u&0\end{smallmatrix}\right)$.
The enlarged group has order $P=9^{m+1}3^d$ and $A+8B$ classes.
Projecting to the first of the new coordinates gives a quotient of
order three with kernel of class number $3A$. Match this quotient
with either auxiliary group of [BANDS.md, Section 2](BANDS.md).
If the other kernel $Y$ has $s$ classes of which $f$ are fixed,
the resulting group has

$$
 |G|=P|Y|,\qquad k(G)=s A+8 f B. \tag{1}
$$

The enlarged group is a quotient of $G$ and is nonabelian by the
new block. All orders are odd.

## 2. A smaller pencil

Use the parameters and ray numbering of CHAIN.md, with $n=L+1$,
$\xi=(x_1,\ldots,x_n,y)$, $y=(u,v,w)$, $x_0=0$ and $N=9^L$.
Take $m=n+6$ and $d=n+3$. The blocks below give the coefficient
matrices of $u,v,w$ in an alternating matrix $E(y)$, read in base
three one entry at a time.

```text
00000000000   00000000210   00000000000
00000000000   00000000000   00000000101
00000110002   00002121120   00001212210
00002002010   00002201012   00002201012
00010120020   00110202111   00210011202
00202001011   00211010200   00110011211
00201000021   00100200101   00202200110
00010200022   00221000120   00122200202
00000000000   10202122001   02101121000
00021211000   20122001002   00220220002
00100221000   00012020210   02011201010
```

At an ordinary ray it has rank ten with row and column $e(y)$ zero.
At the exceptional ray $(1,0,0)$ it has rank four with rows and
columns $0,1,8$ zero. The verifier checks these thirteen statements.

Use the table $c$ and offsets $\lambda$ of CHAIN.md, Sections 2 and 3.
Take a word of length $L$ in the decimal digits and prepend a zero.
At position $i$ starting at 1 use the digit as a zero-based index
into $(0,656,716,1,657,717,2,658,718,996)$, obtaining an integer $D$.
The vector $d_i$ has coordinates $1+\operatorname{bit}_e(D)$ for
$0\le e<8$ and final three coordinates $1,\lfloor D/256\rfloor\bmod3,
\lfloor D/768\rfloor\bmod3$.

Index $\Omega$ by $A_i,B_i$ for $1\le i\le n$, then $Z,R_0,\dots,R_{10}$.
Use the following entries and their negatives in transposed positions,
setting unspecified entries to zero.

$$
 \Omega(A_i,B_i)=x_i,\quad
 \Omega(Z,B_i)=x_{i-1},\quad
 \Omega(A_i,R_e)=x_{i-1}d_{i,e},
$$

$$
 \Omega(R,R)=E(y),\qquad
 \Omega(Z,R_e)=\lambda_e(y)+\sum_i c_{i,e}d_{i,e}x_i
 \quad(0\le e\le8).
$$

## 3. Exact rank calculation

Eliminate every pair $A_i,B_i$ with $x_i\ne0$. The change to the
$Z,R$ row is $-x_{i-1}^2d_i/x_i$ for each such pair. The other
remaining entries do not change.

If $x$ is nonzero exactly from $j$ through $n$, at an ordinary ray
the pivot test is now

$$
 \lambda_e(y)+c_{j,e}d_{j,e}x_j+
 \sum_{i>j}(c_{i,e}-1)d_{i,e}x_i=0,\qquad e=e(y).
$$

The first nine entries of each $d_i$ are nonzero. Rescaling each
nonzero $x_i$ by the relevant sign preserves the count of zeros, so
(2) and the digit table of CHAIN.md apply. At $y=0$ and the exceptional
ray, column 8 tests $x_j\ne0$ and supplies an extra pair. At $x=0$
the exceptional offset also supplies an extra pair via column 0.

A descent means $x_{i-1}\ne0$, $x_i=0$. If any occurs, use its $B_i$
to eliminate $Z$. This removes all dependence on the table and offsets.
Write $z$ for the number of zeros among the $x_i$. The remaining
nonzero part, after discarding duplicate rows together with the
corresponding columns by congruence, has rank $2r$ given by

$$
 2r=\operatorname{rank}
 \begin{pmatrix}0&D_*\\-D_*^{\mathsf T}&E(y)\end{pmatrix},
$$

where $D_*$ has one copy of each $d_i$ at a descent. Thus the original
rank is $2(n-z)+2+2r$ and the weight is $9^{z+5-r}$.
For a single repeated direction, the half-rank $r_0$ here is 1, 3 or 6
at zero, exceptional and ordinary parameters respectively. Indeed the
new row is nonzero on the radical in each case. In general $r_0\le r\le10$,
using a principal submatrix for the first bound and size at most 21
for the second.

Put $H=\sum_{j=1}^n9^{j-1}2^{n-j+1}$ and $R=11^n-9^n-H$. The
baseline $A,B$ use the zero digits of the two encoded integers and the
single direction given by the all-zero word. The $y=0$ contribution is
$9^{n+6}+9^5 H+9^4 R$. Each nonzero exceptional parameter contributes
$9^{n+3}+9^3 H+9^2 R$. Formula (3) of CHAIN.md gives the ordinary
contributions. Restrict to $u=0$ for $B$.

Write $16a,16b$ for the losses in these sums when a word replaces
the all-zero word. Only supports with descents contribute. For each
such support use multiplicity $2^{n-z}$ and subtract its new weight
from the old one. The verifier scales the calculation by $9^5$ to
clear any negative exponents before multiplying by $9^z$. All divisions
are checked. With $M_1=11(N-1)/8$, $M_2=N-1$, $J=M_1+M_2$,
we obtain the following family from (1), for independent integers
$0\le i\le M_1$ and $0\le j\le M_2$.

$$
 k(G)=s(A-16a)+8f(B-16b)+16\big((s+8f)i+s j\big),
 \qquad P=9^{L+7}3^{L+6}. \tag{2}
$$

## 4. Intervals for class numbers

In each list let the first and last rows be $0$ and $l$ and use the
losses $a_i,b_i$ in file order. Define

$$
 T=A-16a_l,\quad z_*=8(B-16b_l),\quad C=(t-z_*)/T,\quad
 W=a_l-a_0,\quad Q=\max b_i-\min b_i .
$$

Write $G,R_+$ for the largest positive steps of $a_i,b_i$ respectively,
taking zero if none occur. Use the following ranges.

| Word list | Rows | Lower $C$ | Upper $C$ |
|---|---:|---:|---:|
| 7-13 | 59 | 480000 | 1600000 |
| 7-10 | 27 | 1400000 | 3200000 |
| 7-6 | 16 | 2900000 | 4150000 |
| 7-4 | 15 | 3900000 | 4450000 |
| 8 | 75 | 480000 | 18000000 |
| 9 | 75 | 1600000 | 170000000 |
| 10 | 45 | 16000000 | 1500000000 |
| 11 | 65 | 147000000 | 14000000000 |
| 12 | 14 | 1250000000 | $23N/50$ |
| Each $L=13,\ldots,67$ | 1 | $9N/2000$ | $23N/50$ |

The first number of each key is $L$. In the last line use the all-zero
word. Check $T\ge9^7N$, $T$ odd, $0<z_*\le8T$, $W\ge0$, $C+8<M_2$.
The 64 intervals transformed by $t=TC+z_*$ overlap successively and
enclose $[9^{20},9^{144}]$.

As in BANDS.md use $X=C-17C^2/T$, choosing $e\le X$ with
$eT+z_*\equiv t\bmod16$ and $s=e-8(f-1)$. The following table gives
$F\ge f$ and a bound $16D$ on $X-e$.

| Range of $C$ | $F$ | $D$ | Reason |
|---|---:|---:|---|
| Up to 4450000 | 571 | 3 | BANDS.md, Section 6 |
| 4450000 < C <= 35000000 | 17 | 30 | Combined sieve in BANDS.md, Section 3 |
| 35000000 to 270000000 | 1 | 72 | Norms in BANDS.md, Section 3 |
| From 270000000 | 1 | $25C^{1/4}/4$ | LARGE.md, Section 3 |

Indeed $X/C\ge1-17/9^7$. At the first left endpoint we have
$X>479000+48$, and throughout the next two ranges $X$ is in the
respective sieved intervals. In the last range the elementary norm
estimate applies. In fact $X>10^8$ there, so both nonnegative
coordinates exist by the gaps 10 and 6 in the residue table,
and the proof of its error bound $100X^{1/4}$ applies directly.
In all cases $0.99 C\le s\le C$ by subtracting
$17C^2/T+16D+8(F-1)$ from $C$.

At both endpoints of each applicable part check

$$
 2.065 C+\frac{D T+(F-1)(T-z_*/8)/2+8FQ}{C}
 \le0.99(J+W),\tag{3}
$$

$$
 G+\frac{8F R_+}{0.99 C}+2.002 C+8F\le J .\tag{4}
$$

The decimals are rational. Each left side is convex. The final
fourth-root check in (3) uses fourth powers after checking positivity.
Set $D_i=(t-s(A-16a_i)-8f(B-16b_i))/16$. These are integers by the
congruence and oddness of $f$. As in BANDS.md, Section 5,

$$
 s(s+8f)\le17C^2/16\le D_l
 \le17C^2/16+DT+(F-1)(T-z_*/8)/2.
$$

Here $8f\le C/16$. By (3), $D_0\le D_l-sW+8f Q
\le0.99 C J-1.0025 C^2\le s(J-s)$. By (4) no upward step exceeds
$s(J-2s-8f)$. Therefore the first row with $D_i\ge s(s+8f)$ also has
$D_i\le s(J-s)$. The bounded two-integer argument of BANDS.md gives
(2) with the required class number.

## 5. Intervals for deficiencies

Use only the all-zero word and the auxiliary norm with $f=1$, $|Y|=s$.
In this case (2) gives the deficiency

$$
 sT-8B-16\big((s+8)i+s j\big),\qquad T=P-A .
$$

For $L=45,\ldots,76$ take $N/256\le C\le49N/50$, now with
$C=(t+8B)/T$. The transformed intervals $t=TC-8B$ overlap and enclose
$[9^{120},9^{199}]$. Check $T\ge9^{10}N$ and $C\ge9^{14}$.
At both endpoints verify

$$
 Y=117N/50-413C/200>0,\qquad (11T/25)^4\le Y^4 C^3.
$$

These are precisely the hypotheses for the upper norm estimate and
the deficiency argument in CHAIN.md, Sections 4 and 5. The same
two integers now solve the new deficiency equation.

Run `python3 verification/skew_counts.py` to check the rank conditions,
numerical inequalities, interval overlaps and 1,632 generated witnesses.
Giving a compiled [recount.cpp](verification/recount.cpp) as its argument
also evaluates all $3^{11}=177147$ matrices for the group at $9^{20}$.
