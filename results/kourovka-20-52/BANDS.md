# Eight more intervals for class counts

**Result for 20.51.** Every odd $t\ge9^{26}$ occurs as the class
number of a nonabelian group of odd order. Sections 1 through 5 cover
$9^{27}$ to $9^{41}$. Section 6 adds $9^{26}$ through $9^{27}$. The results in [CHAIN.md](CHAIN.md)
and [LARGE.md](LARGE.md) take over from there.

The matrices from CHAIN.md can encode two integers in base nine.
We now vary some signs as in the last section of [POWERS.md](POWERS.md).
This changes the starting class count while preserving both available
digit ranges. The two lists have [37,260 words](verification/bands.txt) and
[14,276 words](verification/lower_words.txt). The proof uses
[bands.py](verification/bands.py) for exact arithmetic, including a
small calculation on norms. There is no assumption about prime values.

## 1. Varying the matrices

Keep the notation and table of CHAIN.md, including the exceptional
ray $(1,0,0)$ and the ordinary index $e(y)$. Use $L=10,\dots,16$,
$n=L+1$, $N=9^L$. For $L\ge12$ keep its pencil. For $L=10,11$ use
the following coefficient matrices of $u,v,w$ in place of its pencil.

```text
001100000   100101002   010101001
000000000   000100211   000100220
000011000   102112201   011110201
000000000   100000010   010000020
000000110   200220101   020210011
000000000   000222001   020212002
000000000   001210012   002220021
000000000   200010201   010020202
```

The ordinary ranks and missing columns are unchanged, checked on all
12 ordinary representatives. On the exceptional ray the row space is
now exactly the vectors vanishing in positions $0,1,8$ and constant on
each pair $2,3$ and $4,5$ and $6,7$. Its dimension is three. Relative
to CHAIN.md this multiplies the weight on the exceptional ray by $9^3$
before changing any signs. Indeed the three rank tests using the last
row or the surviving top rows use only columns $0,1,8$. Thus, writing
$A,B$ for our new starting sums, start with $A_L,B_L$ of CHAIN.md and
for the second pencil add to $A_L$ only

$$
 2(9^3-1)(9^{n+2}+9^2H+9R),
$$

where $H,R$ are given just above (3) in CHAIN.md. The factor 2 counts
the two nonzero representatives.

Each row of bands.txt has a decimal code and a word of $L$ hexadecimal
digits, one for each top row $r=2,\dots,n$. From a digit take four signs
$\sigma_0,\dots,\sigma_3$, one per bit from least significant upwards.
A set bit gives $-1$. Use the following nine signs $d_r$.

* When $L\ge12$, the code is zero. Use
  $(1,1,\sigma_0,\sigma_1,\sigma_2,\sigma_3,1,1,1)$.
* When $L=10,11$, write the code as $1+4a+b$ with $0\le a\le b<4$.
  Put $\sigma_a,\sigma_b$ in positions 0 and 1 and 1 in position 8.
  Use the signs with indices outside $\{a,b\}$ in increasing order for
  the three pairs $2,3$ and $4,5$ and $6,7$, filling a leftover pair
  with ones. Both entries of each pair agree.

Multiply the top right row $x_{r-1}\mathbf{1}^{\mathsf T}$ and row $r$
of the coefficient table entrywise by $d_r$. This rule includes the
last row of the table. The calculation of $Z$ in (2) of CHAIN.md is
unchanged since $\alpha$ is invariant under sign changes. At ordinary
rays with a nonzero followed by zero, at least one surviving row
has nonzero entry in the missing column. At $y=0$ and at the exceptional
ray, column 8 still guarantees a pivot in every case of a nonzero tail.

## 2. Computing the change

Only vectors $x$ with at least one nonzero entry followed immediately
by zero need attention. Let $J$ be the set of indices $r$ with
$x_{r-1}\ne0$ and $x_r=0$. Let $z$ count the zero entries of $x$.
If $J$ is nonempty, define $k$ as the dimension of the span of
$(1,\sigma_0,\sigma_1,\sigma_2,\sigma_3)$ for the digits in $J$.
This equals the dimension of the span of the $d_r$ since their coordinates
give the same five entries with repetition. The change in the weight
at $y=0$ is

$$
 9^z(9^{8-k}-9^7).
$$

For the first pencil the exceptional contribution stays fixed since the
three projected signs are constant. For the second pencil take
$k'$ to be the dimension after projection modulo the row space on that
ray. This is the rank of the triples $(\sigma_a,\sigma_b,1)$,
equal to the minimum of three and the number of distinct triples, since
any three are independent. The change over the two exceptional vectors
combined is

$$
 2\cdot9^z(9^{5-k'}-9^4).
$$

Both formulas follow by counting the ranks of the surviving top rows
after eliminating nonzero diagonal entries, and then the extra rank from
the bottom row in a zero diagonal column. The verifier sums over binary
supports, with multiplicity $2^{n-z}$ for choices of signs of $x$.

Denote the total changes in $A,B$ by $-16a_i,-16b_i$ at certificate row
$i$ of a fixed length. Here $B$ receives just the change at $y=0$.
These numbers are integral, checked directly. Set $M_1=11(N-1)/8$,
$M_2=N-1$, $J_*=M_1+M_2$.

### A second choice of group over the same matrix

Let $Q$ be the group from the matrix with the extra scalar block $[u]$,
as in LARGE.md, and use its map to $C_3$. For the underlying programmed
sums $A',B'$, this group has $A'+8B'$ classes and the kernel has $3A'$
classes. Match the quotient with any group mapping onto $C_3$ whose
kernel $Y$ has $s$ classes of which $f$ are fixed. The commuting-lift
argument of [POWERS.md](POWERS.md#matching-cyclic-quotients) gives

$$
 f(A'+8B')+(s-f)(3A')/3=s A'+8f B'.
$$

Here we use the following two possibilities.

* Use a norm $e=U^2+3V^2>1$ prime to 6, with $s=e$, $f=1$, as before.
* Take $f\in\{5,7,11,13,17\}$, $e\equiv1\bmod6$, and require
  $\gcd(e+8,f)=1$ and $q=1+f(e+8-9f)$ prime with $q>1$.
  Since $3f\mid q-1$, use the scalar Frobenius group of order $3fq$,
  projecting its complement to the quotient of order three. The kernel
  $Y$ is the scalar Frobenius group of order $fq$, so
  $s=f+(q-1)/f=e-8(f-1)$. The whole group has $3f+(q-1)/(3f)$
  classes. By the cyclic quotient formula the fixed class count in
  $Y$ is exactly $f$.

Thus $s=e-8(f-1)$ and $\gcd(s,8f)=1$ in both cases.
The available class counts include

$$
 s(A-16a_i)+8f(B-16b_i)+16((s+8f)h+s k),
 \quad 0\le h\le M_1,\quad 0\le k\le M_2 .
 \tag{1}
$$

The signs have no effect on the changes available in the digit table.
The group order is $|Y|\cdot9^{L+10}3^{L+6}$. The projection onto the
auxiliary Frobenius group is surjective, so the resulting group is
nonabelian.

## 3. A short exact check on norms

For $10^7<X<280\,000\,000$ and any odd residue modulo 16 there exists
an integer $s=U^2+3V^2$ in that residue, prime to 6, with
$0\le X-s\le1152$. To check this, enumerate all $U\ge1,V\ge0$ of
opposite parity with $3\nmid U$ and $U^2+3V^2\le280\,000\,000$.
Mark position $\lfloor s/6\rfloor$ of a byte array. Such $s$ are all
1 modulo 6, so there is no aliasing. In each of the eight subsequences
of positions modulo eight, the program checks that no 24 consecutive
positions are unmarked. These subsequences give exactly the eight odd
residues of $s$ modulo 16. The last 24 candidates at or below $X$ in
the required progression of step 48 therefore include a marked value.

For $3\,300\,000+480<X<36\,000\,000$ we have a stronger bound
when either of the preceding two constructions is allowed. In every
odd residue modulo 16 one can arrange $0\le X-e\le480$.
Start with the same norm marks. For each of the five allowed $f>1$
sieve $q=1+9f(1-f)+6fm$ at $e=6m+1$. Remove the single progression
corresponding to $\gcd(e+8,f)>1$. For each prime
$r\le\sqrt{1+17\cdot36\,000\,000}$ not dividing $6f$, remove the
single progression where $r\mid q$. The primes dividing $6f$ never
divide $q$. In the stated range $q$ exceeds the largest sieving prime.
Mark every surviving $e$ as usable. In each of the eight progressions
of step 48 the program checks that no ten consecutive candidates from
$3\,300\,001$ to $35\,999\,995$ are all unmarked. As an independent
check, [check_bands.py](verification/check_bands.py) sieves ordinary
odd integers first and then reads the necessary progressions from the
prime table.

## 4. Checking that consecutive rows suffice

For each $L$, index the certificate rows in file order, first row 0 and
last row $m$. Check that the $a_i$ increase strictly. Put

$$
 G=\max_{i<m}(a_{i+1}-a_i),\quad W=a_m-a_0,\quad Q=\max_i b_i-\min_i b_i,
$$

$$
 T=A-16a_m,\qquad z_*=8(B-16b_m),\qquad C=(t-z_*)/T .
$$

Also let $R_+=\max(0,\max_{i<m}(b_{i+1}-b_i))$.
Use the following ranges.

| $L$ | Rows | Lower $C/N$ | Upper $C/N$ |
|---:|---:|---:|---:|
| 10 | 20,000 | $4\,400\,000/N$ | $23/50$ |
| 11 | 13,810 | $9/2000$ | $23/50$ |
| 12 | 2,770 | $9/2000$ | $23/50$ |
| 13 | 530 | $9/2000$ | $23/50$ |
| 14 | 120 | $9/2000$ | $23/50$ |
| 15 | 20 | $9/2000$ | $23/50$ |
| 16 | 10 | $9/2000$ | $23/50$ |

Translate the ranges back by $t=TC+z_*$. The function `regions` checks
that these closed intervals overlap successively and cover
$[9^{27},9^{41}]$. It also checks $T\ge9^{10}N$ and the two inequalities

$$
 2.065C+E(C)+8 F Q/C\le0.999(J_*+W),\tag{2}
$$

$$
 G+8 F R_*/(0.999C)+2.002C+8F\le J_* .\tag{3}
$$

For $L=10$ up to $C=N/100$ use $F=17$, $R_*=R_+$ and
$E(C)=(38T-z_*)/C$. Else use $F=1$, $R_*=Q$ and the following bound.
For $L=10$ up to $C=2N/25$ use $E(C)=72T/C$. Otherwise use
$E(C)=25T C^{-3/4}/4$. Each check only needs the endpoints by convexity,
including both choices at each switch. All decimals here are exact
rationals. The fourth-root inequality is tested by fourth powers after
checking the signs.

Choose $e\le X=C-17C^2/T$ with $eT+z_*\equiv t\bmod16$.
The requested residue is odd because $T$ is odd and $z_*$ even.
On the first subinterval use the combined bound of 480 in Section 3.
Here $3\,300\,000+480<X<36\,000\,000$. On the second subinterval
use the norm bound of 1152, since $10^7<X<280\,000\,000$.
Else $C\ge10^8$ and the general norm approximation from LARGE.md
gives $X-e\le100 X^{1/4}$. Always $1\le f\le F$,
$0.999C\le s\le1.001C$ and $s+8f=e+8<M_2$.

## 5. Selecting the row

Write

$$
 D_i=(t-s(A-16a_i)-8f(B-16b_i))/16 .
$$

This is integral since $f$ is odd and $s\equiv e\bmod16$.
At the last row

$$
 D_m=(C-e)T/16+(f-1)(T-z_*/8)/2.
$$

The second term is nonnegative, and bounded by $8T-z_*$ when $f>1$.
Since $s\le e\le C$, it follows that

$$
 s(s+8f)\le17C^2/16\le D_m\le17C^2/16+C E(C).
$$

At the first row $D_0\le D_m-s W+8fQ$. By (2) this gives
$D_0\le0.999C J_*-1.0025C^2\le s(J_*-s)$.
The upward step from one row to the next satisfies

$$
 D_{i+1}-D_i\le sG+8fR_*\le s(J_*-2s-8f)
$$

by (3). Therefore the first row with $D_i\ge s(s+8f)$ also satisfies
$D_i\le s(J_*-s)$. This does not require monotonicity of the $D_i$.
Choose $0\le h<s$ with $8f h\equiv D_i\bmod s$ and
$k=(D_i-(s+8f)h)/s\ge0$. If $k>M_2$, repeatedly add $s$ to $h$
and subtract $s+8f$ from $k$ until $k\le M_2$. In that case
$k\ge M_2-s-8f+1\ge0$, so $h\le s(M_1+8f-1)/(s+8f)\le M_1$.
This gives (1) exactly.

Run `python3 verification/bands.py`. Its function `witness` returns the
length, $s,f$, auxiliary parameters $(U,V)$ or $(q)$, two digit integers,
the code and the word. The table was found by sampling signed rows and
retaining overlapping intervals. No coverage claim depends on probabilities
or on replaying that search.

## 6. One last interval

The same construction reaches **every odd $t\ge9^{26}$** by adding
one last interval. This refinement uses a different list of length-ten
words and more Frobenius complements. The check is [lower.py](verification/lower.py).

For $479\,000\le e\le4\,450\,000$ with $e\equiv1\bmod6$,
one can use the norm construction, or the second group in Section 2
with $5\le f\le571$, $\gcd(f,6)=1$. We can also require
$1000f\le s=e-8(f-1)$ in all cases. To verify this claim first mark the
norms. For each allowable $f$ apply the linear sieve of Section 3 with
all primes through $\sqrt{1+571\cdot4\,450\,000}$. Now $f$ may be
composite. For each prime dividing $f$, exclude the single progression
with $e+8$ divisible by that prime. For the other primes $r>3$ exclude
divisibility of $q$ by $r$. Again every $q$ exceeds the largest
sieving prime, and the factorization of $q-1$ is immaterial to the
argument giving an order-$3f$ scalar. Discard $1008 f>e+8$. Every
one of the 661,833 inputs is covered. The independent computation in
`check_bands.py` checks each selected prime by trial division and
checks the norm entries via the criterion in PROOF.md.

Use [lower_words.txt](verification/lower_words.txt) in its displayed
order, retaining $N=9^{10}$, $T,z_*,W,Q,J_*$ from Section 4 with
this list. Put $480\,000\le C\le4\,450\,000$. The left and right
endpoints after applying $t=TC+z_*$ enclose
$[9^{26},9^{27}]$. As before $T\ge9^{10}N$ and $0<z_*\le8T$.
At both endpoints check the following rational inequality, which
extends to the interior by convexity.

$$
 2.065C+\frac{3T+285(T-z_*/8)+4568Q}{C}
 \le0.99(J_*+W).
 \tag{4}
$$

There is no monotonicity requirement on the $a_i$. For each of the
14,275 consecutive steps let $\delta a=a_{i+1}-a_i$ and similarly
define $\delta b$. The certificate verifies both

$$
 \delta a\le2.37N,\qquad
 \delta a+\delta b/125\le2.37N .
 \tag{5}
$$

Take the largest $e\le X=C-17C^2/T$ with $e\equiv1\bmod6$
and $eT+z_*\equiv t\bmod16$. The two congruences agree modulo two,
so $X-e<48$. Also $X>479\,000+48$. Choose $s,f$ as above.
The bounds give $0.99C\le s\le C$, since $17C/T+(48+8\cdot570)/C<0.01$.
At the last row

$$
 s(s+8f)\le D_m\le17C^2/16+3T+285(T-z_*/8).
$$

Thus (4) gives $D_0\le s(J_*-s)$ exactly as in Section 5, using
$8f\le4568$. The advantage of (5) is that $0\le8f/s\le1/125$,
so linear interpolation gives

$$
 D_{i+1}-D_i=s\,\delta a+8f\,\delta b
 \le 2.37N s\le s(J_*-2s-8f).
$$

The last inequality uses $2.37N+2\cdot4\,450\,000+4568\le J_*$.
Section 5 now applies unchanged. This establishes the additional
interval.

For example, at $t=9^{26}$ the program gives $s=490705$, $f=7$,
$q=3434887$, digit integers $1826117760$ and $3486586954$, code 2
and word `3170f97e67`. Independent enumeration of the $3^{14}$
matrices for this single group reproduces its exact class count.
