# The field of order 27 and the middle range

The goal of this calculation is to link the prime check in [PRIMES.md](PRIMES.md)
to the large class numbers in [SKEW.md](SKEW.md). The first interval is

$$
             10^{11}\le t\le45\cdot10^{15},\qquad t\text{ odd}.
$$

The [last interval](SWEEP.md) continues from there through $9^{20}$.
The finite computations here concern small matrices and intervals of integers.
They do not construct multiplication tables of size comparable to the final
groups.

## 1. The seven-dimensional form

Use $\mathbb F=\mathbb F_3[\theta]/(\theta^3-\theta-1)$, a field since
the cubic has no root in $\mathbb F_3$. Write coordinates in the order
$1,\theta,\theta^2$. Identify $y=(u,v,w)$ with $u+v\theta+w\theta^2$.
Write $[a]_0$ for the constant coordinate of $a\in\mathbb F$.
On $\mathbb F\oplus\mathbb F\oplus\mathbb F_3$ take the alternating form

$$
 E_y((x,z,c),(w',t,h))=
 \big[y(xt-zw')+c(y^9w'-y^3t)-h(y^9x-y^3z)\big]_0 .
$$

This is linear in $y$ since cubing is $\mathbb F_3$-linear. For $y\ne0$
its restriction to the first six coordinates is nondegenerate. In fact
multiplication by a nonzero field element is onto, and the functional
$[\,\cdot\,]_0$ is nonzero. Direct substitution gives the radical line

$$
                     g_y=(y^2,y^8,1).
$$

Take the thirteen projective representatives $y$ having first nonzero
coordinate 1, in lexicographic order with $0<1<2$. The first four have
$u=0$. Given a linear vector $\lambda(y)\in\mathbb F_3^7$, set
$h_y=\lambda(y)\cdot g_y$, using the ordinary dot product in coordinates.
As $\lambda$ varies, these thirteen values satisfy just one linear relation
whose coefficient vector is

$$
              (1,1,1,2,1,2,2,1,1,1,2,1,1).
$$

The matrix with rows $g_y\otimes y$ has rank 12 and the displayed
relation annihilates it. Both are checked in [field.py](verification/field.py).
Consequently any pattern of zero and nonzero values occurs except a
single nonzero. Any support of size at least two splits into pairs and
triples. On a pair take the two weighted values $1,-1$ and on a triple
take $1,1,1$. This supplies the relation and hence the desired map.

## 2. A class number in two coordinates

Use $n$ positions and a matrix $\Omega$ of size $2n+8$ with coordinates
$A_i,B_i$ for $1\le i\le n$, then $Z$ and seven coordinates $R$.
Take parameters $(x_1,\ldots,x_n,y)$, put $x_0=0$ and choose vectors
$c_i,d_i\in\mathbb F_3^7$. All omitted entries are zero apart from the
transposes required by alternation. Put

$$
 \Omega(A_i,B_i)=x_i,\quad
 \Omega(Z,B_i)=x_{i-1},\quad
 \Omega(A_i,R)=x_{i-1}d_i,
$$

$$
 \Omega(R,R)=E_y,\qquad
 \Omega(Z,R)=\lambda(y)+\sum_{i=1}^n x_i c_i .
$$

As in SKEW.md, Section 1, let $A',B'$ be the sum of
$9^{n+4-\operatorname{rank}(\Omega)/2}$ and its part with $u=0$.
The enlarged group has order $P=9^{n+5}3^{n+3}$.
For now take every $d_i=V=(0,0,0,0,0,0,1)$. Impose the following
condition in $\mathbb F_3^7$ for every $j$ and all choices of signs.

$$
             c_j+\sum_{i>j}\epsilon_i(c_i-d_i)\ne0 . \tag{1}
$$

With $N=9^n$ put

$$
 H_n=\sum_{j=1}^n9^{j-1}2^{n-j+1},\quad
 R_n=11^n-N-H_n,\quad Q_n=N+H_n+R_n/9,
$$

$$
 A=9^{n+4}+9^3 H_n+9^2 R_n+26Q_n,\qquad B=A-18Q_n .
$$

We claim that $A'=A+16(I+J)$, $B'=B+16I$ for the following integers.
For the ray $y$ set $a_{i,y}=c_i\cdot g_y$, $b_{i,y}=d_i\cdot g_y$.
With $\alpha(0)=2$ and $\alpha(1)=\alpha(2)=-1$, define

$$
 Z_{j,y}=\frac{2^{n-j+1}+\alpha(h_y)\alpha(a_{j,y})
                    \prod_{i>j}\alpha(a_{i,y}-b_{i,y})}{3},
 \qquad
 L_y=N[h_y=0]+\sum_{j=1}^n9^{j-1}Z_{j,y}.
 \tag{2}
$$

Take $I$ to be the sum of the first four $L_y$ and $J$ the sum of
the remaining nine.

To check the claim, pivot on each pair with $x_i\ne0$ as in SKEW.md.
At $x=0$ the zero field parameter contributes $9^{n+4}$. At a nonzero
field parameter the weight is $9^n(1+8[h_y=0])$. If the nonzero
coordinates of $x$ are a final interval starting at $j$, the residual
$Z,R$ row is

$$
             \lambda(y)+x_j c_j+\sum_{i>j}x_i(c_i-d_i).
$$

At $y=0$ it is nonzero by (1), so the weight is $9^{j-1+3}$.
At nonzero $y$ the weight is $9^{j-1}$ times 9 if this row annihilates
$g_y$, times 1 otherwise. The number of sign choices giving annihilation
is $Z_{j,y}$ by the character sum in CHAIN.md, Section 2.

Otherwise a descent $x_{i-1}\ne0$, $x_i=0$ occurs. If $z$ coordinates
of $x$ vanish, the remaining form after removing the $n-z$ pairs
and the pair using $Z$ has half-rank 1 at $y=0$ and 4 otherwise,
since $V\cdot g_y=1$. The weights are $9^{z+2}$ and $9^{z-1}$
respectively. The sum of $9^z$ on these supports with sign multiplicities
is $R_n$. This proves the claimed formula, counting each nonzero ray
twice. The same calculation works with other directions $d_i$ once
the contributions at descents are corrected.

## 3. Five finite rectangles

The following rectangles are inclusive. Row numbers begin at zero, and
$k$ counts the zero offsets among the first four rays.

| Row | $n$ | $k$ | $I$ | $J$ |
|---:|---:|---:|---:|---:|
| 0 | 4 | 1 | 7540 to 9690 | 21500 to 58300 |
| 1 | 4 | 2 | 13340 to 17000 | 21500 to 58300 |
| 2 | 4 | 3 | 19810 to 24290 | 21500 to 58300 |
| 3 | 5 | 3 | 198000 to 207000 | 175000 to 515000 |
| 4 | 5 | 3 | 198000 to 207000 | 320000 to 370000 |

Rows 0 to 3 use only $c_i$ with last coordinate 1, which ensures (1).
Row 4 is used to extend the construction. Write
$\operatorname{vec}(a)$ for the seven base-three digits of $a$ with
least significant digit first. Put

$$
 U=\langle \operatorname{vec}(1036),\operatorname{vec}(1066),
                     \operatorname{vec}(1083)\rangle .
$$

The dimension is three and $V\notin U$. All three generators have
nonzero dot product with every $g_y$. Row 4 uses the fixed zero
pattern `1110111110000`, where 1 means zero. It satisfies the
stronger form of (1) with the left side outside $U$.

### Finite verification of the rectangles

The only input data to [rectangles.cpp](verification/rectangles.cpp)
are computed from the formulas above by field.py. The row check
keeps one byte for each possible sum $J$. For each $I$ in the
specified range the following steps suffice.

1. For a single ray compute (2) for the $3^n$ sequences of the
   $a_{i,y}$, first with nonzero offset. The value for zero offset
   is $N+H_n$ minus twice the first value, since $b_{i,y}=1$.
2. Select four such sequences giving $I$ by joining sums of two
   sequences on each side. In rows 0 to 3 the first $k$ offsets
   start at zero and the four sequences and their offsets may be
   permuted together. For row 4, keep the order and prescribe the
   final evaluations at these four rays as $(0,1,1,2)$.
3. At each position take the vectors $c_i$ with the four required
   evaluations. The program checks that each four-tuple has 27
   preimages and that nine of these have last coordinate 1.
   In rows 0 to 3, run through the nine choices at every position.
   Mark the sums for all allowed choices of the other nine zero
   flags. Specifically, start at all nonzero and form subset sums
   of the nine changes $N+H_n-3 L_y$ where $L_y$ is the nonzero-offset
   value. When $k=3$, exclude the all-zero choice on those nine rays.
4. For row 4 use all 27 choices per position, subject to the quotient
   test. Work backwards in $\mathbb F_3^7/U$. The last vector must
   have nonzero projection. At position $j$ the forbidden projections
   are the signed sums of $c_i-V$ over $j<i\le5$. This set is closed
   under negation, so add the new $c_j-V$ to each element and include
   the negatives to obtain the next forbidden set. For the last step
   it suffices to discard forbidden $c_1$. Mark $J$ with the prescribed
   nine offsets for each surviving sequence.
5. Keep selecting four sequences in Step 2 until the entire required
   interval has been marked. The trial limit of 128 is a check on
   running time. Any uncovered integer fails the program. The
   deterministic order of the trials has no mathematical role.

The positions of the zero flags determine a genuine linear $\lambda$
by Section 1. The algorithm is exhaustive over the required pairs
$(I,J)$, even though it only needs a subset of the available matrices.
Its optional `--find I J` mode gives one sequence of vectors and the
thirteen zero flags for a requested pair.

## 4. Extending the last rectangle

Choose $n=6,\dots,9$ and a vector $d\notin U$, normalized to first
nonzero coordinate 1. There are $(3^7-3^3)/2=1080$ such directions.
For $6\le i\le n$ put $d_i=d$ and $c_i=d+v_i$, where $v_i$ is
any one of the three generators of $U$ or their negatives.
Keep the first five positions from row 4, with $d_i=V$ there.
Condition (1) holds. For an initial position at most five, appending
vectors in $U$ preserves the nonzero projection. For a later initial
position the projection is that of $d$.

First consider the two sums in (2), before correcting the descents.
Appending a position changes $Z_{j,y}$ at every old position to
$2^{n-j}-Z_{j,y}$, where $n$ denotes the new length, since
$\alpha(v_n\cdot g_y)=-1$. At the new position the count is
$(2-\alpha(h_y))/3+\alpha(h_y)[c_n\cdot g_y=0]$.
For the first four and last nine rays let $p,q$ respectively denote
the sums of $\alpha(h_y)[c_n\cdot g_y=0]$. The new pair is

$$
 \left(9^{n-1}(31+p)+4H_{n-1}-I,\quad
       9^{n-1}(54+q)+9H_{n-1}-J\right). \tag{3}
$$

For example the constant 31 is $9\cdot3+4$, using three zero
offsets among four rays. The other constant is $9\cdot5+9$.
Thus replacing a rectangle by its image just reflects both intervals
and translates them, with widths unchanged.

There are two corrections to apply at the final length.

* If a support has a descent at some $i\le5$ and another at $i>5$,
  and $d\ne V$, the two surviving directions are linearly independent.
  The half-rank at $y=0$ rises from 1 to 2, losing $72\cdot9^z$.
  At nonzero $y$ the half-rank is still 4. Indeed the submatrix with
  $V$ already has rank eight, and the two directions with $E_y$ give
  an alternating matrix of size nine. When $d=V$ there is no change.
* If all descents are at $i>5$ and there is at least one, there is
  no change at $y=0$. At an ordinary parameter with $d\cdot g_y=0$
  the direction row lies in the row space of $E_y$. Adding it and
  its transpose leaves the rank six by alternation. This gains
  $8\cdot9^{z-1}$ at each of the two representatives. At other
  nonzero parameters there is no change.

Let $D_1$ be $72/16$ times the sum of $9^z 2^{n-z}$ over mixed
supports in the first case, and $D_2$ be $1/9$ times the corresponding
sum over supports in the second case. If $b,c$ are the counts of
$d\cdot g_y=0$ among the first four and last nine rays, add

$$
 \big(bD_2-[d\ne V]D_1,\ cD_2\big)
$$

to the final rectangle. Supports with descents only at $i\le5$
need no correction. The formulas $A'=A+16(I+J)$ and $B'=B+16I$
now hold with these corrected integers, even if $I$ becomes negative.

The function `corners` in [field_cover.py](verification/field_cover.py)
generates and deduplicates all these rectangles. Their widths are
9000 and 50000. The successive numbers of distinct lower corners for
$n=6,7,8,9$ are 1283, 18356, 149243 and 1012804.

## 5. From a rectangle to an interval

Take $r\equiv3\bmod6$ and a positive odd $f$ with $9f<r$ and
$\gcd(r,f)=1$. Require $q=1+f(r-9f)$ prime. Then $3f$ divides $q-1$.
Use the matched quotient in SKEW.md, Section 1 with the scalar
Frobenius group of order $3fq$ projecting onto $C_3$. Its kernel
has $s=f+(q-1)/f=r-8f$ classes of which $f$ are fixed. This includes
$f=1$, in which case the kernel is cyclic. Thus $s,r$ are coprime,
and for $C=(A-B)/2=9Q_n$ we have

$$
              k(G)=r A +16\big(r I+s J-f C\big). \tag{4}
$$

For a rectangle with lower corner $(i,j)$ and integer widths $a,b$
assume $s\le a+1$, $r\le b+1$. Put $h=(r-1)(s-1)$, $D=ri+sj-fC$.
The parenthesis in (4) attains every integer of

$$
                      [D+h,\ D+ra+sb-h]. \tag{5}
$$

Indeed for $h\le x\le ra+sb-h$, choose $0\le i'<s$ with
$ri'\equiv x\bmod s$. Then $j'=(x-ri')/s\ge0$ since
$x-ri'\ge1-s$. If $j'>b$, repeatedly increase $i'$ by $s$ and
decrease $j'$ by $r$ until $j'\le b$. Now $j'\ge b-r+1\ge0$
and $ri'\le ra+r-1$, giving $i'\le a$. If no changes are needed,
$i'<s\le a+1$ already. This proves (5).

## 6. The interval calculation

For each $n$ use the indicated inclusive ranges for $r$. A divisor
$d$ in the last column means to retain $\lceil m/d\rceil$ of the $m$
available rectangles, in a reproducible order. Rows with $n=4,5$
use the first four rectangles of Section 3 at their stated lengths.

| $n$ | Lower $r$ | Upper $r$ | Divisor |
|---:|---:|---:|---:|
| 4 | 1300 | 35500 | 1 |
| 5 | 1300 | 49000 | 1 |
| 6 | 3000 | 48500 | 1 |
| 7 | 3200 | 48500 | 1 |
| 8 | 3400 | 49500 | 4 |
| 9 | 4550 | 6900 | 2 |
| 9 | 6901 | 16500 | 8 |

For every allowed $r$ and $f$, test $q$ by the sieve of Eratosthenes
through $1+\lfloor r_{\max}^2/36\rfloor$. This suffices by completing
the square in $f(r-9f)$. For the residue $rA\bmod16$ take the interval
(5) shifted by $\lfloor rA/16\rfloor$. Its entries are possible values
of $\lfloor k(G)/16\rfloor$. Merge adjacent or overlapping closed
integer intervals in this residue.

The only accelerations in [field_cover.cpp](verification/field_cover.cpp)
that affect the interval list for $n\ge6$ are as follows.

* Skip intervals whose number of integers is less than $2^{24}$.
  Group the remaining ones at a fixed $r$ by the top bits of the
  left endpoint after subtracting a common origin, clearing the low
  24 bits. All starts in a single bucket differ by less than $2^{24}$,
  so its minimum left and maximum right endpoints delimit a covered
  interval. Every index into the bucket array is checked.
* After merging the buckets at a fixed $r$, intervals shorter than
  $\lfloor A/100\rfloor$ in endpoint difference may be discarded.
  The deterministic selection in the table and these discards only
  remove witnesses.

All signed arithmetic fits in 64 bits. In particular $A<3\cdot10^{12}$,
$C<8\cdot10^9$, the lower corner coordinates have absolute value below
$3\cdot10^9$, and $r\le50000$. The Python driver reconverts the merged
intervals to the original residue and checks their union across all
lengths separately for each of the eight odd residues. There is no
probabilistic step in the covering test.

### Example just above the prime check

At $t=100000000001$ choose $n=4$, $q=59341$, $f=215$. This gives
$r=2211$, $s=491$. Encode each vector as in Section 3 and use
$c=(806,740,1331,1274)$, with every $d_i=729$. For the seven rows
of the linear map $\lambda$ use the same encoding on ternary triples
with values $(3,3,4,0,0,0,0)$. Formula (2), or direct evaluation of
all 2187 matrices, gives $I=7564$, $J=23920$ and hence

$$
 k(G)=491\cdot45653851+1720\cdot45106953=100000000001.
$$

## 7. Reproduction

From the verification directory, choose an output directory outside
the checkout for the binaries and set `OUT` to its path. Run

```bash
g++ -std=c++20 -O3 -march=native rectangles.cpp -o "$OUT/rectangles"
g++ -std=c++20 -O3 -march=native field_cover.cpp -o "$OUT/field_cover"
python3 -u field.py "$OUT/rectangles"
python3 -u field_cover.py "$OUT/field_cover"
```

The first Python command verifies the five rectangles. The second checks
that (3) and (5) cover the stated interval assuming those rectangles.
Both checks are needed. An optional row index on the first command
selects a single rectangle. For example, append `3 --find 198000 200000`
to request the five vectors and the zero pattern for that pair.
Individual length arguments on the second command perform only the
indicated stages. The default checks the full union.

## 8. Individual constructions and checks

The [witness generator](verification/class_witness.py) works directly with
a target. At each length it iterates over rectangles and the possible
$r$ in the required residue. For a lower corner $(i,j)$ write
$D=(t-rA)/16$. Rearranging (4) gives the necessary bounds

$$
 \frac{r(i+j)-D}{C+8j}\le f\le
 \frac{r(i+j+a+b)-D}{C+8(j+b)} .
$$

Here $a,b$ are the widths. All denominators are positive. Restrict
also to $0<9 f<r$, $s\le a+1$, $r\le b+1$. The search inverts (3)
and uses the rectangle checker in witness mode. Finally it solves
the linear system of Section 1 to give $\lambda$ explicitly.

For instance, from the verification directory run

```bash
g++ -std=c++20 -O3 recount.cpp -o "$OUT/recount"
python3 class_witness.py --rectangles "$OUT/rectangles" \
  --recount "$OUT/recount" 100000000001 44999999999999999
python3 check_field.py "$OUT/rectangles" "$OUT/recount"
```

The JSON keys `c` and `d` give lists of seven-digit ternary vectors,
encoded as integers with the first entry least significant. The
`offsets` are seven ternary triples in the same convention. The
parameter `q` is the prime field size of the auxiliary action and
`f` is the order of its kernel complement. Any choice of an element
of order $3f$ in the multiplicative group gives the stated group.
The optional recount constructs each coefficient matrix by evaluating
on a basis, then enumerates every parameter vector and does Gaussian
elimination. The [additional checks](verification/check_field.py)
use ordinary conjugation in three matched groups, direct enumeration
of signs in (2), and literal ranks at both corners and extensions.
