# Cyclic normal subgroups suffice for every odd class count

**Stronger theorem for 20.51.** Every odd $t>3$ is the number of
conjugacy classes of a finite nonabelian group of odd order of the form

$$
             G=C_a\rtimes H,\quad a>1,\quad \gcd(a,|H|)=1,\quad
             H'\le Z(H),\quad (H')^3=1 .
$$

Here the last condition means that every element of $H'$ has cube one.
Each nonidentity element of the action image acts freely away from the
identity of $C_a$. In particular these groups are **supersolvable and
metabelian**. They can still be chosen with $|G|=O(t\log t)$.

To see the structural consequences, the subgroups of a cyclic group are
characteristic, giving a normal series of $G$ up to $C_a$ with prime
cyclic factors. The nilpotent quotient has such a series, which we can
lift. The action factors through an abelian group of automorphisms, so
$H'$ centralizes $C_a$. Thus $G'\le C_a\times H'$ is abelian. In fact
$G'=C_a\times H'$ since a nontrivial scalar minus the identity is
invertible.

## 1. The small and middle ranges

For $t\le10^{11}$ use [PRIMES.md](PRIMES.md), choosing the **largest**
prime divisor $p>3$ when it exists. With $d<p$ and $q=1+d(p-d)$ as
there, take $a=q$ and $H=C_d\times C_{t/p}$. This is coprime since
$q-p=(d-1)(p-d-1)>0$. If $t$ is a power of three, take $a=19$ and
$H=C_3\times C_{t/9}$.

In [FIELD.md](FIELD.md) and [SWEEP.md](SWEEP.md) all the auxiliary
orders $q$ are prime. The group obtained by matching the quotient
of $Q$ with that of $C_q\rtimes C_{3f}$ is also

$$
                    C_q\rtimes(Q\times C_f).
$$

Indeed $3\nmid f$ by $\gcd(f,r)=1$ and $3\mid r$. Use
$C_{3f}=C_3\times C_f$ and fix the first coordinate by the map from
$Q$. This identifies the complement, including the case $f=1$.
Here $q>3f$, and $Q$ is the class-two group of exponent three in
[SKEW.md](SKEW.md). This proves the stronger statement through $9^{20}$.

## 2. Restricting the scalar choices

Call $s>1$ split if all its prime divisors are $1\bmod3$. It admits a
free order-three scalar on the cyclic group $C_s$. For each $p^b\Vert s$
lift an order-three element modulo $p$ to an integer and raise it to
$p^{b-1}$. Its cube is 1 modulo $p^b$ by the binomial theorem and
it remains nontrivial modulo $p$. Combine these units by the Chinese
remainder theorem.

For odd $s=U^2+3V^2$ with $3\nmid U$, any prime $p\equiv2\bmod3$
dividing $s$ divides both $U$ and $V$. Otherwise $-3$ is a square
modulo the odd prime $p$ and $x^2+x+1$ has a root, giving an element
of order three. It therefore suffices that $U,V$ have no common
prime divisor $2\bmod3$.

Use the intervals of SKEW.md with exactly one endpoint change and more
lengths. At $L=13$ raise the lower bound for $C$ to 12800000000.
For $L=14,\dots,267$ use the same all-zero word and the interval
$[9N/2000,23N/50]$ where $N=9^L$. Keep $T,z_*,C=(t-z_*)/T$ and
$X=C-17C^2/T$ from that proof. Use $eT+z_*\equiv t\bmod16$, $e\le X$,
$s=e-8(f-1)$ and the following bounds.

| $C$ range | Bound $F$ for $f$ | Bound for $X-e$ |
|---|---:|---:|
| Up to 4450000 | 571 | 48 |
| 4450000 to 35000000 | 17 | 480 |
| 35000000 to 270000000 | 1 | 1200 |
| 270000000 to $16\cdot10^{10}$ | 1 | $240 X^{1/4}$ |
| $16\cdot10^{10}$ to $10^{14}$ | 1 | $520 X^{1/4}$ |
| Above $10^{14}$ | 1 | $20\sqrt X$ |

At a shared endpoint either method works. When $f=1$ take the cyclic
kernel of split order $s=e$. Otherwise use the prime $q=1+f(e+8-9f)$
and the construction in Section 1. We justify all six lines next.

### 2.1 The three bounded sieves

In the first line we can always use a prime $q$, including at $f=1$.
At every $e\equiv1\bmod6$ in $[479000,4450000]$, sieve the possibilities
$1\le f\le571$ coprime to six as in BANDS.md, Section 6, requiring
$\gcd(f,e+8)=1$ and $1008 f\le e+8$. Use no norm candidates. All
661833 integers are covered. The two congruences selecting $e$ give
step 48, and $X>479000+48$ since $T\ge9^7N$ and $C<N$.

For the next two lines mark the split integers $6i+1\le280000000$ by
removing multiples of every prime $p\equiv2\bmod3$ through the square
root of the bound, omitting 2. This suffices since the total multiplicity
of such prime factors of $6i+1$ is even. Ignore the initial entry 1
when using the marks. In each residue of $i$ modulo eight the checker
finds no run of 25 unmarked entries. The last 25 candidates at or
below $X$ therefore give the third line. For the second line add the
prime $q$ choices at $f=5,7,11,13,17$ on $3300001$ through $35999995$
as in BANDS.md, Section 3. No ten consecutive candidates in a residue
are then unmarked. In both applications $X/C\ge1-17/9^7$ keeps the
needed candidates inside the checked ranges.

### 2.2 The two fourth-root estimates

Use the allowed classes for $U\bmod24,V\bmod8$ in LARGE.md, Section 3
for the prescribed odd residue of $s$. Put $x=\sqrt X$ and for an
allowed $U\le x-1$ write $y=\sqrt{(X-U^2)/3}$. Choosing $V\le y$
in the required classes with $y-V\le D$ gives

$$
         X-s\le6D y\le D\sqrt{24(x-U)}\,X^{1/4}. \tag{1}
$$

For the fourth line $16000<x\le400000$. Count the distinct odd primes
$p\equiv2\bmod3$ dividing each $U\le400000$. Retain $U\ge15800$ with
at most one such prime. With none, take the largest allowed $V\le y$,
using $D=4$ for even $V$ and $D=6$ for odd $V$. With one prime, one of
the two largest allowed values avoids that prime, since their difference
is 2, 4 or 6. Use $D=8$, since successive pairs of gaps sum to eight.
For every required residue, the intervals

$$
 \left[U+1,\ U+\left\lfloor\frac{240^2}{24 D^2}\right\rfloor\right]
$$

cover the **real** interval $[16000,400000]$. The check scans allowed
$U$ in increasing order and compares the next left endpoint to the
current right endpoint, without allowing a gap of one. This proves
the fourth line by (1).

For the fifth line take the largest allowed $U\le x-1$, giving
$x-U<11$. There are at most five distinct odd primes $2\bmod3$
dividing $U$, since $5\cdot11\cdot17\cdot23\cdot29\cdot41>10^7$.
Look at the eight largest allowed values of $V$ below or equal to $y$.
They are all nonnegative, have the same parity, span at most 30 and
are within 32 of $y$. Each of the primes 5 and 11 divides at most
two of them, since they form four values in each of two residue classes
modulo eight. Each prime at least 17 divides at most one by the span
and parity. Thus at most seven choices are forbidden. Apply (1) with
$D=32$, noting $32\sqrt{24\cdot11}<520$.

### 2.3 The square-root estimate

For the final line choose the unique $V\in\{1,2,3,4\}$ in the allowed
classes from the residue table. Take $U$ largest allowed at most
$\sqrt{X-3V^2}$. Its gap from that endpoint is less than ten.
Thus $0\le X-s<20\sqrt X$, and $\gcd(U,V)=1$ by parity and $3\nmid U$.

## 3. Checking overlap and filling the target

In (3) of SKEW.md substitute for $D$ the bound in our table divided
by 16, replacing $X$ by $C$ in that bound. The left side is still
convex on each piece, using $C^{-1/2}$ in the final piece. Keep (4)
unchanged. Check both endpoints of every piece and the overlaps in
$t$. The routine `regions` in [supersolvable.py](verification/supersolvable.py)
does this in rational arithmetic and reaches $9^{562}$ in 264 intervals.
For the size estimate $s\ge0.99 C$, subtract $17C^2/T$, the gap in
the table and $8(F-1)$ from $C$. The relative errors are bounded by
$17/9^7$ plus their maxima at the left endpoint of each line,
giving less than $0.01$ in all six cases. The earlier argument for
selecting the first row and then the two digit integers applies verbatim.
This proves the claim to the new cutoff.

## 4. All larger targets

Use the matrix and notation in [LARGE.md](LARGE.md). Strengthen
its dimension condition (5) to

$$
           m+2E+3\le N<m+L,\qquad
           E=m-L,\quad N=\lfloor\log_9 t\rfloor .
$$

For binary coordinates only, take $b\ge9$, $2^{b-1}\le L<2^b$ and
$E=E_b=2(2^{\lfloor b/2\rfloor}+2^{\lceil b/2\rceil})+5$.
For each $L$ the exponents covered are $L+3E_b+3$ through $2L+E_b-1$.
Consecutive $L$ join since $2E_b+4\le2^{b-1}$, true at nine and
preserved by $E_{b+1}\le2E_b-5$. At $b=9$ the union is 562 through
1122. Between lengths $b$ and $b+1$ the ranges join since
$3E_{b+1}+5\le2^b$, again true at nine and preserved by the same
estimate. This gives every $N\ge562$.

Now $C\ge9^{2E+2}$, so for $X=C-32C^2/A$ the choice in Section 2.3
has the required residue and satisfies

$$
           20 A\sqrt C/16\le C\,9^L ,
$$

since $A\le3\cdot9^{L+E}$ and $\sqrt C\ge9^{E+1}$.
This replaces the fourth-root estimate in LARGE.md. We still have
$s>C/2$ and the same two bounded integers give the exact target.
The kernel can be cyclic since $s$ is split.

Finally, at $N\ge40000$ the smaller-order dimensions in LARGE.md,
Section 4.2, already satisfy the strengthened condition. In fact
$m\le9L/8$ and $m+2E+3\le11L/8+3\le5L/3\le N$.
That section gives the asserted order bound.

For $t\ge9^{25}$ the complement can always be the 3-group $Q$ acting
through $C_3$. In fact the largest upper endpoint in the finite
calculation restricted to $C\le35000000$ is below $9^{25}$.
Thereafter the construction always has $f=1$, and the infinite
construction has this property as well. This completes the proof.

Run `python3 verification/supersolvable.py` for the sieves, all
interval checks, and 6336 examples in the finite ranges.

The [separate check](verification/check_super.cpp) uses direct trial
division on the first range and generates all products of split primes
in the next two. For the real-axis estimate it checks the containment
of each unit interval in an allowed interval.

### Constructing the action

The witness generator supplies an actual unit
`scalar` modulo the cyclic kernel order, with indicated order
`scalar_order`. For the small-target groups let the first cyclic
factor of $H$ act by this unit. In the matrix groups with $f=1$
use the projection of $Q$ onto $C_3$. With $f>1$, take the exponent
of the scalar to be the unique class modulo $3f$ with the given
residues from $Q$ modulo three and from $C_f$ modulo $f$.

For a primitive pair $(U,V)$ one can take
$(UV^{-1}-1)/2$ modulo $U^2+3V^2$, which solves $x^2+x+1=0$.
This avoids factoring large kernel orders. For the bounded cases
the generator lifts units on the prime-power factors. In every case
it checks $x^d=1$ and $\gcd(x^{d/p}-1,a)=1$ for each prime $p\mid d$,
where $d$ is the scalar order. This implies that the order stays
$d$ modulo each prime dividing $a$, proving the required free action.

For explicit examples run the following in the verification directory.

```bash
python3 class_witness.py --supersolvable 12157665459056928801
python3 class_witness.py --supersolvable 100000000000000000000000001
```
