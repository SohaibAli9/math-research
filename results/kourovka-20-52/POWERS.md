# Explicit power-of-two witnesses for 20.52

**Theorem.** For an integer $j\ge0$, an odd-order nonabelian group with
$|G|-k(G)=16\cdot2^j$ exists **if and only if $j\ne14$**.
The exclusion and the positive range from 0 through 13 are proved in
[PROOF.md](PROOF.md). For $m=2^jd$ with $d$ odd, a direct product with
$C_d$ therefore suffices whenever $j\ne14$. The only possible further
exceptions are at valuation 14. See [LOW.md](LOW.md) for a finite
initial range including that valuation.

Here is the coverage argument. The two infinite families below cover
all odd $j$ and all $j\ge627$. For the even exponents, the witnesses in
[extensions.json](verification/extensions.json), the direct product
at 264 and [seven signed matrices](verification/chain_powers.txt) cover
every even $j$ from 16 through 278. The [matrix table](verification/powers.txt)
covers 280 through 626. This is a finite list of 306 even exponents.
[all_powers.py](verification/all_powers.py) checks this union explicitly.

In particular both exponents 34 and 64 occur. See
[Matching cyclic quotients](#matching-cyclic-quotients) below.

## Infinite cases

* For odd $j$, the kernel size $1+3\cdot2^{j+1}$ equals the norm
  $1+3(2^{(j+1)/2})^2$. The Eisenstein quotient construction from
  [LARGE.md, Section 1](LARGE.md#1-groups-and-two-integer-weights)
  gives a free action of $C_3$ off zero. Section 7.1 of
  [PROOF.md](PROOF.md) gives the claimed difference. This case is prior
  work, including [Palomar 2026-11-27-000085](https://data.palomar-registry.org/entries/PALOMAR-2026-11-27-000085-v1.json).
* For $j\ge627$, [LARGE.md, Section 6](LARGE.md#6-consequence-for-2052-only-finitely-many-missing-multipliers)
  applies with $\Delta=2^{j+4}$. It also covers all sufficiently large
  multiples of 16, irrespective of their valuation. The shorter argument
  in [CHAIN.md](CHAIN.md) already applies for $j\ge475$, since
  $2^{478}<9^{151}<2^{479}$. The further refinement of
  [SKEW.md](SKEW.md) applies for $j\ge377$, since
  $2^{380}<9^{120}<2^{381}$.

## Finite certificates

Even exponents from 280 through 626 use the same matrix construction as in
[LARGE.md](LARGE.md), choosing the dimensions and kernel norm separately
for each input. Neither the size hypotheses used for the uniform cutoff
nor the estimates for norm gaps are needed. All that matters is the
exact identity (2) there and room for the two base-nine integers.

[The data](verification/powers.txt) have eight space-separated fields.

| Field | Meaning |
|:---|:---|
| `j` | The required exponent of two in the multiplier |
| `left`, `right` | Ordered lists of weights in the two monomial trees. Positive $w$ gives a binary coordinate of weight $w$, negative $-w$ a ternary one of weight $w$ |
| `padding` | Number of extra diagonal entries equal to the homogenizing variable $y$ |
| `left_parents`, `right_parents` | Optional choices of monomial parents, or a single hyphen for the choice in LARGE.md |
| `U`, `V` | The kernel order is $s=U^2+3V^2$ |

Order monomials by lexicographically increasing tuples of exponents,
including $u$ on the left and $v$ on the right as a last binary
coordinate. For each nonconstant monomial the corresponding digit in the
parent list is the zero-based index of a variable of positive exponent.
Divide by that variable and use it as edge weight. This gives the same
path monomial by induction on total degree. The rank calculation at $y=0$
requires a binary-only leaf in each tree. The verifier checks this
explicitly, along with the validity of all parent choices. It also checks
that the assignment of grid vectors to all diagonal nullities is injective
and achieves the specified nullities. Thus reordered and repeated weights
are harmless.

Write $m_0$ for the matrix size, $n$ for the number of input coordinates,
$A,B$ for the two baseline class sums and $L$ for the largest diagonal
nullity on the grid. Compute

$$
 T=9\cdot3^{2m_0+n}-A,\qquad
 D=\frac{sT-8B-2^{j+4}}{16},\qquad M=9^{L+1}.
$$

Check $s>1$, $\gcd(s,6)=1$ and integrality of $D$. Solve
$D=(s+8)i+s k$ first with $i$ the least nonnegative solution of
$8i\equiv D\bmod s$. If $k\ge M$, add a multiple of $s$ to $i$ and
subtract the same multiple of $s+8$ from $k$ until $k<M$.
The verifier checks $0\le i,k<M$ and the final difference. This supplies
the required polynomial table and an actual group. No factorization
or primality claim about the kernel order is required.

## Replay

For the combined finite check run the first command. For full rank
enumeration also run the remaining commands with `OUT` set to an external
writable directory.

```bash
python3 verification/all_powers.py
g++ -std=c++20 -O3 verification/recount.cpp -o "$OUT/recount"
python3 verification/powers.py "$OUT/recount"
```

The second check builds each coefficient matrix by interpolation and
enumerates every input using Gaussian elimination over $\mathbb F_3$.
It counts $K_0,K_1$ directly for the programmed matrix and compares
the resulting group deficiency with $2^{j+4}$. This check does not use
the baseline formulas to evaluate the final class number.

## How the witnesses were found

Given a shape, search only norms in the interval forced by
$0\le i,k<M$,

$$
 \frac{2^{j+4}+8B}{T}\ \le s\le\
 \frac{2^{j+4}+8B+128(M-1)}{T-32(M-1)}
$$

when the last denominator is positive. Permutations of weights and
choices of parents alter the ranks in the zero slice. Their effect on
the nonzero slices is accounted for by interpolation. Varying these
choices changes the interval and the congruence without changing the
size of the matrix. The exploratory search tried individual factors
and norm representations. The table stores the resulting integers
$U,V$ so the proof can be replayed independently of the search.

## Smaller exponents using cyclic images

[extensions.json](verification/extensions.json) gives additional witnesses
below the matrix table. The construction uses the split-action families
of [Ferudun](https://eulersolve.org/papers/kou-20-52/). His supplementary
group data suggested values to test. No search program or unverified group
count from those data is needed for replay. Every entry contains either
an explicit construction below or defining data of the small group.

Each row in `witnesses` specifies the exponent $j$, the type, a profile
of a group $H$ and one or two norm pairs. An empty profile means the
trivial group. A pair $(U,V)$ specifies a kernel $Y$ of order
$x=U^2+3V^2$, with $\gcd(x,6)=1$. Use the Eisenstein quotient of
[LARGE.md](LARGE.md#1-groups-and-two-integer-weights) with its order-three
action. Write $h=|H|$, $w=k(H)$.

* **F** gives $H\times(Y\rtimes C_3)$. The order is $3hx$ and the
  class count is $w(x+8)/3$.
* **I** gives a direct product with the fixed-point construction in
  [PROOF.md, Section 7.1](PROOF.md). For $y=3^b x$ the order and class
  count are $9hy$ and $w(y+8)$. The verifier recovers $y$ as
  $(2^{j+4}+8w)/(9h-w)$ and checks the quotient $y/x$ is a power of three.
* **A** gives a semidirect product with $H$ acting on one or two such
  kernels, via one or two surjections to $C_3$. A profile $(h,w,a)$
  records $a$ classes in the first kernel of a surjection. A profile
  $(h,w,a,b,c)$ gives the two kernel counts and the count in their
  intersection of index nine. For module orders $x,y$ the order and
  class count are

$$
 hxy,\qquad
 w+(x-1)a/3+(y-1)b/3+(x-1)(y-1)c/9 .
$$

  Omit $y$ and its terms for a single module. This calculation needs
  no coprimality with $h$. For a commuting pair $u,v$ in $H$, the
  commuting condition in an abelian coordinate is
  $(1-v)X=(1-u)Y$. There are $x^2$ choices if both elements lie in
  its action kernel and $x$ otherwise since at least one map is
  invertible. Multiply the counts for all coordinates and sum over
  commuting pairs. This proves the formula even when a prime divides
  both $h$ and the module order.

### Checking the finite groups without a database

Each record in `profiles` stores the claimed profile, a GAP Small Groups
index for provenance, relative orders of generators, power relations,
conjugation relations and quotient vectors. [extensions.py](verification/extensions.py)
does not read the group named by the index. It reconstructs the group
inside out, using the following elementary test.

Suppose the later generators already give a group $N$ with an ordered
normal form. A new generator $x$ has relative order $p$ and relations
$x^p=a\in N$ and $x^{-1}g x=\alpha(g)$ for each old generator. The
entries on the right are exponent vectors in the old normal form.
Extend the proposed $\alpha$ to all words in normal form. Check it is
bijective, fixes the identity, and respects right multiplication by
every generator at every element. Since the generators reach the entire
group, this proves it is an automorphism. Check $\alpha(a)=a$ and
$\alpha^p(g)=a^{-1}g a$ for all $g\in N$.

In the split extension of $N$ by an infinite cyclic generator acting by
this conjugation, $x^pa^{-1}$ is now central. Its cyclic subgroup meets
$N$ trivially by projection to the infinite cyclic quotient. Factoring
by that subgroup gives exactly the normal forms $x^i g$ with
$0\le i<p$, and multiplication

$$
 (x^i g)(x^j h)=x^{(i+j)\bmod p}\,
 a^{\lfloor(i+j)/p\rfloor}\alpha^j(g)h.
$$

This proves correctness of the recursive Cayley table, including cases
where the extension is nonsplit. The program evaluates each quotient
vector on every normal form modulo three and again checks every
generator edge. It tests surjectivity and intersection index directly,
then counts commuting pairs in the full group and each required subgroup.
All norm and deficiency checks use integers. Run
`python3 verification/extensions.py`.

## Matching cyclic quotients

The entries in `fibers` use a further construction. For $r=1,2$ let
$\phi_r:H\to C_3$ be the two maps from a profile $(h,w,a,b,c)$.
Let $\psi_r:L_r\to C_3$ be arbitrary surjections with kernels $V_r$
of orders $n_r$, class counts $t_r$ and quotient-fixed class counts $f_r$.
Use the fiber product

$$
 \{(h_0,l_1,l_2)\in H\times L_1\times L_2:
   \phi_1(h_0)=\psi_1(l_1),\ \phi_2(h_0)=\psi_2(l_2)\}.
$$

It has order $h n_1 n_2$. With $z_r=(t_r-f_r)/3$ its class number is

$$
 f_1 f_2 w+z_1 f_2 a + z_2 f_1 b + z_1 z_2 c.
 \tag{1}
$$

To see this, fix a commuting pair in $H$. For each $r$ its two
prescribed images have $n_rt_r$ commuting lifts if both are zero,
and $n_rf_r$ otherwise by the proof of (3) in [PROOF.md](PROOF.md).
Multiply these two factors, sum over all commuting pairs in $H$ and
divide by the group order. The intersection term has denominator nine
because the two maps are independent. This proves (1), including for
nonsplit extensions with nonabelian kernels.

In a descriptor `["G",l,k,t]` the group $L_r$ and its quotient are
given by the profile $(l,k,t)$ already checked. Use $n_r=l/3$ and
$f_r=(3k-t)/8$. A descriptor `["Y",U,V,d]` uses the abelian kernel
of order $3^d(U^2+3V^2)$, with the scalar action as above and the
additional Eisenstein factor modulo $(1-\omega)^d$ when $d>0$.
Here $f_r$ is 1 for $d=0$ and 3 otherwise, and $t_r=n_r$.
We allow norm one. The verifier also records the distribution of
commuting pairs by their two quotient values in each explicitly built
group. It sums the numbers of compatible lifts over all 81 pairs of
two-digit images, checking (1) separately.

### The two exponents 34 and 64

Both cases use $h=2187$. The first factor is always an abelian kernel
with a free action off zero. The second has $n_2=81$, $f_2=3$.

| $j$ | $(w,a,b,c)$ | First norm pair | $t_2$ | Second factor |
|---:|:---|:---|---:|:---|
| 34 | $(123,121,41,51)$ | $(1202,191)$ | 33 | Profile $(243,19,33)$ |
| 64 | $(75,73,121,51)$ | $(9484628,22956613)$ | 81 | Eisenstein factor at $d=4$ |

First match the second quotient. The resulting group has order
$177147=3^{11}$ and a map onto $C_3$ induced by $\phi_1$.
Its class number and that of the new kernel are
$(w f_2+b z_2,\,a f_2+c z_2)$. These pairs are $(779,873)$ and
$(3371,1545)$, respectively. Using the first norm factor now gives

| $j$ | Order | Classes | Difference |
|---:|---:|---:|---:|
| 34 | 275330193309 | 452286365 | $2^{38}$ |
| 64 | 296008458030293579577 | 860552850940753721 | $2^{68}$ |

This is why the failure of both index-three abelian-kernel tests in
[PROOF.md](PROOF.md) is insufficient to exclude either exponent.
The auxiliary groups here are certified by the defining relations
in [extensions.json](verification/extensions.json).

### Three quotient conditions and one direct product

The rows in `triples` give $(j,\text{profile},\epsilon,\text{descriptors},\text{extra})$.
Use three surjections of the base group, namely $\phi_1,\phi_2$ and
$\phi_1+\epsilon\phi_2$ with addition in $C_3$. A value of zero
for $\epsilon$ is allowed. Form the fiber product with the three supplied
factors as above. For each of the 81 pairs of quotient images multiply
the number of commuting pairs in that cell of the base group by the
three lift counts. For factor $r$ the count is $n_rt_r$ when both
images vanish and $n_rf_r$ otherwise. Summing and dividing by the order
$h\prod n_r$ gives the class number. This method allows coincident maps.
When `extra` is nonempty, use the direct product with the Frobenius group
of order $3(U^2+3V^2)$ given by that pair.

For $j=264$ take the direct product of two Frobenius groups with
complements of order five and prime kernel orders 11 and 18457607281,
and a Frobenius group with complement of order three and the norm pair

```text
U = 3476653087075249489525095178031416
V = 2521707656026467229823197643999297
```

The function `product_264` checks both primes by trial division and
checks the deficiency $2^{268}$ by multiplying orders and class numbers.

The profiles were located with GAP and its Small Groups library. The
search also used [Ferudun's supplementary data](https://eulersolve.org/papers/kou-20-52/source.zip)
for candidate invariants, credited to Alper Ferudun under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The data here
use independently exported relations, explicit quotient vectors and
norm coordinates. For the early range we rechecked positive cases,
sometimes with different groups. For the search, a proposed pair or
triple of kernel class counts was treated as provisional until a
single group with the required quotient maps was constructed.

The independent program [check_fibers.py](verification/check_fibers.py)
also checks the two largest gaps in the earlier range, exponents 34
and 64. It builds the matched subgroups element by element, checks
closure by generating all elements, and counts the actual conjugacy
orbits for both sizes $3^{11}$ and $3^{10}$, without using (1).

## Seven certificates from signed matrix rows

The last finite list is
[chain_powers.txt](verification/chain_powers.txt). It records
$(j,L,\text{word},U,V,i,j_{\text{digit}})$ for each of the seven exponents
184, 220, 230, 234, 244, 270, 274. The two integers in the last columns
supply the table in [CHAIN.md](CHAIN.md). We explain the effect of the
word, whose length is $L$. This calculation does not use any asymptotic
size bound on the target.

In the notation of CHAIN.md, number the $n=L+1$ top rows from 1.
For each $r=2,\ldots,n$ take a vector $d_r$ of nine signs. Its entries
are 1 except at positions 2 and 3, numbered from 0, where the low and high
bits of the corresponding word digit independently change the sign.
In the top right block replace the row $x_{r-1}\mathbf{1}^{\mathsf T}$
by $x_{r-1}d_r$. Multiply row $r$ of the coefficient table $c$ entrywise
by $d_r$ as well.

At an ordinary ray and for a nonzero tail the coefficients in (1) of
CHAIN.md are now multiplied by signs. Every factor in its equation (2)
is unchanged. For a nonzero followed by zero the projected row in the
one missing column is still nonzero. On the exceptional ray columns
0, 1, 8 of all $d_r$ agree, so the same rank calculation works.
At $y=0$ the guard in column 8 still applies to every nonzero tail.

The only change is at $y=0$ when at least one nonzero entry is
followed by zero. For $x$ with $z$ zeros let $J$ be the set of indices $r$
such that $x_{r-1}\ne0$ and $x_r=0$. The surviving extra top rows span
the directions $d_r$ for $r\in J$. If their rank is $k$, the weight is
$9^{z+8-k}$. Each three distinct directions are independent, as one
can check in columns 0, 2 and 3. Thus $k$ is the smaller of three and
the number of distinct word digits on $J$.

Let $E_k$ be the sum of $9^z$ for rank $k$, including multiplicity of
sign choices for $x$. To count the cases in which all digits on $J$ lie
in a set $S$, cut the string of $n$ positions before every $r$ whose
word digit lies in $S$. On each remaining segment zeros must precede
all nonzeros. A segment of length $b$ therefore contributes

$$
 \sum_{i=0}^b9^i 2^{b-i}=(9^{b+1}-2^{b+1})/7.
$$

Multiply over the segments. The empty set gives $E_0$. Summing the
single-digit sets gives $4E_0+E_1$. Summing the two-digit sets gives
$6E_0+3E_1+E_2$. Finally $\sum E_k=11^n$. Both class sums $A,B$ in
CHAIN.md change by exactly

$$
 (9^6-9^7) E_2+(9^5-9^7) E_3 .
$$

[check_chain_powers.py](verification/check_chain_powers.py) checks this
calculation independently by retaining the last zero or nonzero state
and a mask of the digits seen at descents. It also checks the actual
matrices on smaller examples. The group order stays fixed, so the two
corrected class sums give the exact deficiency for each entry.
