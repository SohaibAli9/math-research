# Every odd class number above three

**Proposed theorem for Kourovka 20.51.** For every odd integer $t>3$
there is a finite nonabelian group $G$ of odd order with exactly $t$
conjugacy classes. The groups can be chosen with $|G|=O(t\log t)$.

This is a computer-assisted existence proof. Its main finite computation
uses two small alternating forms, one obtained from multiplication in
the field of order 27. The proof checks intervals of attainable class
numbers, so there is no need to test groups individually up to the
large-target cutoff.

## The common counting argument

The following explains the role of the two integer coordinates in the
construction. For an alternating $2m$ by $2m$ matrix $\Omega(\xi)$ of
linear forms over $\mathbb F_3$, one dual parameter being $u$, put

$$
 A=\sum_\xi 3^{2m-\operatorname{rank}\Omega(\xi)},\qquad
 B=\sum_{\xi:\,u=0}3^{2m-\operatorname{rank}\Omega(\xi)}.
$$

By [SKEW.md, Section 1](SKEW.md), $A$ counts the classes of a group
whose commutator is given by the forms. An extra alternating block on
two coordinates, with upper right entry $u$, gives a nonabelian group
$Q$ with $A+8B$ classes and a map onto $C_3$ with kernel $K$ having
$3A$ classes. In the constructions using a square matrix $M$, take
$\Omega$ with off-diagonal blocks $M,-M^{\mathsf T}$ and zero diagonal
blocks. Each term in $A$ then equals $9^{\operatorname{nullity}M}$.

Let a second group map onto $C_3$, with kernel $Y$ having $s$ classes,
of which $f$ are fixed under the quotient. Take the subgroup $G$ of
the direct product on which the maps agree. It projects onto $Q$, so
is nonabelian. Its order is $|Q|\,|Y|$, always odd in our applications.
The prime-index identity (4) of [PROOF.md](PROOF.md) gives
$3(A+8B)=3A+8\cdot3B$, with $3B$ the fixed class count in $K$.
On $K\times Y$ the fixed class count is $3B f$, hence

$$
                 k(G)=s A+8f B .
$$

This argument also proves the formula directly when the action on
$K$ is not coprime. We use an abelian $Y$ with a free action outside
zero, or a Frobenius group as in [BANDS.md, Section 2](BANDS.md).
In the latter case the only extra data are an odd $f$ and a prime
$q\equiv1\bmod 3f$. Take the additive group of the prime field and
an order-$3f$ scalar, mapping the complement onto $C_3$.
The kernel has $s=f+(q-1)/f$ classes and the fixed count is $f$,
by applying the same prime-index identity.

In both settings the matrices give $A=A_0+16(I+J)$ and $B=B_0+16I$
with $I,J$ in entire integer intervals. Therefore, for $r=s+8f$,

$$
        k(G)=s A_0+8 f B_0+16(r I+s J).
$$

We arrange $\gcd(r,s)=1$. The bounded linear combination argument
in [FIELD.md, Section 5](FIELD.md) fills a consecutive interval of
integers inside the parentheses. It is important to allow more than
one possible pair of coefficients, since the group order determines
the class count modulo 16.

## Proof by ranges

* **$5\le t\le10^{11}$.** For every prime $p>3$ through this bound,
  [PRIMES.md](PRIMES.md) verifies that some odd prime $d<p$ has
  $q=1+d(p-d)$ prime. The scalar action gives a group of order $qd$
  with $d+(q-1)/d=p$ classes. Use this group times $C_{t/p}$ if
  $p\mid t$. If there is no such prime divisor then $t$ is a power
  of three at least nine. Use $(C_{19}\rtimes C_3)\times C_{t/9}$
  with a nontrivial scalar action.
* **$10^{11}\le t\le45\cdot10^{15}$.** [FIELD.md](FIELD.md)
  uses $4\le n\le9$ positions in an alternating matrix. The field
  of order 27 supplies a seven-dimensional alternating form with
  thirteen known radical lines. Its zero pattern controls the two
  integer coordinates. The rectangle computation verifies every
  required pair. A second computation uses those rectangles to cover
  all eight odd residues, with overlaps tested separately in each
  residue.
* **$45\cdot10^{15}\le t\le9^{20}$.** [SWEEP.md](SWEEP.md)
  gives two overlapping intervals from the alternating matrix
  of [SKEW.md](SKEW.md). It checks all required offsets from the
  nearest coefficient in each residue. This uses the same bounded
  linear combination argument.
* **$9^{20}\le t\le9^{144}$.** [SKEW.md](SKEW.md) covers 64
  overlapping intervals with the same matrix at larger lengths.
  The two integer coordinates are encoded in base nine by the digit
  calculation of [CHAIN.md](CHAIN.md). The coefficient estimates use
  [BANDS.md](BANDS.md) and [LARGE.md](LARGE.md).
* **$t\ge9^{144}$.** [LARGE.md](LARGE.md) replaces the finite
  lists by a construction using interpolation over the three-element
  field and an elementary estimate for gaps between Eisenstein norms.
  Its bound $O(t\log t)$ persists upon adding finitely many smaller
  targets.

These ranges cover every odd integer strictly greater than three.
The finite checks, including controls on individual constructed
groups, are documented in [AUDIT.md](AUDIT.md).
