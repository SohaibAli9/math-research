# What coprimality forces in class two

A direct calculation with central characters gives a useful replacement
for the false assertion that $p\mid k(P)$ for all nontrivial $p$-groups.
For broader counting formulas see [O'Brien and Voll](https://arxiv.org/abs/1203.3050).
The following argument is self-contained and is separate from the
exclusion in [PROOF.md](PROOF.md).

**Proposition.** Let $P$ be a nontrivial finite group of odd prime-power
order and nilpotency class at most two. If $p\nmid k(P)$ then
$Z(P)=P'$ is elementary abelian of order $p^z$ and $P/Z(P)$ is
elementary abelian of order $p^{2m}$ with $1\le z\le m$. In particular

$$
 k(P)\ge p^{2m}+p^z-1>|P|^{2/3}.
$$

Thus every nontrivial odd-order group of class at most two with
$\gcd(|G|,k(G))=1$ also satisfies $k(G)>|G|^{2/3}$, by taking the
direct product of its Sylow subgroups.

**Proof.** Write $Z=Z(P)$ and $V=P/Z$. For a complex linear character
$\chi$ of $Z$ let $R_\chi$ be the radical of the alternating pairing
$(xZ,yZ)\mapsto\chi([x,y])$. The classes above $xZ$ are indexed by
$Z/[x,P]$, so their number equals the number of characters of $Z$
trivial on $[x,P]$. Summing in the other order gives

$$
                 k(P)=\sum_{\chi\in\widehat Z}|R_\chi|.
$$

In particular $|Z/P'|$ divides $k(P)$, since multiplying $\chi$ by a
character of $Z/P'$ preserves the pairing. Thus $Z=P'$. Modulo $p$,
only the characters with trivial radical count. Triviality of the
radical can be tested on the elements of order $p$ in $V$, because
a nontrivial subgroup of $V$ contains such an element. For those
elements $xZ$, $[x,y]^p=[x^p,y]=1$ for every $y$. The test therefore
uses only the restriction of $\chi$ to $Z[p]=\{z:z^p=1\}$. The
characters passing it occur in sets of size $|Z/Z[p]|$, by multiplying
with characters trivial on $Z[p]$. Since $p\nmid k(P)$, this forces
$Z=Z[p]$. Then $[x^p,y]=1$ for all $x,y$, so $V$ is elementary abelian.

Fix a primitive $p$-th root and identify $\widehat Z$ with the
$\mathbb F_p$-dual of $Z$. There is a nondegenerate pairing, so
$\dim V=2m$ is even. In fixed bases write $M(\xi)$ for the alternating
matrix of linear forms representing the pairing at $\xi\in\mathbb F_p^z$.
Each nonsingular alternating matrix has square determinant by a symplectic
basis. Therefore

$$
          k(P)\equiv\sum_{\xi\in\mathbb F_p^z}
                    \det M(\xi)^{(p-1)/2}\pmod p .
$$

The polynomial has degree $m(p-1)$. For a monomial to have nonzero
sum over all $\xi$, each variable must have a positive exponent
divisible by $p-1$, by summing powers over the field. Thus $m\ge z$.
The trivial character contributes $p^{2m}$ and each other character
contributes at least one, proving the bound. $\square$

The exponent $2/3$ is sharp. For the Heisenberg group over a field
of odd order $Q$ the order is $Q^3$, the center has $Q$ elements and
each noncentral class has $Q$ elements. Hence $k=Q^2+Q-1$ is prime
to $Q$. In particular $Q=3$ gives $|P|-k(P)=16$.
At the other extreme, a class-two construction with $z>m$ cannot
have a class number prime to $p$, irrespective of the coefficient
choices.

For a concrete example with $z>m$, take $V=\mathbb F_3^4$ and
$Z=\mathbb F_3^3$. Use the three coordinates
$x_1y_j-y_1x_j$, $j=2,3,4$, as the commutator, with the group
law of SKEW.md. The common radical is zero and every nonzero linear
combination has rank two. The count is $81+26\cdot9=315$.
Here $z=3$ and $m=2$.

For a nonabelian $p$-group of any class, $p^2-1$ divides its deficiency
since all irreducible degrees are powers of $p$. When the deficiency
is a power of two, oddness of $p$ therefore forces $p=3$. At the
excluded difference $2^{18}$ even this possibility fails, since
there is no power of three in $(262144,442368]$. This short observation
alone does not treat orders with several prime divisors.
