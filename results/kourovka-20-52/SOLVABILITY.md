# An alternative to the odd-order theorem at the excluded difference

The use of the odd-order theorem in [PROOF.md](PROOF.md) can be
avoided. It suffices to prove that a hypothetical group with
$|G|-k(G)=262144$ is solvable. All groups visited recursively can
then be taken solvable, since the argument visits only subgroups,
quotients and direct factors of such groups. The following proof uses
elementary character theory, transfer for abelian Sylow subgroups
and a small calculation in [solvability.py](verification/solvability.py).

Let $n=|G|$, $k=n-262144$. The proof of Section 1 of PROOF.md did not
require solvability for the bounds $262144<n\le442368$, $3\mid n$,
$\gcd(n,k)=1$, or for the lower bound $k/n$ on the commuting
probability of every section. Suppose $S$ is a nonabelian simple
composition factor of $G$. Set $r=|S|$, and let $q$ be the largest
prime divisor of $r$.

## 1. Two restrictions on $S$

**Class sizes.** By Burnside's class-size argument, no nonidentity
class of $S$ has prime-power size. Here are the details. Suppose the
class of $x\ne1$ has size $p^i$. The regular character vanishes at $x$.
Its decomposition gives a nontrivial irreducible character $\chi$ with
$\chi(x)\ne0$ and degree $b$ prime to $p$. Otherwise $-1/p$ would be
an algebraic integer, by removing the trivial character in the sum
and dividing by $p$. The class-sum argument of PROOF.md shows
$p^i\chi(x)/b$ is an algebraic integer. By coprimality so is
$\chi(x)/b$. All its conjugates have absolute value at most one as
averages of roots of unity. The nonzero norm is an integer, so these
absolute values all equal one. Equality in the triangle inequality
makes $x$ act by a scalar. The representation is faithful by simplicity,
contradicting $Z(S)=1$.

It follows that $r$ has at least three distinct prime divisors, by
using a nontrivial central element of a Sylow subgroup. Any nonidentity
class has size at least 15 by oddness. It has size at least $q$ also,
since the conjugation action on the class is faithful and its image
contains an element of order $q$. Thus for $c=\max(15,q)$ we have

$$
                k/n\le k(S)/r\le(r+c-1)/(rc). \tag{1}
$$

**Sylow counts.** Suppose $p^a\Vert r$ with $a\le2$. A Sylow subgroup
$P$ of order $p^a$ is abelian. Its normalizer must act nontrivially on
$P$. To see this suppose the normalizer centralizes it. Any two elements
$x,y\in P$ conjugate in $S$ are then equal. Indeed if $x^g=y$ then
$P^g,P$ are Sylow subgroups of $C_S(y)$ and one may adjust $g$ by an
element of that centralizer to normalize $P$.

Take right cosets $P t_i$. Write $t_i g=u_i(g)t_{\pi_g(i)}$ with
$u_i(g)\in P$. The product of the $u_i(g)$ defines a homomorphism
$S\to P$, since $P$ is abelian and the indices permute. For $g\in P$
each cycle of length $l$ contributes a conjugate of $g^l$ belonging
to $P$, hence contributes $g^l$. The homomorphism therefore restricts
to $g\mapsto g^{[S:P]}$ on $P$. This is an automorphism by coprimality,
contradicting simplicity.

Now $d=[S:N_S(P)]$ is at least $q$ by the faithful action on the Sylow
subgroups. The nontrivial action group $N_S(P)/C_S(P)$ has order
dividing $r/(p^a d)$. Its order also divides the prime-to-$p$ part
of $|\operatorname{GL}_a(p)|$ by the Frattini argument in PROOF.md.
Consequently

$$
 d\mid r/p^a,\qquad d\equiv1\bmod p,\qquad d\ge q,\qquad
 \gcd\left(\frac{r}{p^a d},\prod_{i=1}^a(p^i-1)\right)>1. \tag{2}
$$

## 2. Five pairs of orders

Test all odd $3\le r\le442368$ with at least three prime divisors.
For each exact prime power of exponent one or two require a divisor
$d$ satisfying (2). There are 101 remaining values of $r$. For each,
loop over odd multiples $n$ in the required range, requiring $3\mid n$
and (1). The only surviving pairs $(r,n/r)$ are

$$
 (4725,57),\quad (4725,59),\quad (7371,37),\quad
 (7425,37),\quad (14175,19).
$$

For the last four pairs write $p=n/r$, a prime not dividing $r$.
A composition series has just two factors. If $G$ has a normal
subgroup of order $p$, its simple quotient acts trivially on that
subgroup because the automorphism group is abelian. The normal Hall
subgroup then splits off as a direct factor, contradicting
$\gcd(n,k)=1$.

Otherwise $S$ is normal of index $p$. If the action of a complement
is trivial we have the same direct factor contradiction. In a
nontrivial action the fixed subgroup has order $u<r$ with $u\mid r$
and $u\equiv r\bmod p$. The four lists of possibilities are,
respectively, $\{5\},\varnothing,\{25,99\},\{1\}$. By the coprime
fixed-class formula (4) of PROOF.md we would have
$pk\le r+99(p^2-1)$, false in every case.

## 3. The pair $(4725,57)$

Here $n=269325=19\cdot14175$ and $k=7181$. The number of Sylow
19-subgroups divides 14175 and is 1 modulo 19, so is 1 or 14175.
In the latter case each is self-normalizing. Each element of order
19 has centralizer of order 19 and there are $18\cdot14175$ such
elements, giving 18 classes. The center is trivial because the
centralizers of generators of two distinct Sylow 19-subgroups have
trivial intersection. The other 14175 elements would give at most
$1+(14175-1)/3$ classes. This falls short of 7181 even after adding
the 18 classes.

Hence $G=C_{19}\rtimes H$, with $|H|=14175$. The composition factors
of $H$ have orders 4725 and 3. Its action on $C_{19}$ is nontrivial,
again by coprimality of $n,k$. Its cyclic image has order three by
the composition factors. The action kernel is simple of order 4725,
so has at most $1+(4725-1)/15$ classes. Formula (4) in PROOF.md
bounds $k(H)$ by three times this count. Formula (7) for the action
on $C_{19}$ now bounds $k$ by $9(1+(4725-1)/15)<7181$.

This eliminates all five pairs. Thus a counterexample to the exclusion
would be solvable, which is exactly the hypothesis needed for the
remaining steps of PROOF.md. Run `python3 verification/solvability.py`
for the finite checks.
