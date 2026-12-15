# Cyclic covers of the three larger F graphs

**Theorem.** Every connected regular cover of $F_1,F_2$ or $F_3$
whose covering group has a nontrivial abelian quotient admits
a 2-homogeneous four-colouring. The same holds for any further
cover. In particular this rules out every connected nontrivial
cyclic cover of those three exceptions as a counterexample.

We use the equal-pair and two-port conventions of [PROOF.md](PROOF.md).
By [CYCLIC.md](CYCLIC.md) we may reduce the covering group to
the cyclic group of prime order p. In the proof below the
explicit finite tests are reproduced by

```bash
python3 -O verification/prism_lifts.py
```

## 1. A two-port problem

Recall that P consists of a triangle a,b,c with edges ax, by,
cz, xz, yz. Its ports x,y have one additional neighbour each.
In a cover of P, set all edge shifts to zero on the spanning
tree with edges ac, bc, ax, by, cz. Use shifts $X,Y,Z$ on
xz, yz, ab respectively, from the first end named to the
second. For example $x_i$ meets $z_{i+X}$.

**Lemma.** If the three shifts are not all zero, one may put
colour 0 at **every exterior neighbour**, use only 1,2 on
the port fibres and give all vertices in the lifted P two
neighbour colours in a proper four-colouring. All shifts here
are taken in the prime field. With zero shifts this assertion
is false even with an arbitrary palette.

To see the consequence first, suppose at least one of the
prism pieces in the lift of $F_r$ has nonzero internal shifts
in the tree convention. Use that piece in place of edge 01,
renaming the base triangle as necessary. Colour the four
original fibres of $K_4$ constantly by $0,0,1,2$ in order.
Apply the lemma on the chosen piece. Every other piece has
distinct constant exterior colours. Give the two ports the
two exterior colours in reverse order. A solution for this
prescription on P follows by closing it to a prism, colouring
the triangles by cyclically shifted permutations of three
colours and permuting the palette. Pull it up to that piece,
whatever its shifts. The original vertices 0 and 1 already
see colours 1 and 2, and the added port colours are among
these. At vertices 2 and 3 the two zeros and the other
nonzero label give the required pair.

If every piece has zero internal shifts after changing its
origins, each is a disjoint union of p copies of P. Replacing
each copy by the link between its exterior vertices gives a
connected prime cyclic cover of $K_4$. Connectivity follows
by replacing passages through copies by links, and the net
shift on a replaced edge is the sum of the two attachment
shifts along that passage. Use CYCLIC.md and replace the links
again by P with the reversed port prescription. This proves
the theorem given the lemma.

## 2. Three distinct residues

Suppose first that $0,X,Y$ are distinct. Seek binary labels
$q_i\in\{1,2\}$ with $q_i,q_{i-X},q_{i-Y}$ nonconstant at
every i. If these exist use

$$
 a_i=0,\qquad b_i=z_i=3,\qquad c_i=x_i=y_i=q_i .
$$

At $a_i,b_i$ the two equal labels are $q_i$, at $c_i,x_i,y_i$
the neighbour set is $\{0,3\}$, and the condition at $z_i$
is exactly the binary test. This works independently of Z.

The binary incidence graph between the indices of the rows
and the variables is simple, connected, cubic and bipartite.
Every subset of either part of size r from 1 to $p-2$ has
at least $r+2$ neighbours. Indeed its union with a translate
by a nonzero step increases size by at least one. If it
increases by exactly one, it is an interval of r consecutive
points in that step, by counting runs in the cyclic order.
The union then has length $r+1<p$ in that order. The only
translates of that interval contained in the union are the
original and the one-step translate. The other nonzero step
is distinct and so adds a further point.

This surplus excludes cuts of size one or two and all
nontrivial three-edge cuts. To check this, at a shore the
difference between the numbers of outgoing edges from the
two parts is three times the difference in part sizes there.
A two-edge cut would give equal part sizes and one outgoing
edge of each kind. Either shore of size at least four then
contradicts the surplus on the smaller shore. A two-vertex
shore cannot occur by simplicity. A three-edge cut has all
three ends on that shore in the larger part. If both shores
have at least two vertices, take the smaller part on that
shore. It is nonempty, of size at most $p-2$, and has all its
neighbours in the larger part there. This again contradicts
the surplus.

The graph is therefore 3-connected by the cubic argument in
[BIPARTITE.md](BIPARTITE.md). If the binary test fails, all
perfect matchings have the same sign by Section 1 of that
file. By McCuaig's theorem in the form recalled in
[Hao, Liu and Romaniello, Section 3.1](https://arxiv.org/pdf/2611.16649#page=3),
a 3-connected det-extremal cubic bipartite graph is obtained
from Heawood graphs by vertex sums. A last sum would produce
a nontrivial three-edge cut. Only the Heawood graph itself
is possible, so $p=7$. For this prime normalize $X=1$ by
scaling the sheet indices. All 35 choices of Y outside
$\{0,1\}$ and arbitrary Z have direct witnesses in Section 5.

## 3. Equal shifts X and Y

We give words in the order a,b,c,x,y,z. As in CYCLIC.md a word
of length m on a fibre gives the colour at index
$\lfloor mi/p\rfloor$ of that word, starting at index zero.

For $X=Y$ use the words

```text
231 231 323 112 112 000
```

whenever the representatives satisfy $0\le X/p\le1/3$ and
$1/3\le Z/p\le2/3$. Indeed the allowed integer cell shifts
are 0 or 1 for X and Y together, and 1 or 2 for Z. The
checker tests all four combinations. At z the two negative
shifts for X and Y always round together.

If $Z\ne0$, its nonzero multiples in the interval
$[p/3,2p/3]$ form a nonempty set of consecutive residues B.
If the test fails for every scaling, the multiplier $X/Z$
maps B into B, since we can also negate all the shifts.
This multiplier is nonzero and preserves B. It must be
$1$ or $-1$. Indeed for $p\le3$ this is automatic. Otherwise
$2\le |B|\le p-2$ and the translates of B intersecting it
in exactly $|B|-1$ points are the translates by $1,-1$.
This follows by counting overlaps of two cyclic intervals,
or by replacing B by its complement if longer than half the
circle. Apply the multiplier to the unit translate.

Thus after scaling we need only $(X,Y,Z)=(1,1,b)$ with
$b=-1,0,1$, including the case $Z=0$. All three have
length-two and length-three strips as verified in Section 5.

## 4. Just one nonzero shift among X and Y

By reflecting P assume $Y=0,X\ne0$. Reflection can negate Z,
which is allowed to be arbitrary. Move shift X onto ax by
changing the origin at x. This preserves the constant exterior
request. The following six-cell words work when $u=X/p$ and
$v=Z/p$ satisfy

$$
 1/6\le u\le1/3,\quad 1/2\le v\le2/3,\quad v-u\ge1/3 .
 \tag{1}
$$

```text
200133 320013 033301 111222 111221 302110
```

At a the two moving neighbours have cell shifts in $[1,2]$
and $[3,4]$. The fractional shift above 3 on ab is at least
the shift above 1 on ax. The only pairs needed are
$(1,3),(1,4),(2,4)$, checked directly. Every other vertex
has at most one moving neighbour. The three pairs include
both possibilities for each such reverse incidence.

For $p\ge512$ apply the polynomial argument of Section 3
of CYCLIC.md with two coordinates, centre $(5,15)/24$,
constant 68 in place of 267 and the following kernel weights.

```text
9 17 25 32 38 43 47 49 50 49 47 43 38 32 25 17 9
```

The mean is $R_0(68R_0-4000(R_0-R_1))=159392R_0>0$.
Since $2-2\cos(\pi/12)=2-\sqrt{2+\sqrt3}>68/1000$,
positivity requires both coordinates within $1/24$ of the
centre. That box is contained in (1). Failure on all multiples
therefore forces a nonzero frequency of height at most 17
annihilating $(X,Z)$ modulo p. Take a perpendicular vector,
divide by its gcd and negate if needed. The shifts thus lie
on one of the directions $(a,b)$ with $1\le a\le17$,
$|b|\le17$ and $\gcd(a,b)=1$.

For 367 of these directions the checker finds a grid point
$j/1024$ such that the whole interval of radius $1/1024$
about it satisfies (1) after multiplication by the direction
and reduction modulo one. The margin for the third inequality
uses $|b-a|/1024$. Each such interval contains a multiple
of $1/p$ for every $p\ge512$. The other 16 directions have
the strips below.

## 5. Strips and finite witnesses

The [strip file](verification/prism-strips.txt) gives rows
$t,a,b,m,U,V$ for shifts $(a,ta,b)$. Each block of six digits
is now a single sheet in vertex order a,b,c,x,y,z. U and V
are words of m and $m+1$ sheets. Each shift has absolute value
at most m. The checker verifies all eight concatenations of
three words, with cyclic boundary, for each row. This suffices
for any cyclic string of these words, since the star of every
vertex in a middle word uses just that word and the preceding
and following ones. This includes repeated words.

Every length at least $m(m-1)$ is a nonnegative combination
of m and $m+1$, by division with remainder by m. All m are
at most five, and the three rows for $t=1$ have $m=2$.
This proves all the claims about strips.

For primes below 512 and $Y=0,X\ne0$ normalize $X=1$ and
try all Z. Of 22,548 slopes, 20,905 pass (1) after scaling,
and 1,479 further slopes are covered by strips. The final
164 and the 35 cases from Section 2 have
[explicit witnesses](verification/prism-witnesses.txt) in
sheet order. The [checker](verification/prism_lifts.py)
verifies all internal edges and all neighbourhoods with
the specified external colours and port lists. It also checks
the coverage of the finite lists. This completes the lemma.
