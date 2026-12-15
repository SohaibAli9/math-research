# Cyclic covers of the complete graph on four vertices

**Theorem.** Every connected nontrivial cyclic cover of $K_4$ has a
2-homogeneous four-colouring. The same holds for any connected
regular cover whose group of covering transformations has a
nontrivial abelian quotient. This includes every nontrivial
connected regular cover with solvable covering group.

Here a cover is bijective on open neighbourhoods. A regular cover
has a group acting freely and transitively on each fibre and
preserving the projection. The conclusion also holds for any
further cover of a graph covered by the theorem. It does not
assert that the colouring descends to $K_4$, which is impossible
with every palette. The conclusion here holds for all connected choices of the
modular shifts. [FALL-LIFTS.md](FALL-LIFTS.md) gives a separate
probability statement.

The proof uses a finite computation with integers and rational
numbers. It is included in the short verification suite and
can also be run separately.

```bash
python3 -O verification/cyclic.py
```

## 1. Three shifts

Choose a reference vertex in each fibre of a regular cover.
Identify each fibre with the covering group by its action on
that vertex. Traversing an oriented base edge multiplies the
group element on the right by a fixed group element, since
transport commutes with the action. Reversing the edge inverts
that element. Any nontrivial finite abelian quotient admits
a further quotient cyclic of prime order p, by taking a
maximal proper subgroup. A nontrivial solvable group has a
nontrivial abelianization. Reduce the edge multipliers in this
prime quotient. This gives another connected cover since the
original connected graph projects onto it. A solution on it
pulls back. Thus we need only prime cyclic groups.

Write an oriented edge shift as $w_{ij}=-w_{ji}$ modulo p.
It joins $(i,t)$ to $(j,t+w_{ij})$. Changing the origins of
the four fibres lets us set all shifts on any spanning tree
to zero. On the consistently oriented faces

$$
 012,\quad 023,\quad 031,\quad 132
$$

take the sum of shifts around each face. These four values
sum to zero and do not depend on the origins. They determine
the shifts up to choice of origins. Indeed, setting the three
edges at 0 to shift zero leaves the shifts on $12,23,31$
equal to the first three face sums. Call these three shifts
$x,y,z$. The four-vector is nonzero, since otherwise the
cover is a disjoint union of p copies. Conversely every
nonzero such vector gives a connected cover since the shifts
generate the group.

Permuting base vertices permutes faces, reversing all face
orientations together for odd permutations. A nonzero scalar
multiple of the vector is obtained by relabelling t in every
fibre. Thus we can **permute all four entries arbitrarily and
scale them simultaneously**. We use coordinates on the circle
$\mathbb R/\mathbb Z$ by dividing residues by p.

## 2. Three boxes of shifts

Let the colour in fibre i at phase t be the entry at
$\lfloor mt\rfloor\bmod m$ of its word of length m.
The following boxes give solutions for every phase and all
real shifts in the stated intervals. Entries in the four-word
column are ordered by fibre, starting at 0.

| m | Intervals for $mx,my,mz$ in cell units | Four words |
|---:|---|---|
| 6 | $[3,4],[0,1],[0,1]$ | `012012 100221 100221 221100` |
| 8 | $[4,5],[4,5],[3,4]$ | `02312013 10033221 11003322 21100332` |
| 14 | $[7,8],[7,8],[7,8]$ | `00013222210230 11200000331111 11120333003122 22222033333311` |

Here x,y,z are now measured on the unit circle. Each cell
at a vertex has at most two possible offsets at an adjacent
fibre, the two integer endpoints for that edge. The test
`templates` of [cyclic.py](verification/cyclic.py) uses the
three independent endpoint choices in all eight combinations
for each box, with the opposite signs for reverse incidences.
The 896 local stars pass. This proves validity also at all
intermediate phases.

Thus any of the following tests on some nonzero scalar
multiple of the four face sums suffices.

* At least two entries in $[0,1/6]$ and one in $[1/2,2/3]$.
* Three entries in $[3/8,5/8]$, of which one is at most
  $1/2$ and a different one is at least $1/2$.
* Three entries in $[3/7,4/7]$.

For the second test, the three shifts can be permuted and
simultaneously negated to put two in the upper half of the
interval and one in the lower half. If three on the last test
are on both sides of $1/2$, use the second test. Otherwise
negate if necessary to use the 14-cell box.

## 3. Finding a short relation

For the rest of the infinite argument take $p>361$. We
explain why failing the tests reduces to a fixed finite set
of **directions**, independent of p. A direction is a primitive
integer four-vector of sum zero, considered up to overall
sign and permutation. We need to consider all its multiples
modulo p.

Use the nonnegative trigonometric kernel

$$
 K(t)=\left|\sum_{j=0}^9 a_j e^{2\pi \mathrm i jt}\right|^2,
 \qquad a=(14,27,38,45,49,49,45,38,27,14).
$$

For r equal to two or three use the trigonometric polynomial

$$
 F(u)=\left(267-1000\sum_{j=1}^r
                 (2-2\cos(2\pi u_j))\right)\prod_{j=1}^r K(u_j).
$$

It can be positive only when every coordinate has circular
distance less than $1/12$ from zero. Indeed $2-\sqrt3>267/1000$.
Its mean is positive in both dimensions, checked from the
coefficients below. For $r=3$ centre it at $t=(1,1,7)/12$ by
using $F(u-t)$. A positive value at any multiple of three
chosen face coordinates, divided by p, passes the six-cell
test. At the zero multiple the polynomial cannot be positive.

Put $R_j=\sum_i a_i a_{i+j}$, taking out-of-range terms zero,
and $D_j=R_{j-1}+R_{j+1}-2R_j$. The unshifted coefficient at
frequency h is the integer

$$
 f(h)=267\prod_jR_{h_j}+1000\sum_j D_{h_j}\prod_{i\ne j}R_{h_i}.
$$

It vanishes outside $[-10,10]^r$. When averaging over the p
multiples of the chosen residues, only frequencies orthogonal
to those residues modulo p survive, by the sum of a geometric
progression. A pair of opposite nonzero frequencies contributes
$2 f(h)\cos(2\pi h\cdot t)$ in the centred test. These
contributions are in $\mathbb Z[\sqrt3]$ and their signs
are tested exactly by squaring magnitudes when necessary.

If there is no success, this average is nonpositive, forcing
a **negative** pair to survive. There are 1,876 negative pairs
in dimension three. Adjoin a zero as the fourth coefficient
of a relation from such a frequency. Divide by the gcd, which
is invertible modulo p. We can add a constant to all four
coefficients, as the four face sums total zero. Allowing sign
and permutations as well gives 329 possible relations.

## 4. A second relation

For one of the resulting four-coefficient relations, permute
the positions and subtract the last coefficient from each of
the first three to obtain a primitive triple h. Count the
constant term and all pairs of frequencies that are integer
multiples of h. Their total is

$$
 f(0)+\sum_{k=1}^{\lfloor10/\|h\|_\infty\rfloor}
     2 f(kh)\cos(2\pi k h\cdot t).
$$

All these terms survive averaging. If this total is strictly
positive, another negative pair off this line must survive.
For reproducibility use a permutation giving a positive total
and minimizing the sum of the three absolute coefficients,
breaking ties by the lexicographically first permuted
four-tuple. The test `positive_on_plane` succeeds for 327
of the 329 relations.

Take the cross product of h with each possible further
frequency, skipping zero cross products. The gcd of its three
coordinates is checked to be at most 361, hence the cross
product is nonzero modulo p. The three chosen face sums must
lie on its span in the field of order p. Divide the cross
product by its gcd and append minus the sum of its entries.

The two relations without a positive total, written up to
the changes in Section 3, are $(0,0,0,1)$ and $(0,0,1,1)$.

* In the first case the four faces are $(a,b,0,-a-b)$.
  Use the two-dimensional polynomial centred at $(1,7)/12$
  on a,b. Positivity gives the six-cell test using the zero.
* In the second case the faces are $(a,-a,b,-b)$. Centre at
  $(1/2,1/2)$. Positivity gives the eight-cell test using both
  signs of a and one sign of b.

If neither applies, the positive constant term in dimension
two forces a nonzero frequency of height at most ten to
annihilate $(a,b)$ modulo p in the relevant case. Include both
forms of four-vector for all primitive pairs with entries of
absolute value at most ten, since a perpendicular vector is
obtained by interchanging and negating one coordinate.

After removing repetitions there are 130,079 directions.
The largest absolute coordinate is 361. The function
`directions` implements these steps.

## 5. All multiples of the remaining directions

For a direction v test grid points $j/4096$ on the circle.
For each coordinate x of v insist that the whole interval of
radius $|x|/4096$ about $jx/4096$ belongs to the required
range for that coordinate. Keeping to a single representative
interval can only drop options. Thus a successful grid point
certifies an interval of radius $1/4096$ of scalar multiples
of v. The routines `grid_masks` and `accepted` represent the
sets of successful grid points by bit sets and combine them
according to the three tests of Section 2.

There are 130,070 directions with such a grid point. A closed
interval of this length contains a multiple of $1/p$ for every
$p\ge2048$. The zero multiple cannot satisfy any box test.
For the 237 primes between 361 and 2048 also test which of
the successful intervals contain a multiple of $1/p$. This
uses the distance of $jp$ to the nearest multiple of 4096,
which must be at most p. The remaining 367 direction and
prime pairs are checked by trying all multiples of $1/p$
directly. All pass.

The nine other directions have their own words, given in `AUX`
in the checker. For a scalar phase parameter t multiply the
indicated three integer edge shifts by t. Take all other
shifts zero. The nonzero positions lie either on the oriented
triangle $12,23,31$ or on the path $01,12,23$. Use the actual
four face sums to identify the direction.

For completeness the valid parameter intervals are certified
as follows. At a vertex v take the three integral outgoing
shifts and include zero. Let x,y be any two different entries
of this list. With m cells, take all breakpoints in $[0,1]$
where $m(x-y)t$ is integral. These are all the points where
one of the three cell offsets can cross an integer or two of
their fractional parts can change order. Take the closed
interval between successive breakpoints containing the indicated
interior test point. For t at that test point, or at either
endpoint, the checker goes through all initial cells and
every possible set of neighbour cells. Indeed, as the fractional
part within a cell increases, each shift x changes the cell
index at fraction $-mxt\bmod1$. Include fraction zero and
check at the left endpoint of each half-open interval of
constancy. By the fixed order of these fractions, the same
test works throughout the open parameter interval. All nine
closed intervals pass. Their minimum length is $5/576$,
which exceeds $1/361$. They therefore cover every remaining
case with $p>361$.

## 6. The small primes

For every prime through 361 normalize one nonzero entry to one.
Sort the three others. Try the 456,937 resulting triples using
all multiples in Section 2. On the classes remaining up to
permutation and scaling, the auxiliary intervals solve 564
more cases. The last 139 have explicit four-colour
[witnesses](verification/cyclic-witnesses.txt). Each line gives
p, the four residues and a colour word in fibre order and
then increasing sheet order. The largest graph has 844
vertices. The checker constructs each lifted graph literally
and rechecks every edge and open neighbourhood. It verifies
that the witness keys exhaust the remaining cases exactly.
This completes the proof.
