# A complete special case for abelian actions with at most two orbits

**Theorem.** Let G be a connected finite simple cubic graph admitting a
group of automorphisms that is abelian and has at most two vertex
orbits. Then G
has a 2-homogeneous colouring with at most four colours, except for
K4 and the generalized Petersen graph G(7,2). Neither exception has
such a colouring with any palette.

The free two-orbit case uses the [bi-Cayley graph convention](https://www.sciencedirect.com/science/article/pii/S0195669813002400).
No transitivity between the two orbits is assumed. The proof uses
a small file of witnesses for bounded parameters and the bipartite
theorem of [Hao, Liu and Romaniello](https://arxiv.org/pdf/2611.16649#page=2).
For the one-matching case with two cyclic step directions it also
settles the one-edge subdivision test of [PROOF.md](PROOF.md).
All finite checks are reproduced by
[verification/abelian.py](verification/abelian.py) and
[verification/reductions.py](verification/reductions.py).

## 1. Two cyclic step directions

Write the finite abelian group H additively. Consider vertices a_g,b_g
for g in H. Join the two vertices with the same index by a spoke,
and add the edges a_g a_{g+s} and b_g b_{g+t}. Here s,t generate H
and both have order at least three. In particular H cyclic with s = 1
gives all generalized Petersen graphs G(n,k) by taking t = k.

We prove the theorem in this setting first. We also claim that replacing
one arbitrary edge by a path of length two admits a partial 4-solution
(the new degree-two vertex is exempt from the neighbourhood condition)
unless the graph is a triangular prism and the edge belongs to a
triangle. Call a particular edge *flexible* in a solution if the
unchanged old colours extend through this subdivision. Because group
translations act transitively on the edges of each of the three types,
it is enough to find a flexible representative of each type, allowing
different solutions for different types.

### An eight-cell circle

Use the following two functions on the circle of circumference eight.
Each word gives the values on the eight half-open cells [i,i+1), in
order from i = 0 to i = 7.

| Function | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| A | 0 | 0 | 1 | 1 | 2 | 2 | 3 | 3 |
| B | 1 | 3 | 2 | 0 | 3 | 1 | 0 | 2 |

Suppose we have a homomorphism f from H to this circle. We may
interchange the layers or reverse either step. Assume the positive
circular step sizes x = f(s), y = f(t) satisfy

    2 <= x < 4,     3/2 <= y <= 2,
    (x,y) outside {(2,2), (3,3/2)}.

Colour a_g by A(f(g)+h) and b_g by B(f(g)+h) for a common offset h.
To check the first layer, if the current point has cell i, the two
neighbouring cells are i-l and i+r modulo eight. Both l and r are
in {2,3} or both are in {3,4}. In each of these seven cases the three
entries A[i-l], A[i+r], B[i] use exactly two colours and avoid A[i].
For the second layer the possible pairs are (1,2), (2,1), (2,2).
Indeed both shifts cannot be 1 when their total displacement is at
least 3. Again B[i-l], B[i+r], A[i] use two colours and avoid B[i].
This proves the claim by 8 times 10 short table checks. The two
excluded pairs of step sizes are only needed for flexibility.

**Checking the marked edges.** At a vertex of colour c, the list for
replacing one neighbour is the set of its other two neighbour colours
if distinct, and otherwise the complement of {c, common colour} in
{0,1,2,3}. An edge is flexible exactly when the two lists intersect.
The offset can place the starting point of the chosen edge at any
phase h. In the table, a superscript minus means just to the left of
the point, with the steps fixed. Such a choice exists since only
finitely many cell boundaries are involved.

| Edge | Condition | Starting phase | One common list colour |
|---|---|---|---|
| a to a+s | x = 2 | 0 | 3 |
| a to a+s | x > 2 | 2⁻ | 1 |
| b to b+t | y < 2 | 0 | 2 |
| b to b+t | y = 2 | 0 | 3 |
| spoke | y = 2, x > 2 | 0 | 2 |
| spoke | y < 2, x different from 3 | 1⁻ | 3 |
| spoke | 3/2 < y < 2, x = 3 | 1/2 | 2 |

For example, in the second row, at phase 2⁻ the starting colour is
0 and the other neighbours both have 3. The next vertex has colour
2, and its two other neighbours have colours 3,3 for x at most 3 or
1,0 for x above 3. Thus 1 works in both cases. The other rows follow
by the same direct reading. The program also checks these rows over
all intervals of constant cell indices.

### When a generator spans H

Suppose s generates H, of order n, so we may write t = ks with
1 <= k < n/2. Handle k = 1 separately as a prism. Define
||z|| to be the distance to the nearest integer. The characters have
steps 8||j/n|| and 8||kj/n||. We show that n at least 160 and k at
least two always give the required pair in some order.

For 2 <= k <= 9 take m = floor(k/2). Choose an integer j in the open
interval

    ( n(m - 1/4)/k,  n(m - 3/16)/k ).

Its length n/(16k) exceeds one. Since m - 1/4 >= k/4 and
m <= k/2, the first normalised step lies strictly between 1/4 and
1/2. The second lies strictly between 3/16 and 1/4.

For k at least 10 take all consecutive integers j in
(3n/16,n/4). The difference between the last and the first is at
least n/16 - 2, hence at least n/20. We seek one with ||kj/n|| in
[1/4,1/2). If all miss, every residue kj/n lies in the open central
arc (-1/4,1/4) modulo one or equals 1/2.

* If k/n <= 1/4, a half cannot have a next or previous term of the
  sequence in either allowed set. There are several terms, so no
  half occurs. The central terms must then all lie in the same
  translate of that open interval on the real line. Their span is
  at least (n/20)(k/n) >= 1/2, impossible.
* If 1/4 < k/n < 1/2, there are at most two consecutive central terms.
  Indeed two successive ones cannot change translates, and two
  steps exceed the interval length. Two consecutive occurrences of
  a half in the list of half occurrences would be at most three steps
  apart. This requires the order of k/n modulo one to be at most
  three. Order three never hits a half, and orders one and two are
  excluded. Thus at most one half occurs, allowing at most five
  terms altogether, again impossible.

Here the two layers are interchanged in the large-k argument.

### When neither step generates H

Take s of larger or equal order p, let d be the index of its cyclic
subgroup and write dt = ms with 0 <= m < p. Each group element has
a unique representation is+jt with 0 <= i < p, 0 <= j < d. This
follows by first taking its coset modulo the subgroup generated by s.
The order of t is dp/gcd(p,m), so 2 <= d <= p. Dividing circle
coordinates by eight, all characters are obtained by choosing

    f(s)/8 = i/p,     f(t)/8 = (mi/p + j)/d

for i and j in the same ranges. Indeed these choices respect ps = 0
and dt = ms, which suffice by the normal form above.

For p at least 48 there are two consecutive integers i with i/p
strictly between 3/16 and 1/4. For fixed i the d choices on the
other layer form an equally spaced grid. If d >= 4 some point is in
[1/4,1/2). For d = 2 the grid misses the target in circular distance
only if it consists of 0 and 1/2, hence mi/p is integral. This cannot
happen for both consecutive i unless m = 0, which gives t order two.
For d = 3 the only grid missing the target in circular distance is
{1/6,1/2,5/6}. Indeed three points with spacing 1/3 cannot all fit
in the central open arc. Such a grid requires mi/p to be a half
modulo one, which cannot hold for both consecutive i. This proves
the required character exists after interchanging the layers.

### Finite remainder and prisms

For n < 160 and k >= 2 there are 53 parameter pairs not treated by
the character test. For p < 48 with neither step a generator there
are 32 remaining triples (p,d,m). These are counts of presentations,
with no isomorphism reduction. [The certificate file](verification/abelian-witnesses.txt)
gives the colours for each of the 83 successful cases, first the
a layer and then the b layer, using index i+pj. The verifier
enumerates the omitted parameters independently of the certificate,
requires exact coverage, checks every adjacency and neighbourhood,
and checks a flexible edge of each type. The other two cases are
G(7,2) and G(7,3), which are isomorphic by switching the layers and
multiplying the indices of G(7,3) by 2 modulo seven. They have no
solution by the unrestricted test in [PROOF.md](PROOF.md). Their
one-edge subdivisions do have partial 4-solutions, since every edge
deletion allows type I in that proof.

For prisms the following cyclic words give the two layers. Exponents
mean concatenation of copies.

| n | First layer | Second layer |
|---|---|---|
| 3 | 012 | 120 |
| 4 | 3010 | 2123 |
| 2r+3, r >= 1 | (01)^r 032 | 1 (23)^r 20 |
| 2r+2, r >= 2 | (01)^r 23 | 1 (23)^(r-1) 010 |

In the alternating interior each vertex sees the other colour in its
layer twice and its spoke neighbour once. All remaining tests involve
only the two fixed ends and the join. For odd n at least five the
edges from index 0 to 1 in both layers and spoke 0 are flexible.
For even n at least six use the first layer edge from n-1 to 0, the
second layer edge from 0 to 1, and spoke 1. The checks at lengths
through 16 suffice, since each tested strip of consecutive columns
has length at most four, and extending an alternating interior by two
columns introduces no new strip beyond that point. For n = 4 there
is a flexible edge in every type. For n = 3 only the spokes work,
as proved by the prism argument in [PROOF.md](PROOF.md).

## 2. Other free abelian actions with two orbits

Label the orbits a_g and b_g using the free action of H. Translations
preserve adjacency. Every vertex therefore has the same number h of
neighbours in the opposite orbit, by symmetry within the orbits and
equality of their sizes. Connectivity implies h > 0. Shift one origin
so a_g b_g is always an edge.

**Three cross neighbours.** This is the cubic bipartite case of
Hao, Liu and Romaniello, Theorem 1.1.

**One cross neighbour.** An inverse-closed set of two internal
differences consists of a step and its negative, handled above, or
two distinct involutions. In the latter case the internal components
of that layer are 4-cycles. If both layers consist of even cycles,
alternate colours 0,1 in one layer and 2,3 in the other. If the
other layer consists of odd cycles of length q, its generating step
has odd order q. The two involutions generate a group of order four
meeting that odd cyclic subgroup trivially. They generate H together
by connectivity. Index the four elements of the first factor in
cyclic order along its 4-cycle. With this indexing the graph has the
form of Section 1 on the group C4 times Cq with steps in the two
separate factors.

**Two cross neighbours.** Write the cross edges as a_g b_g and
a_g b_{g+t}, and the two internal matching differences as nonzero
involutions r and s. Let L be the subgroup generated by t. If neither
involution lies in L, assign a constant colour on each L-coset in
each layer. Alternate 0 and 1 on cosets paired by r in the a layer
and 2 and 3 on cosets paired by s in the b layer. Both cross neighbours
have the same colour, as required.

Otherwise let r lie in L, interchanging layers if necessary. Then
m = |L| is even and r = (m/2)t. If s also lies in L it equals r,
and H = L. If s is outside, H is the direct sum of L and the
two-element group generated by s. In the latter case project to L
by sending s to r and fixing L. This gives a locally bijective graph
map onto the case with both involutions r. The two cross neighbours
still have different indices and the internal neighbour is in the
same layer. Any solution downstairs pulls back along this map.

With H = L, the cross edges form a cycle of length 2m. Internal
edges join opposite vertices on it. For m = 4 the cyclic word
01231032 works. For m = 2r+2 with r >= 2 use the concatenation

    (01)^r 20   1 (23)^(r-1) 012 .

As in the prism test, there is an alternating interior and a fixed
join, now twisted between the two halves. These local patterns are
checked by the verifier. For m = 2 the graph downstairs is K4. If
s is outside L the two L-cosets instead induce two diamonds, joined
at their tips by the internal b matching. Give one pair of tips
colour 0 and the other pair colour 1 and extend over the diamonds.


## 3. Stabilizers and unequal orbit sizes

We may take the action faithful, by using its image. If the abelian
group H is transitive, each point stabilizer fixes the whole set, so H
acts regularly. An index-two subgroup then acts freely with two orbits.
Such a subgroup exists since the order is even. For example, H/2H is
a nonzero vector space over the two-element field because doubling
has a nontrivial kernel. Sections 1 and 2 apply.

Otherwise the orbits are A = H/K and B = H/L. Each stabilizer is
constant on its orbit by commutativity, so K and L intersect trivially.
Every cross edge has trivial stabilizer. If there are r cross-edge
orbits, the cross degrees are p = r|K| and q = r|L| at A and B. Take
p <= q by exchanging the names. The case p = q = 3 is bipartite.
When both stabilizers are trivial we are done, and all remaining
possibilities have r = 1. Choose origins at an adjacent pair. The
cross edges now join g+K to g+L for g in H. Within each coset of
K+L they form the complete bipartite graph on q and p vertices.
There are four cases.

### Cross degrees 2 and 2

Each coset gives a square. The two internal matchings project to
translations of order one or two on H/(K+L). If both translations
are nonzero, colour each side constantly within a square and alternate
on paired cosets in disjoint two-colour palettes. If both are zero,
connectivity gives just K4. If exactly one is zero, the squares plus
the matching on that side form diamonds. Connectivity gives two
diamonds joined at their tips, already handled in Section 2.

### Cross degrees 2 and 3

Each coset gives three A vertices and two B vertices. The internal
matching on A induces a nonzero translation on H/(K+L), since its
order in H/K is two and (K+L)/K has order three. There are exactly
two cosets by connectivity. Colour one A triple 0,0,1 and its matched
partners 1,1,0 respectively. Give all B vertices colour 2.

### Cross degrees 1 and 2

Here A = H, and L has order two. The B vertices form a matching.
If an internal A difference belongs to L, every vertex lies in a
triangle. By Brooks' theorem this connected cubic graph, of unequal
orbit sizes and with a matching on B, has a proper 3-colouring. Indeed
it cannot be K4, whose order is not divisible by three. Every vertex
then sees both other colours.

Otherwise consider the projection of the internal A edges to H/L.
If this graph is bipartite, lift its proper two-colouring to A and use
two other colours on the B matching. Each B vertex sees two A
neighbours of identical colour. Each A vertex sees the same colour on
both internal neighbours. This works also if the projection gives
parallel edges. Two internal involutions always give a bipartite
projection when neither projects to zero, since two nonzero elements
of order two are either equal or independent over the two-element field.

The remaining internal differences are plus and minus s, with the
image of s having odd order m >= 3 in H/L. That cyclic subgroup and
the involution defining the B matching generate H/L by connectivity.
They give a direct product of orders m and two. Thus the quotient
has two m-cycles matched at corresponding indices. Give both cycles
the same ordinary proper 3-colouring and lift it to A. For each
index, the two matched B vertices serve corresponding pairs of A
vertices. All four A vertices have the same colour and the same two
internal neighbour colours. Give the matched B vertices the two
different entries of their common replacement list from Section 1.
Each B vertex now sees two equal A colours and the other B colour,
which is distinct from them. Every A constraint holds by the choice
of the list.

### Cross degrees 1 and 3

Now A = H, |L| = 3 and each B vertex is joined to a column of three
A vertices. If A uses two involutions, its internal graph consists of
three 4-cycles, and its subgroup of order four meets L trivially.
Use the same alternating 0,1 colouring on two cycles and its reversal
on the third, in corresponding coordinates. Give B colour 2.

Otherwise the internal edges on A use plus and minus s. In H/L the
image of s generates the quotient, of order m say. Index the columns
cyclically. Moving along s matches successive columns in the same row
order except at the wrap, where the order is translated by ms in L.
The wrap permutation is the identity or a 3-cycle. In the latter
case choose the row order to make it a left rotation. For m = 1 we
have K4, and m = 2 requires a nontrivial rotation since s has order
at least three.

Here is a short check for all m >= 2. A column is written as three
digits giving its A colours. A state consists of two consecutive
columns. The transition (P,Q) to (Q,R) is valid with label b when
P,Q and Q,R differ in every corresponding row, Q uses exactly two
colours avoiding b, and for each row i the colours P_i, R_i, b use
exactly two values. The label colours the B vertex of Q. A state
return, possibly with the two columns simultaneously rotated, supplies
the colouring with the required wrap. In each row of this table the
number of transitions is the number of labels.

| Columns in order | Labels | Wrap |
|---|---|---|
| 001 220 001 220 | 33 | identity |
| 001 220 112 001 220 | 102 | identity |
| 001 220 303 010 202 | 322 | rotation |
| 001 220 001 233 010 202 | 3313 | rotation |
| 001 223 010 232 | 13 | rotation |

For the identity use returns of lengths two and three from the common
state (001,220). For rotation and odd m at least three, first take
identity returns of length two and finish with the length-three
rotation. For even m at least four use the length-four rotation at
the end instead. The last row handles m = 2 on its own.

This proves the stated special case. K4 and G(7,2) both have abelian
actions with two orbits, and [PROOF.md](PROOF.md) excludes every
palette on them. No claim is made for a graph with no such action.
