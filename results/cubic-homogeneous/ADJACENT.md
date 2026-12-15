# Expanding both ends of a bipartite edge

**Theorem.** In a connected finite simple cubic bipartite graph H,
replace the two endpoints of any edge by triangles. The resulting
graph has a 2-homogeneous four-colouring unless H is K3,3. Expanding
the two endpoints in K3,3 gives the graph A of [PROOF.md](PROOF.md),
which has no solution with any palette.

Use the definitions and matching facts in [BIPARTITE.md](BIPARTITE.md).
The proof uses the Pfaffian brace theorem, the det-extremal boundary
result of [Hao, Liu and Romaniello](https://arxiv.org/pdf/2611.16649)
(HLR) and a finite computation in [double.py](verification/double.py).
Section 6 uses [the one-vertex expansion theorem](EXPANSION.md).

## 1. The signed test

First let H be 3-edge-connected and let the selected edge be xy
with x in X and y in Y. On H minus the edge xy, negate one of
the remaining edges at x and one of the remaining edges at y.
If the signed perfect matching signs are not constant, use the
binary criterion of BIPARTITE.md separately on both parts, with
labels 0,1 on X and 2,3 on Y. The matching digraph is strong in
both orientations by the cut argument there.

To interpret this colouring, let the two ordinary neighbours of x
have common Y colour b. They agree because the length-two row at
x reads one negative incidence. Similarly the ordinary neighbours
of y have common X colour a. Give the triangle replacing x the
two X colours on the vertices facing ordinary neighbours, according
to how they read x's colour in the signed matrix. Give the third
vertex b. At y interchange the parts, giving its third vertex a.
Each old degree-three neighbourhood reads its two labels as intended.
The joined triangle vertices have distinct colours a,b, and every
triangle vertex sees an outside colour from its triangle other
than its own. This is a 4-solution.

It remains to consider the case of constant signed matching sign.
The following decomposition gives a three-colour construction in
this case except for the stated exception.

## 2. Splitting along three edges

Allow one distinguished edge of a 3-edge-connected cubic bipartite
graph to be missing. Each of its two ends carries a bit indicating
whether one of its two remaining incidences has been negated.
Choosing which one does not matter, since changing both signs at
one end only changes the common sign factor. At the start both
bits are one. Assume all signed perfect matchings with this edge
missing have the same sign.

As in BIPARTITE.md every nontrivial three-edge cut has three distinct
ports on each shore, and a perfect matching chooses just one cut
edge. Signs multiply up to a common factor. We will repeatedly
substitute a single vertex for a shore by capping the other shore.

If the cut does not contain the distinguished edge, the remote
shore has no signs on its internal edges. For each of the three
crossing choices its matchings in the cap have constant ordinary
sign. In fact fix a matching of the near side making that choice
and avoiding the distinguished edge. Such a matching exists because
every edge of the graph with the distinguished edge missing lies
in a perfect matching, by the strong digraph property. By the
one-vertex sign lemma the remote cap is det-extremal. Replace the
shore by a vertex and keep the original signs, including on any
crossing incidences. The new graph with the distinguished edge
missing still has constant signed matching sign. When undoing the
substitution we may use the HLR relation R at the replacement
vertex. Nested substitutions of this kind still give det-extremal
caps by the product rule.

If the cut contains the distinguished edge, cap both shores and
distinguish the corresponding cap edge in each. For each of the
other two crossing choices the signed signs on either side are
constant with that choice held fixed. Moreover their products are
the same for the two choices. We can therefore make the signed
signs constant on each capped side by assigning **the same bit**
to the two new cap ends. If the constants vary between choices
on one side they vary on both, so negate the same crossing choice
at both caps. Otherwise use zero at both caps.

Repeat to get a sequence of smaller cubic bipartite pieces, each
with no nontrivial three-edge cut. They are braces by the Hall
argument of BIPARTITE.md. In each piece remove the two endpoints
of the distinguished edge. There are now two open ends on the
left and two on the right. Successive pieces join by two edges,
in either order, with equal bits at their common boundary. This
is precisely the inverse of the split just described. The original
two triangles remain to be put at the ends, joined by one edge.
Every vertex in a piece outside its distinguished endpoints is
ordinary or represents a det-extremal substitution.

## 3. From each brace to graphs with two degree-four vertices

Call a brace piece J and its distinguished edge xy again. Delete
the edge. Remove the degree-two vertex x, identifying its two
neighbours to one vertex A. Do the same at y to obtain B. The two
pairs are disjoint by bipartiteness. Keep parallel edges distinct.
The resulting bipartite multigraph K is connected. A and B have
degree four and are in opposite parts. Everyone else has degree
three.

Perfect matchings before and after the two operations correspond
bijectively. For example, the edge at A records which of the
two merged vertices was matched away from x, and the other was
matched to x. K is therefore matching-covered, meaning connected
with each edge in a perfect matching. The sign contribution from
each operation is particularly simple. Order the two merged columns
consecutively. Removing the matched row x and one of these columns
gives cofactor signs differing by a minus sign between the two
choices. The surviving column has the position of A. Thus an
original bit one cancels this sign difference, giving **four
equal signs** on the incidences at A. Bit zero gives **two signs
of each kind**, constant within each pair coming from one vertex.
Use the same argument with rows at B. All other incidence signs
are positive. The resulting signing makes all signed matching
signs constant. We may reverse all four signs at either special
vertex, which only changes a global factor.

There is no two-edge cut separating A and B. It would lift to a
nontrivial three-edge cut of J by undoing both operations and
restoring xy. A nontrivial three-edge cut not separating A and B
is excluded in the same way, since xy is then internal to one shore.

Here is a second splitting procedure. In K, let n be the size
of either part. If a nonempty set Z of at most n-2 vertices in
one part has only |Z|+1 neighbours, take Z with those neighbours
as a shore. All crossing edges meet the neighbourhood on this
shore, so each matching uses one. The cut size is three if the
two special vertices are together and two or four if they are
separated, by counting degrees. Thus the cut has size four and
separates the two special vertices. Cap the shores, using one new
degree-four vertex on each. There are again two special vertices
in opposite parts of each resulting graph. Each graph is matching-
covered by restricting matchings. The two excluded cuts stay
excluded, since any such cut lifts by expanding the cap.

Use signs on edge ends, multiplying the two signs when an edge
is selected. On retaining a special vertex keep its incidence
signs even if the corresponding edges cross the cut. For each
fixed crossing choice the resulting signed signs of matchings
on one piece are constant by fixing a matching of the other.
Their products are constant over the four crossing choices.
Assign signs at the two new cap vertices to cancel this dependence
on each side. The two new sign vectors therefore agree across
the four links up to a common reversal. This reasoning also covers
an edge with both ends special. The product rule follows by the
same transposition of matched partners as for a three-edge cut.

The splitting terminates since both shores have size at least
three. The pieces lie in series from A to B since each split
separates its two special vertices. Adjacent pieces are joined
along four edges with matching sign vectors up to common reversal.

## 4. The pieces after the second splitting

In an unsplit multigraph, any nonempty proper subset of a part
has strictly more neighbours than its size. Equality would isolate
the subset and its neighbours, since no crossing edge could be
used in a perfect matching. For sizes at most n-2 the surplus
is at least two by termination of the splitting.

For n=1 there are four parallel edges. For n=2, with the two
special vertices first, the biadjacency matrix is

    q      4-q
    4-q    q-1

All four entries must be positive for a connected matching-covered
graph, so q is two or three. It cannot be three, as the two
ordinary vertices would have parallel edges. Edges between
ordinary vertices are unchanged from the simple cubic brace.
For q=2 the two special vertices have two direct links. Removing
them leaves two ordinary vertices joined by one edge. Call this
the **two-vertex block**.

For n at least three every vertex has at least three distinct
neighbours. In the simple support graph any two independent
edges extend to a perfect matching by the surplus inequality,
so the support is a brace. Only the two special vertices may
have parallel edges to each other, and at most two of them.
Their signed edge products agree by exchanging parallel copies
in a matching, so the support is Pfaffian. Every square must
meet at least one special vertex. Otherwise flip two opposite
matching edges of the square to reverse the signed sign.

We give details of the structural consequence, using the general
Pfaffian brace theorem as stated by
[Ye and Zhang, Theorem 5](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i4p37/pdf#page=4).
A Pfaffian brace is Heawood or is built from planar braces by
tri-sums. In the general tri-sum some or all of the edges of the
common square may be deleted. Each factor has a nonempty interior.

Every planar brace has a square disjoint from any given square C.
Indeed, writing h for the sum of degrees minus three per vertex,
Euler's formula gives at least 6+h square faces. Among all faces
meeting C, sum the numbers of vertices on C and subtract the
numbers of edges on C. This gives
the sum of the four degrees on C minus eight. Each such face
contributes at least one, except possibly C itself. The number
of faces meeting C is therefore at most 5+h. Here the brace
is simple and 3-connected, so face boundaries are cycles.
In a tri-sum, each of the three factors contains a square disjoint
from the common square by induction, since no factor can be
Heawood. Those three vertex-disjoint squares survive. Every given
square meets interiors of at most two factors, so the induction
also proves the disjoint-square property for the tri-sum.

Consequently the support cannot involve a tri-sum, since three
disjoint squares cannot all meet A or B. For Heawood the special
vertices must be adjacent with their edge doubled. This gives
a **Heawood block**. Removing the special vertices leaves twelve
vertices and two pairs of open ends, in addition to the two
direct links.

For a planar support with a doubled edge the two special vertices
are adjacent and cubic in the support. At most four distinct faces
meet them, contradicting the lower bound of six square faces.
Otherwise h=2 and there are at least eight square faces. The
two degree-four vertices must therefore each be on four square
faces and no face can contain both. Around A there are four
neighbours alternating with four opposite corners of the square
faces on an eight-cycle. The corners are distinct since two
different faces in a simple 3-connected plane graph that meet at
two vertices share the edge between them. They are ordinary since
B is in the opposite part. The four neighbours are also ordinary.
Each opposite corner has just one remaining edge and it goes
outside these nine vertices, since the four neighbours are full.
If anything besides B remained outside, the four neighbours of
A would be a set of size four with only five neighbours, producing
a split. Hence the four remaining edges all go to B. This gives
the **eight-cycle block**. After removal of A,B the inputs and
outputs alternate around that cycle.

## 5. Joining the blocks

Here we describe the finite calculation that completes the
3-edge-connected case. It uses just three colours. In particular
a positive test relying on R can be realized by HLR with exactly
the palette used in the test.

### Four open edges and signs

Undo the identifications at A,B without restoring x,y. On either
side we have a pair of vertices, each with a single outer edge
and two inner edges. We call such a pair a fork. The first fork
opens two edges into four. The last fork joins four to two.
Between them lie any number of the blocks of Section 4, with
arbitrary permutations of four edges between blocks. A direct
link between removed special vertices means the same open edge
continues without adding a vertex. In the case of four parallel
links there is no internal block and the two forks join as K2,2
by simplicity. This is the brace K3,3 before removing x,y.

For each of the two-vertex and Heawood blocks, two of the four
open edges pass through as direct links. The other two enter
the interior and two new ones leave it. The two entering signs
agree, as do the two leaving signs. Indeed either of the two
nondirect incidences at either special vertex can be chosen
with either nondirect incidence at the other. In the Heawood
case this is the brace property and all ordinary matching signs
are equal. In the two-vertex case the two choices at each side
are parallel copies. Compare also a matching using a direct
link. Normalize signs on the right so that both direct links
preserve their signs, which is possible because the two direct
choices can be exchanged. Then

* in the Heawood block the two new edges have the sign of the
  two entering edges, by constancy of ordinary matching sign,
* in the two-vertex block they have the opposite sign, since
  changing between a direct and a nondirect choice flips the
  matching around the four-cycle.

In the eight-cycle block all four edges enter the interior and
four new ones leave. The four input signs must alternate in
cyclic order. Indeed each square through the first special
vertex contains just two consecutive such incidences and avoids
the other special vertex. Flipping the square in a matching
reverses the ordinary sign. Thus its two incidence signs are
opposite. The same holds for the four output signs.

At each stage we may therefore put the four open edges in two
pairs, equal signs within each, and remember just whether the
two pairs have opposite signs. At a fork with opposite signs
between the pairs the original endpoint bit is zero. When all
four signs agree it is one. The two signs going into any single
vertex of the closing fork must agree. These tests are necessary
conditions. Allowing extra sign possibilities only enlarges the
family checked.

### Which edges can meet

The following two exclusions follow directly in the original
brace J, before any det-extremal substitutions.

* Two edges coming from the same vertex cannot next enter the
  same vertex, by simplicity. They cannot both enter the same
  Heawood block either. Its twelve vertices and their common
  neighbour would give a nontrivial three-edge cut.
* Two edges emerging from the same Heawood block on the same
  side cannot next enter the same vertex, by the same cut.

An edge passing through a direct link retains its origin. When
a pair loses one member, no memory of the other is needed for
these tests. A new pair out of the two-vertex block is marked as
coming from one vertex. A pair out of the Heawood block is marked
as coming from that block. After an eight-cycle the four edges
are all free of these restrictions. Thus two pair flags with
three values each and the sign bit suffice. The initial pair
flags record two common origins at the opening fork.

### Colours on the open edges

The program [verification/double.py](verification/double.py)
represents each open edge by an ordered pair of distinct colours,
with the already built end first. A set of possible words has
36 bits for two edges and 1296 for four. At each ordinary vertex
the three incidences, viewed outwards, have a common first
colour and use two second colours. This is relation T. At a
substitution vertex impose R of [EXPANSION.md](EXPANSION.md).
In three colours this just requires nonconstant first colours
and forbids both triples being rainbow. In extending a word,
reverse incoming ordered pairs before testing the vertex. At
each fork and two-vertex block the program enumerates both T
and R at each vertex.

For an interior graph of twelve or eight vertices, it suffices
to test independent sets of R positions, by the argument of
[HLR, Lemma 3.1](https://arxiv.org/pdf/2611.16649#page=4).
For clarity, let I consist of the isolated positions in the
desired R subset S. Start with R on I and T elsewhere. Take a
maximal matching of S minus I and swap the opposite colours
on each of its edges. Each covered vertex now has two colours
at its own ends. Every uncovered vertex of S minus I has a
covered neighbour. On one such edge change the uncovered
vertex's end to the third colour. Its neighbour's end there
still has its original colour. All vertices of S minus I have
two colours on their own ends, giving R. Only their mutual
edges changed, so the boundary is preserved.

For the Heawood block the program checks 232 independent sets.
It computes a common relation of 384 transitions from two input
pairs to two output pairs. It finds witnesses by propagation and
branching and checks every accepted witness directly. Renaming
the first input pair to 01 loses nothing. The deleted edge can be
fixed since linear changes of basis of the binary three-space
are transitive on incident point-line pairs. The two direct
links preserve the full ordered colour pairs.

For the eight-cycle, number its vertices cyclically, even
positions accepting inputs and odd positions producing outputs.
Fix an independent R set and a four-letter input. The six states
on an internal cycle edge are the ordered pairs in the direction
of traversal. For each two consecutive vertices, even then odd,
make a six-by-six matrix. Entry p,q contains the output words
for which some intermediate edge letter makes both vertices
legal with incoming p and outgoing q. Multiply the four matrices
using union for addition and intersection for multiplication.
The union of the diagonal entries gives exactly the possible
outputs since the internal walk must close. There are 47 independent
sets and 16,959,798 transitions counted over them. For a set of
inputs take the image separately for each independent set, then
intersect those images. A word in that intersection is achievable
under every substitution pattern, possibly from different inputs.

### Induction and termination of the finite test

Fix the colours on the connecting edge between the new triangles
to be 0 at the start and 1 at the end. On the first two open
edges the already built colours must be 1 and 2, in either
order. There are eight possible words. At the final pair the
unbuilt colours must be 0 and 2, in either order. These checks
suffice because each triangle sees both other colours internally.

Use a set of words as a **lower bound** on the attainable
boundary words of a partial graph. For fixed flags take the image
of a lower bound under each legal transition. All these operations
are monotone, including the intersection of cycle images above.
Thus we may discard a superset when a smaller lower bound with
the same flags is present. Starting at the opening fork, compute
the lower bounds after at least one internal block. Repeat
extension at four edges until no new minimal lower bound occurs.
At every retained bound test all legal ways of closing the fork.
Induction on the number of blocks proves that this checks all
positive lengths. Termination follows from finiteness of the
flags and word sets. Check the case of no internal block separately.

Now repeat on the two open edges between consecutive brace pieces,
allowing either order and propagating the endpoint bit. Whenever
this bit is one the chain may terminate. The program checks
intersection with the final triangle condition before discarding
any supersets. The only omitted terminal test is the direct K2,2
connection in the first piece with all four fork vertices ordinary,
which gives exactly A. That case is still propagated to the next
piece. The two-edge bounds at successive numbers of pieces have
the following cardinalities.

| Pieces | Endpoint bit one | Endpoint bit zero |
|---:|---|---|
| 0 | 8 | none |
| 1 | 6,10,14,26 | 24,24 |
| 2 | 10,14,26 | 24,24 |
| 3 | 14 | 24 |
| 4 | 18 | 24 |
| 5 | 18 | 24 |

The program tests equality of the actual families at steps four
and five. The same induction applies at all greater lengths.
This completes the proof for 3-edge-connected H.

## 6. General connected cubic bipartite input

Use the two-edge cut and rung description of
[BIPARTITE.md](BIPARTITE.md), Section 4. Each unexpanded end
has L,R and either I or H in the notation of [PROOF.md](PROOF.md),
even after absorbing any number of ordinary rungs.

If both chosen vertices lie in one simple end pole, use induction
on its closure. If that closure gives A, its edge-deleted pole has
I,T, sufficient against I or H on the other side. Otherwise X,L,R
suffice.

If the edge to expand is a rung, absorb all other rungs on the two
sides. On the upper triangle take colours 0,1,2 at the left, right
and joining positions. On the lower take 1,2,0 in that order. Give
the left ports 1,2 and the right ports 2,0 in top-to-bottom order.
This uses L on both sides and is verified in the program.

If the designated edge is a link along a rail, split at that link
and the corresponding other link. Each side now has one expanded
port. If that port is in a simple end pole, the one-vertex
expansion theorem on its closure gives X, unless the result is B.
In the latter case the pole has I,T,H,Z by PROOF.md and fits
every nonempty opposite profile. If the port is on a rung, absorb
ordinary rungs towards it. Give the triangle colours 0,1,2 at
the inner, outer and joining positions, and the other rung vertex
colour 0. For the inner port pair use colours (1,1) if using I
or (1,2) if using H. Give the two outer neighbours colours (0,1).
The exposed pattern is X in both cases. So the sides fit using
X with X or the property of B just noted. This finishes the
induction.
