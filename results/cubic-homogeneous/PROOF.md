# A reduction for the two questions

This is a partial result. The general 3-edge-connected case and its
one-edge subdivision variant are unresolved here. The proofs use a few
finite checks listed below. [Standalone Lean certificates](FORMALIZATION.md)
cover the negative examples and their graph properties. The general
reduction is a written proof.

Use finite simple undirected graphs. A *solution* means a proper vertex
colouring with exactly two colours in every open neighbourhood. A
*4-solution* uses at most four colours. A *partial solution* of a
subcubic graph is proper and imposes the neighbourhood condition only
at vertices of degree three. Its vertices are all coloured.

## 1. Two exact representations

**Pair choices.** For each vertex of a cubic graph select one unordered
pair of its neighbours. Generate the equivalence relation identifying
each selected pair. Put inequalities on each original edge and between
the remaining neighbour and each member of the pair at every centre.
Contract the equivalence classes in this inequality graph, retaining
loops. A solution with at most k colours exists exactly when some such
quotient has a proper k-colouring. An unrestricted solution exists
exactly when some quotient has no loop.

Indeed a solution selects its unique equal pair at every centre and
respects every inequality. Conversely, pulling back a quotient colouring
gives the indicated pattern at every vertex. A loopless finite quotient
can always be coloured with a different colour on each class. The
singleton arrows need not form a matching or a cycle cover. In a
solution of K3,3 with a 2+1 split on each side, three arrows at once
point at the singleton on the other side.

**Diamonds.** In a diamond (K4 minus an edge), the two nonadjacent tips
must have equal colours. They and the other central vertex are the
neighbours of a central vertex, and the other central vertex is adjacent
to both tips. Conversely, prescribe one common tip colour and any two
external colours distinct from that tip colour. Choose two different
central colours other than the tip colour covering the two external
colours. This works over every palette of size at least three. Therefore
a diamond inserted on an edge is equivalent to subdividing the edge once
and leaving the new vertex's neighbourhood unconstrained. This
equivalence applies simultaneously at any number of degree-two vertices.

**Bridges.** Fix a palette of size at least three. Remove all bridges.
The original graph has a solution if and only if all resulting
components have partial solutions. Restriction proves necessity. For
sufficiency prescribe missing neighbour colours locally at every
vertex. With two neighbours already present, copy one colour if they
differ and take a new colour avoiding both the vertex and its neighbour
colour if they agree. With fewer neighbours choose a proper pair of
neighbour colours containing all those already present and use both.
The component graph of bridges is a forest. Starting at a root, permute
the palette on each child component, including its prescriptions, so
the two distinct colours prescribed at the connecting bridge match in
opposite order. This changes no earlier constraint.

Each nontrivial component after removing the bridges is connected and
bridgeless, with degrees two and three, since each retained edge is on a
cycle. Replace each degree-two vertex by a diamond, joining old
incidences to different tips. This preserves simplicity, connectivity
and bridgelessness. Each old cycle lifts through the diamonds, and each
internal diamond edge lies on a cycle. Thus **Problem 5.1 is equivalent
to its restriction to connected bridgeless cubic graphs.** For an
unrestricted solution one may first take its finite set of colours.
The empty graph and isolated components in the bridge decomposition
cause no difficulty.

## 2. Seven exceptions for every palette

Write P for a triangular prism with one edge of one triangle deleted.
Its intact triangle is a,b,c. The other three vertices x,y,z are
attached to a,b,c respectively, and the remaining edges are xz,yz.
The ports are x,y. In any solution their two external neighbours have
**distinct colours**. To see this, give the triangle colours A,B,C.
The colours at x,y,z must respectively lie in {B,C}, {A,C}, {A,B},
by applying the neighbourhood condition at a,b,c. At z exactly one of
x,y has colour C. If x has C and y has A, then z has B. The outside
neighbour at x has colour in {A,B}, and the one at y must avoid both.
Interchanging the roles of the two ends gives the other case.

Construct F0 = K4, with vertex 3 and base triangle 0,1,2. For F1, F2,
F3 successively delete the edges 01, 12, 02 of the base and replace
each by a fresh copy of P, joining the former ends to its ports. All
three neighbours of vertex 3 must still be pairwise distinct in
colour. Hence every F graph is impossible. Their orders are 4,10,16,22.

Three more examples are as follows.

* **A** consists of a square and two disjoint triangles. Attach one pair
  of opposite square vertices to different vertices of one triangle.
  Attach the other pair similarly to the other triangle. Join the unused
  triangle vertices. Suppose that one opposite pair has a common
  colour C. Its two attachment points in the triangle have different
  colours, so C equals the third triangle colour. Both attachments on the
  other triangle must avoid C, by the condition at the other two square
  vertices. But their common neighbour in that triangle also sees C
  down the joining edge, a contradiction. Thus both opposite pairs have
  distinct colours. At one opposite pair, its two triangle attachments
  must then take the two colours of the other opposite pair. Each of the
  first pair must avoid both, yet have a colour from its triangle. This
  forces them equal, again impossible.
* **B** is the cube with one vertex expanded to a triangle. Label the
  triangle vertices a_i, their outside neighbours x_i, and the remaining
  four vertices y_1,y_2,y_3,z. Join z to all y_i, and x_i to y_j
  exactly for distinct i,j. Suppose y_1,y_2 have colour Y and y_3 has
  colour Z different from Y. Then a_1,a_2 have colours Y,Z in some
  order. If a_3 has colour T, both x_1 and x_2 have T. Vertex x_3 must
  have Z. The condition at y_1 forces z to have T or Z. Properness
  excludes Z and the condition at y_3 excludes T.
* **J** is the generalized Petersen graph G(7,2). Its edges are the
  outer cycle i to i+1, the inner cycle i' to (i+2)', and the spokes
  i to i', with indices modulo seven. The equality search in
  [verification/verify.py](verification/verify.py) excludes every
  palette. Its branching rule is proved below. An independent check
  in [verification/petersen.py](verification/petersen.py) enumerates
  the 20 outer cycle colour patterns up to renaming and dihedral
  symmetry. The same dihedral permutations act on the inner indices.
  Where the two outer neighbours differ the spoke colour must be one
  of their two colours. Where they agree the spoke colour can be any
  old colour avoiding both the outer vertex and that common colour,
  or one fresh name. The resulting 1,383 inner words that satisfy
  properness and the outer conditions all fail an inner condition.

Call the set of these seven graphs E. The file
[verification/reductions.py](verification/reductions.py) constructs
them directly, checks simplicity, cubic degrees, connectivity,
bridgelessness, pairwise nonisomorphism and the negative results.
Only F0,A,B,J are 3-edge-connected. This is tested by deleting each
edge in turn and checking for connectivity and bridges. Each of the
other three graphs has an explicit two-edge cut around P.

## 3. Behaviour across a two-edge cut

A *pole* here has two distinct degree-two ports. Add an external
neighbour colour at each port for the purpose of testing properness and
the two-colour condition. A boundary pattern specifies the four
colours in order (first port, first outside, second port, second
outside), up to a common permutation of {0,1,2,3}. The seven proper
possibilities are

| Pattern | Tuple | Pattern | Tuple |
|---|---|---|---|
| I | 0101 | T | 0102 |
| X | 0110 | H | 0121 |
| L | 0120 | R | 0112 |
| Z | 0123 | | |

In gluing the two sides, each port becomes the other's outside
neighbour. Hence compatible patterns are I with I, X with X, Z with Z,
T with H, and L with R, in either order. The order of the two ports
can be chosen to match the cut edges.

Closing a pole by a new edge between its ports gives a 4-soluble graph
if and only if the pole has X. In that case it also has L and R. In
fact, with all internal vertex colours fixed, each port allows exactly
two external colours, independently. If its internal neighbours differ
it allows those two. Otherwise it allows the two colours other than
its own and the common neighbour colour. Changing just one external
colour from X gives L or R.

Every nonempty pole profile contains at least one of I,H,Z. If the
ports have identical colours, the two lists of size two in a common
three-element set intersect, giving I. For distinct port colours,
pick on each list a colour different from both ports. The resulting
type is H or Z.

The following **lower bounds** on profiles for graphs in E are enough.
Delete any one edge to obtain the pole. Every such deletion permits I
and T. It also permits H and Z unless the edge is in this table.

| Graph | Edges exempted from the H,Z tests |
|---|---|
| F0 | all six |
| F1 | 02,03,12,13 |
| F2 | 02 |
| F3,A,B,J | none |

These finite checks need only positive witnesses. The routine
`partial` in [verification/reductions.py](verification/reductions.py)
fixes both port colours and both external colours and checks all edges
and completed neighbourhoods literally before accepting each witness.
It also checks that deleting any single vertex of F0,A,B,J admits a
partial 4-solution. No assertion about a missing pattern is needed.

**Adjacent ports.** A side of a two-edge cut in a connected bridgeless
cubic graph has distinct ports. Otherwise the third edge at their
common endpoint is a bridge. If the ports are adjacent, remove them
both and expose the next pair of ports. These are distinct, since a
common next vertex would have a bridge. What remains is connected,
since two remaining components would have only one link each to the
outside. Repeat until the two ports are nonadjacent. This process
terminates since the size strictly decreases and a simple side with
two adjacent ports must have two further edges into its interior.

The inverse step adds two adjacent new ports, each joined to one old
port. Denote the map on patterns by C. It is monotone under inclusion
of profiles. Directly testing the two new neighbourhoods gives

| Input S | C(S) |
|---|---|
| IT | XHLR |
| XLR | HLRZ |
| XHLR | HLRZ |
| HLRZ | XHLRZ |
| XHLRZ | XHLRZ |

The routine `cap` enumerates the four colours on six positions to
verify this table. It follows that if both innermost profiles contain
IT or XLR, and at least one pair of adjacent ports was removed, the
two original sides fit together. Indeed every nonempty sequence of
steps produces at least H,L,R on that side. These suffice against
either type at the other end, even if it too underwent steps.

## 4. Reduction theorem

**Theorem.** Suppose some connected bridgeless simple cubic graph
outside E has no 4-solution. Choose one G of smallest order. Then
either G is 3-edge-connected or G is obtained from a simple
3-edge-connected cubic graph by inserting a diamond on exactly one
edge.

**Proof.** Consider any two-edge cut, and first strip adjacent ports
as above. Adding the missing edge between the resulting nonadjacent
ports on either side produces a strictly smaller connected bridgeless
simple cubic graph. To see bridgelessness, each retained edge lies on
an old cycle. If that cycle crosses the cut, replace the path on the
opposite shore by the new closing edge. The new edge itself lies on a
cycle by connectivity of the shore.

By minimality each closure has a 4-solution or belongs to E, so each
stripped profile contains XLR or IT. The preceding table rules out any
stripping in G. Thus both original closures are simple. They cannot
both have solutions, since X matches X, and cannot both belong to E,
since I matches I. One closure belongs to E, and its deleted edge must
be exempted in the table. Otherwise I,T,H,Z fit any nonempty opposite
profile.

If one shore is P, its closure is a prism, which admits a 3-solution
by colouring the triangles with cyclically shifted permutations of
three colours. The opposite shore must therefore be F0,F1 or F2 minus
an exempted edge. Adding P there gives F1,F2 or F3, respectively.
For F1 the four exempted edges are equivalent by swapping 0 and 1
with the two prism ends, and by swapping 2 and 3. The two orientations
of P are equivalent. Each outcome contradicts the choice of G.

An exempted edge deletion in F1 or F2 leaves an intact shore P behind
another two-edge cut, already ruled out. Hence **every two-edge cut in
G has a diamond as a shore**. This conclusion needs no bound from the
large census.

Distinct diamonds in a connected cubic graph other than K4 are
vertex-disjoint. Their centres already have all their neighbours in
the diamond, and each tip lies on just its one triangle, so an
overlapping second diamond would have to use the same two triangles.
If every vertex is in a diamond, they form a ring, allowing a pair of
parallel links in the two-diamond case. Properly colour the ring with
at most three colours, give each diamond's tips its ring colour and
extend over the centres. Consequently there is a vertex outside the
diamonds. No two diamonds can be consecutive in a chain. If they
were, the two other links of the chain of length two would be a
two-edge cut. Its exterior contains a vertex outside all diamonds and
its interior has eight vertices, so neither shore is a diamond.

Suppress all diamonds to edges, retaining their locations as marked
edges of a connected cubic multigraph H. It is bridgeless. A loop
would leave the third incident edge a bridge. A two-edge cut of H
would lift to a two-edge cut of G with vertices outside the diamonds
on both sides, which is impossible. Parallel edges force H to consist
of two vertices with three edges between them, since otherwise the
two remaining incidences at their endpoints give a cut of size at most
two. In that case at most one edge is unmarked by simplicity of G. With
one unmarked edge, colour the two vertices 0 and 1 and both pairs of
tips 2. With no unmarked edge, colour both vertices 0 and use tip
colours 1,1,2. These are extendible, so H is simple and 3-edge-connected.

Suppose there are t marked edges, with t at least two. Subdivide each
one once. Pair off the new vertices and join the members of each pair.
If t is odd, reserve three of them first and join those to a new common
vertex. The resulting simple cubic graph K has order
`|V(H)| + t + (t mod 2)`, smaller than `|V(H)| + 4t`. It is
3-edge-connected. A cut separating original vertices meets at least
three edge-disjoint subdivided or ordinary edges across the
corresponding cut in H. A side consisting only of new vertices induces
a forest, so a nonempty such side of size s has at least
`3s - 2(s-1) = s+2` outgoing edges.

If K has a 4-solution, delete the added pairing edges and any added
star centre. The restriction is a partial solution of the subdivided
H, hence extends across all diamonds. Otherwise K is one of F0,A,B,J
by minimality and 3-edge-connectivity. Delete a pairing edge if
present, or the new star centre otherwise. A partial solution now
exists by the finite checks in Section 3. Removing the rest of the
added edges or star can only remove constraints in this partial
problem. Again G has a 4-solution, a contradiction. This leaves t
equal to zero or one and proves the theorem.

**What would suffice.** It would settle both questions affirmatively
to prove the following two assertions for simple 3-edge-connected
cubic graphs H.

1. H has a 4-solution unless it is F0,A,B or J.
2. Subdividing any one edge of H gives a partial 4-solution except
   for a triangle edge of a triangular prism.

Indeed the only exception in item 2 gives F1 on inserting a diamond.
The theorem would give the seven-graph list, Section 2 excludes every
palette on that list, and Section 1 treats the bridges. These assertions
are sufficient conditions and remain unproved in full. In
particular, [BIPARTITE.md](BIPARTITE.md) proves the second one
when H is bipartite, and [EXPANSION.md](EXPANSION.md) and
[ADJACENT.md](ADJACENT.md) treat two non-bipartite classes in the
first one.

## 5. Why the independent equality search is exhaustive

Start with one class per vertex. A loop from a graph edge or a
one-class neighbourhood can never be repaired by further merging.
A neighbourhood already in two classes permanently forbids merging
those two. In a neighbourhood still in three classes, some pair must
merge in any solution consistent with the earlier identifications.
Branch on every pair except the forbidden ones. Each step strictly
decreases the class count. At a leaf with exactly two classes on
every neighbourhood and no loop, use distinct colours for the
remaining classes. This proves both termination and equivalence
without a palette bound. The fixed-palette solver instead assigns
individual vertices, testing adjacency and every newly completed
triple. It allows just one fresh name at a time by permutation
symmetry among colours still unused.
