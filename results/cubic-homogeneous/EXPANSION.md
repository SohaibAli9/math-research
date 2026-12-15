# Expanding a vertex of a cubic bipartite graph

**Theorem.** Let H be a connected simple cubic bipartite graph.
Replace any one vertex y by a triangle, joining its three old
neighbours to different vertices of the triangle. The resulting
graph has a 2-homogeneous four-colouring unless H is the cube.
In the cube case the result is B of [PROOF.md](PROOF.md), which
has no solution with any palette.

The proof uses the matching facts of [BIPARTITE.md](BIPARTITE.md)
and one finite check on three small graphs. The inputs from prior
work are the Pfaffian brace characterization and the boundary
theorem of [Hao, Liu and Romaniello](https://arxiv.org/pdf/2611.16649)
(HLR). We use their full Lemma 3.5 here. In their notation R is
the following relation. At a deleted vertex of a 3-connected
det-extremal cubic bipartite graph, let P be the three colours
at its former neighbours and E the three external colours. Each
corresponding pair must be different. The prescription is realizable
if the six entries use at most three colours, P is nonconstant and
P and E are not both rainbow. One may pad a smaller palette to three.

## 1. Two binary tests

First assume H is 3-edge-connected. Write X,Y for the parts, with
y in Y and its neighbours x1,x2,x3. If H is det-extremal, use R
on H minus y with E = (0,1,2) on the triangle and P = (1,0,0).
The triangle also works. Hence assume that H has matchings of both
signs.

Use i,j,k for three different indices in 1,2,3. Say that the following
two tests pass at k when the indicated labels exist.

* **X test.** On X use labels 0,1 making the neighbourhood of
  every vertex in Y other than y nonconstant, with x_i and x_j
  different.
* **Y test.** On Y minus y use labels 2,3. The two remaining
  neighbours of x_i must be equal, and likewise at x_j.
  Every vertex of X other than x_i,x_j,x_k must see both labels.
  There is no condition at x_k.

If both pass at k, give the triangle vertices facing x_i and x_j
the opposite binary X labels to those at their respective neighbours.
Give the third triangle vertex a Y label ensuring x_k sees both
Y labels. Each triangle vertex now has an outside neighbour using
one of the two other triangle colours. The vertices x_i,x_j see
one Y label and one X label. This proves the theorem in this case.

Let S_k denote the set of signs of perfect matchings using yx_k.
The X test passes exactly when the other two sets together have
both signs. This is the unsigned binary criterion on H minus
the edge yx_k, whose matching digraph is strong as proved in
[BIPARTITE.md](BIPARTITE.md).

To study the Y test take the matching digraph with rows X and
columns Y, using a matching containing yx_k. Delete the index of
that pair. As in the previous proof there is a unique sink strong
component T, containing the two rows x_i,x_j. Give a negative
sign to one of the two remaining incidences at each of x_i,x_j.
These signs turn the two equality requirements into nonconstant
row requirements. If the test fails, **all signed matchings on T
have the same sign**. Indeed a consistent directed cycle in T
would give a labelling, since all remaining vertices reach T.

Here is the cut interpretation. The matched pairs of T together
with y form a shore. The two arcs from T towards the deleted
index go to y and the two incoming arcs form a three-edge cut
with yx_k. Write V_k for the opposite shore containing x_k, which
may consist of just x_k. It is the largest shore away from y of
a nontrivial three-edge cut crossing yx_k, or the singleton if
none exists. Indeed any such shore must consist of x_k and some
whole matched pairs by tightness of a three-edge cut. All its
crossing edges go from X on that shore to Y outside. Thus in
the digraph with the index deleted, no arc goes from the outside
pairs to its inside pairs. The outside pairs are nonempty and
contain the sink. This proves maximality.

Equivalently, if the Y test fails at k, collapse V_k to a single
vertex. Among all matchings choosing y's edge to that vertex, the
sign is constant **after** multiplying by the signs of the two
chosen negative incidences at x_i,x_j. Indeed the remaining
matching is exactly a matching on T. Fix the negative incidence
at each x_i once and for all, independently of the test.

The three sets V_i are disjoint. They cannot nest since a shore
away from y cannot contain two x_i, by distinctness of the
endpoints of a nontrivial cut. Minimum cuts of odd size cannot
cross. To see this here, if two shores A,B cross, all four corner
sets are nonempty. The cut inequalities for the intersection and
union, and for the two differences, force all four corner cuts
to have size three and no edges between diagonally opposite
corners. The cut of A is then six minus twice the number of edges
between its two corners, contradicting its odd size.

## 2. What a failed test implies on a neighbouring piece

For a nonsingleton V_i let L_i be the graph on that shore capped
by a new vertex z_i. Its edge x_i z_i corresponds to the old edge
to y. The other two edges at z_i correspond to the other links
of the shore to the rest. We continue to use the product rule
for signs and the three-edge cut properties from
[BIPARTITE.md](BIPARTITE.md).

Suppose the Y test fails at k different from i. **For either fixed
choice of one of the other two edges at z_i, the perfect matchings
of L_i have both ordinary signs and just one sign after the flip at
x_i.** Indeed both crossing choices occur in the graph with V_k
collapsed and y matched to that collapsed vertex. To justify this
last assertion, after simultaneously collapsing V_i and V_k, the
two edges at the collapsed V_i other than its edge to y can each
occur with the prescribed choice at y. This follows from the
four-combinations argument in Section 3 of BIPARTITE.md applied
to the edge from y to the collapsed V_i. Hold the matching outside
V_i fixed. The sign conclusion of Section 1 implies constancy
after the flip. In L_i, both choices at x_i away from z_i occur
with the fixed choice at z_i, by the same four-combinations
argument. The unflipped signs therefore vary.

In particular L_i is not det-extremal. Its pole L_i minus z_i
has the following two useful types of boundary prescriptions.
As always P gives its three port colours and E its three external
colours.

* **U.** P uses two colours with a specified singleton position.
  E can be any triple disjoint from P on the four-colour palette.
* **T.** P is constant and E uses exactly two colours different
  from that constant. This is the behaviour of one ordinary vertex.

Either the pole permits U at all three singleton positions, or
it permits T and U at at least one singleton position.

Here is the proof. Use a distinct pair of labels on each part.
With labels on the part of z_i, arbitrary E in that pair is possible.
In L_i negate entries on the edges at z_i as needed to prescribe
one binary label per edge, allowing a simultaneous complement.
If this signing made the matching signs constant, the original
sign would depend only on the edge at z_i, contrary to the lemma
in Section 2 of BIPARTITE.md. The signed binary criterion therefore
works, and a global complement if necessary realizes the required
E. The opposite part is independent of these decisions. It admits
a nonconstant P by the unsigned criterion on L_i. If a constant P
is possible with every row except z_i nonconstant, we have T as
well and are done. Otherwise prescribe any one of the three positions
to be the singleton. Delete its edge at z_i and negate one remaining
entry of the length-two row at z_i. Among the two retained choices
at z_i at least one has both ordinary matching signs as just proved.
The signed signs still vary. Thus we can make those two port labels
equal while all other rows are nonconstant. By the exclusion of
constant P, the prescribed position is the singleton. This proves
the assertion, including the freedom to permute the two palettes
and the labels in each.

## 3. When an X test fails

Suppose the X test at k fails. Then S_i and S_j are the same
singleton. The set S_k has both signs, since otherwise the sign
would depend only on the choice at y and H would be det-extremal.
In particular the X tests at i,j pass. Assume their Y tests both
fail.

All three V sets are then singletons. For example, if V_j or
V_k were nontrivial, failure of the Y test at i would give the
sign variation of Section 2 in that piece with a fixed crossing,
contradicting constancy of S_i. The Y test at j gives the rest.

Delete y,x_i. Its matching digraph for the test at i is now
strong by the description of V_i. The unsigned matching signs
are constant, as are the signs after flipping one remaining
incidence at each of x_j,x_k. Hence every alternating cycle for
the chosen matching contains an even number of flipped edges.
In fact the two flips form a cut modulo two. For detail, contract
the matching, putting on each arc the mod-two sum of the flip
indicator of the off-diagonal entry and of its row's matched entry.
All directed cycles have sum zero. In a strong digraph this gives
vertex potentials by path sums from a root, since two paths to
the same end can be closed by the same path back. Use these as
potentials on the columns and add the matched flip to obtain each
row's potential. On each edge the flip is the sum of its endpoint
potentials modulo two.

It follows that H minus the closed neighbourhood of y is
disconnected. Otherwise its potentials are constant, since no
flip remains on it. But the two remaining edges of x_j have
different flip indicators and both go to that graph.

There are just six edges into the remaining graph, so it has two
components, each with a three-edge cut. Each component has one
link to each of x1,x2,x3. A singleton component can be left in place and contributes a constant sign factor. In the closure of each larger component the sign
is constant for each choice at the cap vertex. In fact fixing y's
edge to x_i lets the component use either of the other two choices,
and fixing the edge to x_j covers the remaining choice. In each
case hold the matching on the other component fixed and use
constancy of S_i or S_j. Thus every such closure is det-extremal by
the one-vertex sign lemma. Collapsing the two components yields
K3,3. Its two matchings with y matched to x_i have opposite
signs, and by the product rule this is also true after restoring
the two components. The contradiction proves this case.

## 4. A Pfaffian brace with a marked vertex

We may now assume that the X tests all pass and the Y tests all
fail. Collapse the three shores V_i simultaneously. Denote the
three neighbours of y in the resulting graph D by u_i, using x_i
itself for a singleton shore. This operation preserves simplicity,
bipartiteness and 3-edge-connectivity. In particular there are no
edges directly between the three shores, since all their outward
incidences start in X. No nontrivial three-edge cut of D crosses
an edge at y, by maximality of V_i.

D has a Pfaffian signing supported on edges incident to y or its
neighbours. In fact for each i put signs on the two edges at u_i
other than u_i y as follows.

* For a singleton shore keep its one flipped incidence, with
  positive sign on the other edge.
* For a nontrivial shore take the two signs of the matchings in
  L_i with the corresponding choices at z_i, computed after the
  one flip at x_i. These signs are well defined by Section 2.

For each k, restrict attention to matchings choosing yu_k. In
the graph with only V_k collapsed the signs after the two flips
are constant on these matchings by Section 1. Substitution of
the other two pieces contributes exactly the signs specified
above, up to fixed factors, by the product rule. Consequently in
D the signs after the specified changes depend only on the edge
chosen at y. Assign signs to the three edges at y to make all
signed matching signs the same.

If D has any remaining nontrivial three-edge cuts, collapse the
sides away from y until none remain. Each collapsed piece is
det-extremal when capped. Indeed the piece excludes all neighbours
of y, so there is no signing change on its internal edges. For a
fixed crossing choice keep the outer matching fixed. The sign of
the inner matching must be constant, so the one-vertex sign lemma
applies. By the product rule the signing descends to the smaller
graph, retaining signs on the edges that meet the collapsed piece.
At every step cuts lift and therefore none cross an edge at y.
If a piece contains an earlier collapsed vertex, restoring it still
gives a det-extremal closure by the product rule. Thus the original
pieces away from the closed neighbourhood of y can all be handled
by R.

The result is a Pfaffian cubic brace C with vertex y, in which
**every square meets the closed neighbourhood of y**. Indeed a
square avoiding it has no signing change and its two opposite
edges extend to a perfect matching, so flipping the square would
reverse the signed matching sign.

We claim that the only possibilities for C are

1. the Heawood graph,
2. the cube, and
3. the tri-sum of three cubes along a square, with y one of the
   four shared vertices.

Here is a proof using [Ye and Zhang, Theorem 8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i4p37/pdf#page=8)
as in [BIPARTITE.md](BIPARTITE.md). In a planar cubic brace all
squares are faces and there are at least six. At most three are
incident to y and at most one further face at each neighbour can
avoid y. Hence all six of those faces must be squares. The three
neighbours are joined in pairs through the three opposite corners
of the faces at y. These corners are distinct, since two faces
at y cannot use the same second edge at a common neighbour.
The three remaining square faces force the remaining neighbours
of these corners to be the same vertex. This gives the cube.

Now suppose the brace is nonplanar and different from Heawood.
Use its final tri-sum. Each piece contains a square disjoint from
the common square by Section 2 of BIPARTITE.md. If y were in
one interior, the other two such squares would avoid the closed
neighbourhood of y. Hence y is a common vertex and has one
neighbour in each interior. In each piece every square disjoint
from the common square must contain that particular neighbour.

No piece can itself be a tri-sum. In a tri-sum any surviving
square uses the interior of only one of its three factors. Otherwise
it would consist of two length-two paths through two interiors
between the same two shared vertices, since the four shared
vertices are independent. In one factor the two endpoints would
have all three neighbours in common, two in its gluing square and
one on the interior path. This is impossible in a Pfaffian cubic
brace. Two such vertices with their three neighbours give a
nontrivial three-edge cut unless the graph is K3,3, which is not
Pfaffian. For K3,3 the product of the six permutation signs is
negative and each incidence is used twice, so no signing works.
It follows that in a piece itself built by tri-sum, two disjoint
interior squares from its other two factors avoid the specified
common square. They cannot both contain the one required neighbour.

The three pieces are therefore planar, since none contains a
square if it is Heawood. In each such piece at most five square
faces meet the common square. At its neighbour of y outside the
square only one face can avoid the common square. Thus all five
faces meeting the common square are squares. In particular the
four external neighbours of the square are joined cyclically by
the opposite edges of those four adjacent faces. They are distinct,
since a common external neighbour of opposite corners would again
give two vertices with all neighbours in common. This is a cube
and proves the claim.

## 5. The finite boundary check

At each vertex keep the three ordered pairs of colours on its
incident edges, the vertex's own end first. Across an edge the
two ordered pairs must be reversals. In addition to T, R and U
above, the triangle at y has its own three colours 0,1,2 in order,
with opposite colours among these three and different across
each edge. One can prescribe this order by palette symmetry.

Each u_i can use T or can use U with every singleton position,
in the sense that at least one of these two options is guaranteed
by Section 2. At every remaining vertex use T if unchanged and
R if it represents a det-extremal substitution. Check every
combination of these guarantees. There are eight choices at the
three neighbours and two choices at each remaining vertex apart
from y. In the cube only, skip the assignment with T everywhere
apart from y. If any of its neighbours is actually a nontrivial
pole permitting T, Section 2 gives U for at least one specified
singleton position there. Check the three possible positions at
each of the three possible neighbours, leaving all other vertices
ordinary. If none is nontrivial, that omitted assignment represents
the bare cube, the stated exception.

The [state checker](verification/expansion.py) verifies the
following positive witnesses by direct tests at the two ends of
every edge and by the local rules above.

| Core | Cases |
|---|---:|
| Cube | 8 times 16 minus 1 plus 9 = 136 |
| Heawood | 8 times 1024 = 8,192 |
| Three cubes | 8 times 4096 = 32,768 |

The cube is vertex-transitive. For Heawood one can take the
incidence graph of nonzero vectors in the three-dimensional
binary space with nonzero linear forms, adjacent at evaluation
zero. Invertible linear maps act transitively on each side and
the usual dot product gives a duality. In the tri-sum a cyclic
rotation of the gluing square extends to all three cubes.
Thus one choice of y per core suffices. The small program represents
a possible local state by three of the twelve ordered distinct
colour pairs, propagates compatibility across edges and branches.
Only the direct verification of complete witnesses is needed for
this part of the proof.

After substituting the poles each old edge still presents exactly
the required colours to both sides. The inserted triangles,
ordinary vertices and all substituted pieces therefore satisfy
both colouring requirements. This finishes the 3-edge-connected
case.

## 6. Two-edge cuts

As in Section 4 of BIPARTITE.md, strip adjacent ports until two
simple end poles remain with zero or more rungs between them.
Every unexpanded end has X,L,R from its bipartite closure. It
also has I or H by the single-subdivision theorem on its closing
edge, since the subdivision presents the same external colour
to both ports. Any number of ordinary rungs preserves L,R and
the property of having I or H, by the cap table of PROOF.md.

If y belongs to an end pole, expand it in the closure and apply
induction on order. In case of success that end still has X,L,R,
so L and R suffice to join the two sides. In the cube case the
expanded end is B minus an edge, hence has I and T by the finite
checks of PROOF.md. Absorb the rungs on the opposite side and
match I with I or T with H.

Finally y may itself be on a rung. Absorb all the other rungs
into the two ends. List the two ports on each side with the one
facing the expanded vertex first. Give the triangle colours 0,1,2
where the first two face left and right respectively. Give the
ordinary rung vertex colour 0. Take the right ports to have
colours (0,2) if using I on the left and (0,3) if using H there.
Give the left ports colours (1,1) and (1,2) respectively. Both
choices use L on the right, and the ordinary rung vertex sees
exactly two colours. This completes the proof.
