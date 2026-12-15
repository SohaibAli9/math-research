# A limitation of fixing the singleton neighbours

**Theorem.** For every positive multiple d of three there is a
connected bridgeless non-bipartite simple cubic graph with a
three-colour solution and another solution c with these properties.

1. The colouring c uses d+2 colours. Every solution with the same
   singleton neighbour at every vertex needs at least d+2 colours.
2. Starting at c, any sequence of steps that each interchange two
   colour names on an arbitrary subset of vertices, with a solution
   at every step, preserves the singleton choices. Fresh names are
   permitted.
3. Any different solution, even over an enlarged palette, differs
   from c at at least d vertices.

This **does not refute Problem 5.1**. It shows why finding one
feasible choice of pairs and then colouring its quotient cannot
by itself prove the four-colour bound. Even a method using
solution-preserving two-colour switches can get stuck.

## Construction

Let B be a connected simple bipartite (d+1)-regular graph of girth
at least d, carrying a vertex label h in {0,...,d+1} such that each
vertex and its neighbours together have all d+2 labels.

To obtain B, start with the complete bipartite graph on two sets
of d+2 vertices minus the matching of equal labels. To increase
the girth, replace each vertex v by (v,z) for all binary vectors z
indexed by the current edges. For an edge e = uv join (u,z) to
(v,z+e), where the added vector has one at e and zeros elsewhere.
Take a connected component, retaining the old vertex labels.
Projection is bijective on neighbourhoods. A cycle projects to
a closed walk without immediate backtracking, using each traversed
edge an even number of times. Its support contains a cycle, so its
length is at least twice the old girth. Iterate finitely often.

For each edge i = LR of B (left endpoint L, right endpoint R) make
a ring of length 2d with consecutive vertices

    X(i,0), Y(i,0), X(i,1), Y(i,1), ..., X(i,d-1), Y(i,d-1).

At a left vertex of B, its d+1 incident edges are indices for
d+1 rings. Between every two of these rings add one edge joining
two X vertices. Use the d X positions of each ring exactly once.
At a right vertex do the same with Y positions. The assignment
of positions is specified below.

The resulting graph G is simple and cubic. Its ring adjacencies
form the line graph of B, which is connected. Every link between
rings lies on a cycle using a third ring at the same endpoint of B,
so there is no bridge. In a bipartition the X positions of each
ring would be on a common side. Three rings at a left vertex would
then have to be pairwise on opposite sides, which is impossible.

## Two colourings

For ring i = LR put c(X(i,r)) = h(R) and c(Y(i,r)) = h(L).
At X the two neighbours on the ring have label h(L). The remaining
neighbour has label h(R') for a different edge LR' of B. These
are distinct and both avoid h(R). The Y argument is symmetric.
The singleton edges are exactly the links between rings.

The d positions at any ring can be assigned so that opposite ends
of every link have **different indices modulo three**. Work within
the clique of d+1 rings at one endpoint of B. Split the d incidences
at each clique vertex into arbitrary triples. Build a bipartite graph
on these triples and the edges of the clique, using incidence as
adjacency. Its degrees on the two sides are three and two. It has a
proper three-edge-colouring. Indeed, add dummy vertices and edges
to make a cubic bipartite multigraph with parts of equal size, and
remove perfect matchings successively by Hall's theorem. For each
ring this gives d/3 incidences of each colour, and the two incidences
on each link have different colours. Assign positions of the
corresponding residues. Do this separately for all cliques.

Now give X(i,r) colour r modulo three and Y(i,r) colour r+2 modulo
three. The two ring neighbours already give both colours other than
the vertex's own, and the links are proper by construction. Thus
three colours suffice.

## Why recolouring is obstructed

Call the d X vertices in one ring a fibre, and likewise its d Y
vertices. With the singleton choices fixed, consecutive X positions
must have equal colours by the condition at the intervening Y.
All vertices of each fibre therefore have the same colour. The
d+1 X fibres at a left vertex must have distinct colours, and any
Y fibre of those rings must avoid all these colours. Indeed it
must differ from its own X fibre by properness and from the other
X fibres by the singleton condition at its own X vertices. This
gives the lower bound d+2, attained by c.

In every solution with these singleton choices the d links out of
the intervening Y vertices of one ring go to Y fibres at the same
right vertex. The d far ends have pairwise distinct colours, all
different from the X fibre's colour. The symmetric statement holds
for a Y fibre.

Suppose a step interchanges colours a and b on some subset, taking
one solution to another. In an X fibre of initial colour a, each
consecutive pair must be changed together unless the corresponding
far end had colour b. Otherwise the new pair would have colours a,b
and the far end a third colour. At most one pair is exempt. Removing
one equality from a cycle still connects the fibre, so the step is
uniform on the fibre. This works for either switched colour and both
kinds of fibre. Therefore every ring pair remains equal. Since the
new colouring is a solution, its third neighbour is still the
singleton. Induction proves assertion 2.

Finally suppose a solution differs from c on a nonempty set of
fewer than d vertices. Each affected fibre still has an unchanged
position. In such a fibre divide the changed positions into maximal
consecutive runs of the same new colour. If there are m such runs,
there are at least m+1 transitions between different colours around
the fibre, counting the boundary with an unchanged run. At each
transition the corresponding far end must have one of the two new
endpoint colours, by the condition at the intervening vertex.
If no far end changed, its colour cannot be the original fibre
colour. Each changed run can then account for at most one transition,
because the original far-end colours are distinct. This is impossible.

Thus every affected X fibre points to an affected Y fibre in a
different ring at the same right vertex. Each affected Y fibre
points to an affected X fibre at the same left vertex. Following
these arrows yields a directed cycle among affected fibres. The
successive ring indices form a closed walk in B, switching endpoints
of each edge and never immediately reversing. It contains a cycle
of B and therefore has length at least d. This requires at least
d affected fibres, proving assertion 3.

[verification/recolouring.py](verification/recolouring.py) gives
explicit instances for d = 3 and 6 and checks both colourings as
well as the local hypotheses used in the obstruction.

## Large girth and large cyclic edge-connectivity

The three obstructions to recolouring above persist at arbitrarily
large girth and cyclic edge-connectivity. More precisely, given
positive integers g and k, take d a sufficiently large multiple of
three and choose the link positions so that the graph has girth
at least g and no cut of fewer than k edges separates two subgraphs
both containing cycles. The graphs can also be taken 3-edge-connected.

Put h greater than both g and k + k squared. Choose d at least
2k+3, with d/3 greater than the number of vertices in any ball
of radius h+2 in a cubic graph. The elementary bound
1 + 3(2^(h+2)-1) suffices. Use the same initial construction.
If the current girth is l less than h, take an l-cycle and one
of its links xy. A ring has length 2d so the chosen link exists.
There is an x' in the same fibre as x, at the same residue modulo
three and farther than h+2 from x. Let x'y' be its link. Replace
xy and x'y' by xy' and x'y. This exchanges the link positions at
one ring, preserving all the requirements on positions, including
the residue condition.

The pairs {x,y} and {x',y'} were farther apart than h. A new
cycle of length at most l cannot use just one new link. If it
uses both, its old paths must join x to y and x' to y', since
the alternative connects the distant pairs. Each old path has
length at least l-1 by the old link and the old girth. So the
new cycle has length at least 2l. Thus we lose a shortest cycle
without gaining one of that length or shorter. Repeating finitely
often gives girth at least h. No other part of the proof depended
on the arrangement of positions.

The initial bipartite graph B can be taken vertex-transitive.
The complete bipartite graph minus a matching of equal labels is
vertex-transitive, and the binary-vector lifting used here preserves
this property. Each base automorphism lifts by permuting the edge
coordinates, and translations of the binary vector act transitively
over every base vertex. A resulting automorphism taking a specified
vertex to another one in its component preserves that component.

For completeness a connected vertex-transitive graph of degree
r has edge-connectivity r. Take a smallest nonempty shore W of
a minimum cut. It has at most half the vertices. Distinct images
of W under automorphisms are disjoint, since otherwise the cut
inequality for intersection and union gives a smaller shore of
a minimum cut. The setwise stabilizer of W therefore acts
transitively on W. If each vertex there has p internal and q
external edges, q is positive and the cut size is
|W|q at least (p+1)q at least p+q, as claimed.

Consider a cut of size less than k in G. Each ring meeting both
sides uses at least two cut edges, so there are s fewer than
k/2 such rings. The unsplit rings are all on one side. Indeed
deleting the s corresponding edges of B leaves B connected.
At each endpoint of B the remaining ring clique has at least
d+1-s members, so its links cannot be disconnected by fewer
than k deletions. This connects the unsplit rings along the
line graph of the remaining B. On the other side, every vertex
has a link, and there is at most one link between any pair of
rings because B is simple. Thus that side has at most
k + s(s-1) vertices, less than h, so cannot contain a cycle.
This proves the cyclic cut assertion. Taking k at least three
also excludes cuts of size one or two, since a nonempty forest
in a cubic graph has at least three edges leaving it.
