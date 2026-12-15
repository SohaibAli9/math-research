# One subdivision in a cubic bipartite graph

**Theorem.** Subdivide any one edge of a finite simple cubic bipartite
graph H. The result has a proper colouring with at most four colours
such that every vertex of degree three sees exactly two colours.

Equivalently, **inserting a diamond on any one edge of H gives a
2-homogeneous four-colourable cubic graph**. This follows by the
diamond rule of [PROOF.md](PROOF.md). The graph with the diamond
is non-bipartite. The inserted degree-two vertex in the subdivision
version has no neighbourhood constraint.

We use two existing results.

* [Hao, Liu and Romaniello](https://arxiv.org/pdf/2611.16649)
  (HLR), Theorem 1.1, give a 4-solution of every cubic bipartite
  graph. A special case of their Lemma 3.5 and the characterization
  in their Section 3.1 is important here. If L is a 3-connected
  det-extremal cubic bipartite graph and z is any vertex, prescribe
  colours on the three ports of L minus z and at the three external
  ends. With a palette of three, any such prescription works if
  opposite colours across each edge differ and the port triple has
  exactly two colours. It need not use the same external colour at
  the three ends.
* [Ye and Zhang](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i4p37/pdf#page=8),
  Theorem 8, give the cubic version of the Pfaffian brace theorem.
  A Pfaffian cubic brace is the Heawood graph or can be obtained
  from planar cubic braces by repeated tri-sums. In a tri-sum
  three smaller cubic braces are joined along a common square, all
  four edges of which are deleted. The three interiors are disjoint.

We first prove two facts about matchings. The proof of the theorem
follows in Sections 3 and 4.

## 1. Binary labels and signs

Write a bipartite graph as a matrix with rows Y and columns X. A
perfect matching is a permutation between the two parts and has its
permutation sign, up to a common factor from ordering the parts.
A graph is *det-extremal* if all its perfect matchings have the same
sign. In a signed matrix each nonzero entry also has a sign, and we
multiply the permutation sign by the product of the selected entry
signs. A Pfaffian signing makes these signed matching signs all the
same.

Fix a perfect matching, identify its matched pairs with indices and
write i for the column matched to row i. Direct an arc i to j for
each off-diagonal entry in row i and column j. The digraph is strong
if the bipartite graph is connected and every edge is in a perfect
matching. Indeed every arc is on a directed cycle, by taking a
matching through that edge and comparing the two permutations.
The underlying undirected graph is connected.

**Binary criterion.** In this strong case, binary column labels
can make every row nonconstant, with a negative entry reading the
complement of its column label, exactly when there are two different
signed matching signs.

To see this, on each arc i to j ask that row i read the matched
entry and entry j differently. In signs +1 and -1 this asks that
the two labels have ratio minus the product of the two entry signs.
The requests on a directed cycle are consistent precisely when the
product of these ratios is +1. Switching the matching around a cycle
of length k changes the permutation sign by (-1) to the power k-1.
Consequently consistency is equivalent to changing the signed
matching sign. A matching of the opposite sign exists exactly when
one of the cycles in a permutation comparison changes the sign.

Given such a cycle, satisfy its requests and then let every other
index point one step closer to the cycle along a shortest directed
path, assigning labels outwards. Conversely, if every row reads two
labels, choose one satisfied request per row. Following these arcs
gives a consistent cycle. This proves the criterion. In the unsigned
case the consistent cycles are the even ones. The construction also
works without strong connectivity if every vertex can reach a chosen
consistent cycle.

## 2. A sign depending on just one vertex

**Lemma.** Let L be a simple 3-edge-connected cubic bipartite graph.
If the sign of each perfect matching depends only on the edge it
uses at one fixed vertex z, then L is det-extremal.

Every cubic bipartite graph decomposes into perfect matchings by
Hall's theorem. A nontrivial three-edge cut in L, with more than
one vertex on each shore, has three distinct endpoints on each
side. Indeed, two incidences at one vertex of a shore would give
a smaller cut on removing that vertex. Also the three endpoints
on each shore are in one part of the bipartition, since the
difference between the numbers of outgoing incidences of the
two parts is divisible by three. Cap each shore by a new vertex
joined to its three ports. These smaller graphs are simple cubic
bipartite and 3-edge-connected, since any smaller cut lifts to L.
Each perfect matching uses exactly one cut edge by the part sizes.
It corresponds to two perfect matchings of the caps with matching
choices of the cut edge. Its sign is their product up to a fixed
factor independent of those choices. Indeed in their disjoint
union switch the two edges meeting the cap vertices to the chosen
crossing edge and an edge between caps. That transposes two images,
after which deletion of the fixed cap pair changes the sign by a
fixed factor.

Induct on order. If there is such a cut, put z on the first shore.
Fix the matching on the first cap for any given choice of crossing.
All matchings of the other cap with that choice have the same sign,
by the hypothesis, even if z itself is a port. By induction the
second cap is det-extremal. It follows by the product rule that
the first cap again satisfies the hypothesis at z. Induction there
and a second application of the product rule finish this case.

In the absence of such a cut L is a brace, meaning that any two
independent edges extend to a perfect matching. Indeed if a
nonempty set of at most |X|-2 columns has only one more neighbour
than its size, the set and its neighbourhood form a nontrivial
three-edge cut. Equality of the two sizes is excluded by regularity
and connectivity. Hence removal of the endpoints of two independent
edges leaves Hall's condition. The assumed dependence gives a
Pfaffian signing, by assigning the three signs at z to cancel the
three possible matching signs.

The Heawood graph is det-extremal by the characterization cited by
HLR. Any other Pfaffian cubic brace has a square disjoint from z.
Here are details of this last consequence of the tri-sum theorem.
In fact each such brace has two vertex-disjoint squares, and for
every given square there is one disjoint from it. In a planar
cubic brace Euler's formula gives at least six square faces, since
all other faces have length at least six. Any square is facial,
since nonempty interiors on both sides would each need at least
three outgoing edges, with just four available. At most four other
faces meet it, since at a cubic vertex intersecting faces share
an edge. This proves both properties in the planar case.
In a tri-sum, each of the three pieces contains the common square,
so none is Heawood. By induction each has a square disjoint from
that common square. These three squares survive and are disjoint.
A new square can meet interiors of at most two pieces, since the
pieces communicate only through the independent set of four shared
vertices. Thus at least one of the three surviving squares is
disjoint from any given square.

In a brace, two opposite edges of a square disjoint from z extend
to a perfect matching. Flipping the square reverses the sign
without changing the choice at z. This contradiction proves the
lemma.

## 3. The 3-edge-connected case

Take the selected edge xy with x in X and y in Y. Put r,s for the
two other neighbours of y, and a,b for the two other neighbours of
x. Write t for the new subdivision vertex. Assume H is connected
and 3-edge-connected. It is also 3-vertex-connected. For example,
after deleting two nonadjacent vertices each component needs three
attachments, so a separation would give two components with three
attachments each. One deleted vertex sends at least two edges to
one component, yielding a cut of size at most two on adding it to
that component. Adjacent deleted vertices have only four edges
available in total. A single cut vertex is excluded in the same way.

For any perfect matching of H, the digraph of Section 1 has at
least two arcs going each way across any nontrivial partition.
The corresponding cut of H has at least three edges, and outgoing
and incoming arc counts agree by regularity. Thus H minus the edge
xy has a strong matching digraph. Use a matching avoiding xy and
delete the one corresponding arc. This also applies with the two
parts interchanged.

**Case 1. The matchings avoiding xy have both signs.** The binary
criterion on H minus xy gives either part labels making all opposite
rows nonconstant, including its row of length two. We claim that on
at least one part we can instead make the length-two row constant
while keeping all other rows nonconstant. To ask for that, negate
just one of the two entries of this row. If neither part allowed
it, both signed matrices would have constant signed matching sign.
The original signs of matchings avoiding xy would then be determined
by whether y chooses r or s, with opposite signs in the two cases,
and also by whether x chooses a or b, again with opposite signs.

All four combinations of choices occur. To prove this take a matching
containing xy and delete its index v from the digraph. The remaining
digraph has just one source strong component and just one sink strong
component, possibly the same. A source must receive both arcs from
v, and a sink must send both arcs to v, by the cut bound above.
Thus each successor of v can reach either predecessor of v without
using v. Switch matching on the directed cycle that leaves by one
chosen arc and returns by the other. The intermediate path may have
length zero. This proves the claim by contradiction.

Interchange parts if necessary. Give X labels 0,1 making r and s
equal and all other rows nonconstant. Give Y labels 2,3 making all
its opposite rows nonconstant, including the pair a,b. Give t the
label in 2,3 other than the colour of y. Then x sees both 2 and 3,
and y sees the common colour at r,s and the colour at t. All edges
are proper and the other neighbourhoods are unchanged.

**Case 2. The matchings avoiding xy have just one sign.** Take a
matching containing xy and again delete its index v from the
digraph. Let T be its unique sink strong component.

If T contains an even directed cycle, all remaining indices can
reach it. Apply the binary construction to the matrix with row y
and column x deleted. This gives labels 0,1 on X minus x making
every row other than y nonconstant even with x absent. The labels
of r and s must agree. Otherwise assigning x either label gives a
binary solution for H minus xy, contrary to its constant matching
sign. Give x the common label of r,s. On Y use 2,3 to make a,b
equal and every opposite row other than x nonconstant. This is
possible by negating one entry of the pair as in Case 1, since
both choices at x occur and their original signs agree. Give t
the label in 0,1 other than the colour of x. This is proper, and
both x and y now see exactly two colours.

Suppose T contains no even directed cycle. All perfect matchings
on its matched pairs have one sign by the permutation comparison.
If T is the whole remaining digraph, all matchings containing xy
therefore have one sign. Combined with the case assumption, the
sign in H depends only on the choice at x, so H is det-extremal
by Section 2.

Otherwise the matched pairs of T together with x give a shore
of a nontrivial three-edge cut. Indeed T sends its two outgoing
arcs to v, i.e. the two edges to x, and has two incoming arcs.
The third cut edge is xy. Cap this shore by a new vertex z,
giving L, and the other by w, giving K. In L the matchings
choosing xz have one sign, by the assertion about T. For each
of the other two choices at z the sign is also fixed, by fixing
a matching with that choice in K and using the product rule and
the assumption on matchings avoiding xy. Thus L is det-extremal
by Section 2.

Both possibilities admit the following extension. When there is
a cut, use a 4-solution of K by HLR and put its colour at w on t.
Replace w by L minus z, joining the two unmarked edges as before
and passing the marked edge through t. The three exterior colours
seen from the ports are the two old unmarked neighbours' colours
and the colour of t. These use at most three labels. Give both
unmarked ports the colour of t and give the marked port a different
label from the same three-colour palette, padding that palette if
necessary. The prescription is proper and uses two port colours,
so the HLR extension applies. No old neighbour of w sees a change.
If H itself was det-extremal, use H minus y as the pole, put 0
on y, 1 on t and prescribe 2,2 at the two unmarked ports and 0
at the marked port x. The exterior triple is 0,0,1. HLR applies
again and y sees 2,2,1. This finishes Case 2.

## 4. Two-edge cuts and a corollary

A connected cubic bipartite graph has no bridge by counting degrees
on a shore. If there is a two-edge cut, strip adjacent ports on
both sides as in Section 3 of [PROOF.md](PROOF.md). This leaves
two end poles joined by two rails, with zero or more pairs of
adjacent vertices forming rungs along the rails. The end poles
have simple cubic bipartite closures. Their two ports lie on
opposite sides by counting degrees.

If the chosen edge is internal to one end pole, apply induction
on order to that closure with the edge subdivided. Otherwise
use unmarked 4-solutions of both closures. In either case the
end poles have boundary patterns X,L,R from [PROOF.md](PROOF.md).
After adding any unmarked rungs from either end they retain L,R
by the cap table. If the subdivision is inside an end pole, join
L to R on the two rails. The two remaining cases even allow L on
both sides. In the following prescriptions a tuple lists the two
port colours on a side in rail order.

* If a rail is subdivided, call it the first rail and absorb the
  unmarked rungs up to that link on either side. Give the ports
  colours (0,1) and (1,0) and give the subdivision colour 2.
* If a rung is subdivided, absorb the other rungs similarly.
  Give the ports on both sides colours (0,1), the two rung
  vertices colours (3,0) and the subdivision colour 2.

These are L on both sides up to relabelling. In the second case
the rung vertices see 0,0,2 and 1,1,2. This proves the induction.
For disconnected graphs apply HLR to the unmarked components.

**Corollary.** Any subcubic bipartite graph with one edge subdivided
has a partial 4-solution. Complete the original graph to a cubic
bipartite graph by taking two copies with reversed parts and joining
each deficient vertex to its copy. Repeat at most three times until
all degrees are three. Apply the theorem to the chosen edge in the
original copy and restrict. Vertices of degree three retain every
neighbour. This also covers any number of diamonds inserted on
edges that become subdivisions in such a bipartite base, together
with one further subdivision, by the diamond rule.
