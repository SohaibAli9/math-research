# An independent set with edges and claws outside it

**Theorem.** Suppose a finite simple cubic graph G has an independent
set S such that every component of G minus S is K2 or K1,3. Then
G has a 2-homogeneous four-colouring constant on S. If G is connected
and bridgeless and all the components outside S are K2, subdividing
any one edge also gives a partial 4-solution.

The K2 case is the [dominating induced matching](https://arxiv.org/abs/1408.6196) partition. It requires every vertex outside S to have exactly two
neighbours in S. Allowing isolated vertices outside S in this statement
would be false. For example, F2 and F3 of [PROOF.md](PROOF.md)
admit that relaxation and have no solution with any palette.

## Translation to a graph with grouped edges

Call each vertex of a K2 and each leaf of a K1,3 a leaf for this
construction. Its two neighbours in S are distinct. Make a loopless
cubic multigraph D on S with one edge for each leaf joining its two
neighbours in S. Partition the edges into groups of size two or
three according to the component of G minus S that supplied them.
The edges of a group need not be adjacent or even in the same
component of D.

We seek a label x_e in the field of three elements on each edge e
such that

1. the sum at each vertex of D is nonzero,
2. the two labels in each pair differ, and
3. the sum in each triple is nonzero.

A triple over this field has nonzero sum precisely when it contains
two distinct values. Use the labels as the leaf colours and the
fourth colour on S. At a claw centre use the field colour missing
from its leaves. The conditions make this proper. Every leaf sees
the fourth colour and a single field colour. All the remaining
neighbourhoods work by the sum conditions.

## Moving one violation

Suppose these conditions are impossible and take an inclusion-minimal
impossible subfamily. Each variable appearing in it must occur in all
three of its conditions. Otherwise remove the one or two conditions
on it, satisfy the rest and assign the variable last, avoiding at
most two forbidden values. Thus one may restrict to a union of
components of D closed under grouping, with all conditions on those
edges still present.

Use one linear form per condition, either a sum or an ordered
difference. At an edge e the coefficients in the two endpoint forms
are 1. In its group form the coefficient is 1 or -1. Normalise a
form incident to e by dividing by the coefficient of x_e. Adding
δ to x_e adds δ to each of the three normalised values.

By minimality we can start with one prescribed condition failed and
all others satisfied. Call the failed condition the defect. At every
edge e incident to the defect, the other two normalised values must
be opposite. If they agreed, some nonzero δ would make all three
values nonzero. We may therefore transfer the defect to either of
those two conditions by choosing δ to negate its current value.
The third value changes sign. No other condition changes.

Write y_v for the sum at a vertex of D. In particular we may move
a defect at u along any edge e = uv to v. This replaces y_u by
-y_v, makes y_v zero and negates the group form for e. These moves
work successively along any walk.

## Cycles force a bipartition

Consider a cycle of length k, allowing two parallel edges for k = 2.
Start a defect at a vertex on it. In traversal order let the remaining
nonzero vertex sums on the cycle be s_1,...,s_{k-1}. One full tour
returns the defect to its start and transforms the list into

    (-s_2, ..., -s_{k-1}, s_1).

For k = 2 the list has one entry and is unchanged. After k-1 tours
each entry has made the full rotation, acquiring factor (-1)^(k-2).
On the other hand, let b count the cycle edges in the group of the
first traversed edge. Its group form changes sign b times per tour.
At the start of each tour that form, normalised for the first edge,
is the negative of the first list entry. Hence

    (-1)^(k-2) = (-1)^(b(k-1)).

An odd k is impossible. For even k, b must be even. Any cycle edge
can be taken first. Thus D is bipartite, and every group meets
every cycle evenly.

Each component of D is a cubic bipartite multigraph and hence
bridgeless. Across a bridge, the difference between the sums of
degrees in the two parts on one shore would be one in absolute
value and divisible by three. Each edge therefore belongs to a
cycle. Every group meeting a component has at least two edges in
it and consequently lies wholly in it. The minimal impossible
system thus uses just one component. From now on D is connected.

## Rigidity of a single defect

Give D bipartition signs σ_v in {1,-1} and put d_v = σ_v y_v.
A move along an edge just swaps the zero with the next d value.
For a defect at r the **other d values are all identical**. Indeed,
on every cycle through r a full tour preserves every group form
by even intersection. Thus the value at the first neighbour is
unchanged. Repeated tours rotate the whole list of nonzero d values
on the cycle through that first position, so they are equal.

For D of order at least four, deleting any vertex preserves
connectivity, since a cut vertex in a bridgeless cubic multigraph
is impossible. Every edge away from r lies on a cycle through r.
For example subdivide that edge and use the two internally disjoint
paths from r to its subdivision vertex by the vertex form of
Menger's theorem. Subdivision preserves 2-connectivity here.
Connectivity of D minus r now proves the assertion. For two
vertices there is only one nonzero entry.

Suppose D has at least five vertices. Fix any group and one of its
edges e = uv. Start the defect at u, writing s for the common
nonzero d value. Move it to the group by changing x_e. The values
at u and v now both equal -s, while all others are s. Indeed the
normalised group value was -y_v, so the change adds y_v to both
endpoint sums. At any other edge in the group its endpoint sums
must be opposite, so its endpoint d values coincide. It cannot
share just one endpoint with e. If it is disjoint from e, transfer
the defect via this other edge to one of its endpoints. This leaves
three entries -s, one zero, and at least one s, contradicting
rigidity. Therefore all members of every group are parallel.
A loopless cubic graph in which every edge has a parallel mate can
only have components consisting of two vertices and three edges.
This contradicts the assumed order.

## Small components

On two vertices the three edges form one triple. Labelling just
one edge 1 and the others 0 works. On four vertices the connected
cubic bipartite multigraph is a four-cycle with two opposite sides
doubled. This follows by the row and column sums of its 2 by 2
biadjacency matrix. The six edges are grouped into three pairs or
two triples. The two edges of each doubled side must be in the same
group by their two-edge cycle. They cannot form a pair. With a
defect at one endpoint their normalised group values must both
be the negative of the sum at the other endpoint, whereas the two
coefficients of a difference are opposite. For two triples, each
contains one doubled side. Label one edge on each doubled side 1
and the rest 0. This satisfies all the conditions. The contradiction
proves the theorem on grouped edges.

## Construction and a useful extension criterion

[verification/grouped.py](verification/grouped.py) implements the
argument as a constructive algorithm when S is given and G is
connected. It first removes one condition and peels variables touched
by removed conditions. Connectivity propagates this to all variables.
In reverse order each variable has at most two forbidden values.
At a single failure it tries a repair before every transfer.

A spanning forest with parity bits for length and group incidence
finds a cycle violating one of the parity requirements when one
exists. Fundamental cycles suffice since the tests are linear over
the two-element field. Repeating the tour must then encounter a
repair. In the remaining case D is connected, bipartite and
bridgeless. If the nonzero signed sums are not constant, take a
cycle through the defect with two unequal signed sums. If two
neighbours already differ, link them avoiding the defect. Otherwise
pass through a vertex of the opposite sign using two disjoint paths.
Repeated tours again force a repair. In the constant case transfer
to a group containing nonparallel edges and back as in the proof.
The cases of order at most four are checked directly. The algorithm
does not search for the initial independent set.

The cycle argument also gives a way to extend some partial colourings.
Allow D to have arbitrary positive vertex degrees and the vertex
sums to include fixed field constants. Permit singleton groups that
just forbid a fixed value, as well as pairs and triples. Consider
the incidence graph between the variables and the conditions.
If every component contains a cycle of D of odd length or of length
at least six, or a cycle of D meeting a group oddly, the system is
soluble. Indeed a minimal impossible subfamily still contains every
condition in any component it touches. The tour test still applies.
On an even cycle of length at least six, tours preserve all group
values, so the signed sums along that cycle away from a defect on
it are constant. Use a group meeting the cycle. It contains two
cycle edges by parity. Transferring from one of those edges to the
group and back through the other gives the same contradiction on
this cycle alone as in the rigidity argument.

For example, one can precolour some entire components of G minus S
with field colours, respecting their neighbourhoods when S gets
the fourth colour. A path with at least two vertices or an even
cycle admits an alternating two-colouring for this purpose.
If the remaining components are edges or claws, the precoloured
neighbours contribute fixed terms at S. Check separately any vertex
of S with no uncoloured neighbour. The criterion just proved then
applies to the remaining equations when its cycle hypothesis holds.

## One subdivision when the groups are pairs

If the subdivided edge is in G minus S, give the subdivision a
field colour different from both endpoint labels. The ends still
see the fourth colour and one field colour.

Otherwise write e for the leaf on the chosen edge, u for its
neighbour on that edge, v for its other neighbour in S and f for
its matching partner. Modify only the sum at u by replacing the
occurrence of x_e with x_f. This models giving the new degree-two
vertex the colour of f. The pair inequality still ensures properness
and e still sees exactly two colours.

In a minimal impossible subfamily every present variable must
again occur in at least three conditions. A repeated occurrence
in a single sum has coefficient two, still nonzero. Variable
x_e occurs only twice, so neither the sum at v nor its pair
condition can be present. With these removed, every other variable
occurs in at most three conditions, including x_f. An omitted sum
therefore forces the omission of every remaining variable incident
to it, and an omitted variable forces the omission of all its
conditions. Starting at v this reaches everything. Indeed, the
incidence graph retaining the other matching edges as links between
variables and the original edges to S is G minus the vertex e,
which is connected. A cut vertex in a connected cubic graph would
give a bridge because one of the resulting components would have
just one edge to it. The additional occurrence of x_f at u cannot
damage connectivity. This proves the claimed extension.
