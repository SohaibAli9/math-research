# Extending the triangle argument to longer paths

**Theorem.** A simple 3-edge-connected cubic graph other than K4
has a 2-homogeneous three-colouring if deleting some disjoint
triangles leaves only paths of order at most five. Single vertices
count as paths. There is no bound on the number of paths.

Use the permutation lemma and the forest selection argument in
[TRIANGLES.md](TRIANGLES.md). In this setting two outside neighbours
of a path endpoint cannot lie in the same selected triangle. That
would give a diamond, separated by two edges unless G is K4. For
the same reason a remaining isolated vertex has neighbours in
three different triangles. We call the vertex of a selected
triangle used by an attachment a slot. Equalities are pairs of
slots, and all other conditions below are nonzero linear forms on
disjoint sets of slots over the field of three elements.

## Local rules

Treat paths of orders one, two, three and direct intertriangle
edges by the earlier rules. In particular a path of order two or
three needs one equality selected from a connected graph on its
incident triangles. In the order-three case no three end slots can
belong to one triangle here.

Describe the first two vertices of a longer path by a triple
(a,b,c). The end has attachments a,b and the next vertex has
attachment c. Describe the other end in reverse order by (e,f,d).
Thus the two internal attachment colours on a four-vertex path are
c,d. A five-vertex path has an extra middle attachment m. We also
write a slot name for its colour.

The **default** choice at either end pairs the inner slot with
one of the two outer ones. After interchanging the names at the
ends as needed this gives a=c and e=d. Require b different from f
for a four-vertex path, and b+m+f nonzero for a five-vertex path.

To verify this, with a=c, the second path vertex can be given colour
b if b differs from a, and otherwise either colour different from a.
Give the end the remaining colour outside a and the chosen colour.
Both vertices now see two colours regardless of the next neighbour,
as long as that edge is proper. At the other end the same rule
applies with e,f. For order four choose the two inner colours distinct.
This is possible since the two forced choices, if both forced, differ.
For order five choose the inner colours so their sum with m is
nonzero. This is automatic if both are forced, and otherwise at most
one choice at a free position fails. Give the middle vertex the
missing colour.

Two further choices will be useful. For an end with attachments a,b,
a specified colour v at the next vertex permits the end to be filled
exactly when v differs from μ = -a-b. This follows by considering
a=b and a different from b separately.

* **Four-vertex alternative.** Pair c=d and require a+b-e-f
  nonzero. Give the two inner vertices the two other colours in
  an order avoiding μ = -a-b and ν = -e-f respectively. This is
  possible since μ differs from ν. Both inner vertices already see
  two colours, and the ends can be filled by the preceding rule.
* **Five-vertex alternative.** Pair c=m, keep e=d at the other
  end and require a+b+f nonzero. Choose the vertex next to the
  e,f end as in the default rule, avoiding μ. This is possible
  because a forced value f differs from μ. The second and middle
  vertices must take the two colours other than c. Order them to
  avoid μ at the second vertex and the chosen neighbour colour at
  the middle vertex. The two forbidden values differ. Now fill
  the first end. The construction also works with the two ends
  exchanged.

## Selecting a forest unless all groups are tight

Make a bipartite incidence graph. One part consists of the selected
triangles. The other part consists of groups requiring a default
equality, one group per two- or three-vertex path and one per end
triple of a four- or five-vertex path. Each edge represents one
slot in a group, with multiplicity allowed. Thus triangle degrees
are at most three, and group degrees are four, five or three.
Within each group the candidate equalities connect its whole
support on the triangle side. A group of degree three offers the
star centred at its inner slot, ignoring loops. Each support has
at least two triangles.

Call an incidence component **tight** if every degree on both
sides is three. In a component that is not tight every nonempty
subfamily of groups touches strictly more triangles than groups.
Indeed equality in the slot count requires that all the groups
have degree three and consume every slot in every triangle they
touch, giving a whole tight component. The same strict inequality
holds in a tight component after any group has been removed.
Consequently the forest selection argument applies within each
component once at least one group is removed from each tight one.

Link incidence components when opposite groups of a four-vertex
path belong to different components. In each connected part of
this auxiliary graph with at least two vertices, take a spanning
tree. On its chosen links use the four-vertex alternative. This
removes both corresponding groups from the default selection and
adds one equality joining the two components. The four remaining
slots of this path lie in four distinct triangles, two on each
side, so the four-term condition cannot cover whole components
of the final equality forest.

Consider a tight component still untouched. Four-vertex paths
touching it have both end groups there. Its triangles and the
two path vertices of each group give a region of G. The only
edges leaving it go from end groups of five-vertex paths to their
middle vertices. If this is a proper region there are at least
three such edges by 3-edge-connectivity. We can assign one
different five-vertex path to each untouched proper tight component
by Hall's theorem. For any b components there are at least 3b
incidences and each path supplies at most two of them. Use the
five-vertex alternative there. Its middle slot is in a nontight
component since it was outside every group. Thus the new equality
joins the untouched component as a leaf to the other components.
The three unpaired slots include two from different triangles.

Suppose there is no tight region equal to all of G. We can now
select a forest within each incidence component. Adding the
cross-component equalities still gives a forest by the preceding
tree and leaf construction. For a default five-vertex path it
might happen that the three unpaired slots b,m,f all belong to
one triangle. It is then isolated in the equality forest, as all
its slots occur in this condition. Replace a=c by b=c, which
attaches that isolated triangle and removes the old edge. The new
unpaired triple meets at least two triangles since a,b are on
different triangles. This change affects no other condition.
A forest component with t nodes has t+2 boundary slots. Hence a
row on four distinct nodes cannot cover whole components. The
same is true of a three-term row on at least two nodes or a
two-term row. The permutation lemma and the local rules finish
this case.

## The wholly tight case

All path components now have order four. A single tight incidence
component contains all the triangles and all path ends. Write h
for the common number of triangles and groups. It is even and
at least two. Deleting any one group leaves a forest selection
with h-1 edges, hence a spanning tree on the triangles. Restore
the deleted group by any allowed equality. This gives a connected
graph with a single cycle, allowing a two-edge cycle. Every unused
condition is just an inequality between two spare slots.

First suppose some such choice gives a graph with a leaf. Trim
leaves as in the permutation lemma. Two different inequalities
merge into one inequality on the two opposite slots. A comparison
between two slots of the same node is automatic and can be dropped.
If a slot is already free one can remove the other constraint when
trimming the leaf. At the final cycle at least one spare slot is
free, because the last removed leaf freed its parent slot. The
trimmed nodes can be put back by the leaf extension rule.

On a two-edge cycle give the two paired edges different colours.
There is no comparison left since at least one of the two spare
slots is free. On a longer cycle replace each remaining comparison
by a new two-edge path between its two nodes. A proper three-edge
colouring assigns different colours to the two spare slots in
each comparison. Unused slots receive the missing colour at their
node. Such an edge colouring exists because this simple subcubic
graph has its degree-three vertices inducing a forest, a proper
subgraph of the cycle.

Here is a short proof of that last fact. In an edge-minimal
counterexample no vertex has degree one. If maximum degree is at
most two, paths and cycles are immediate. Otherwise take a
degree-three vertex v with at least two degree-two neighbours u,w.
Colour after removing uv. If uv cannot immediately be coloured,
we may name the colour at u as 1, the colour of vw as 2, and the
other edge at v as 3. If the other edge at w is not 1, recolour
vw with 1 and uv with 2. Otherwise v,u,w are all endpoints of
paths on colours 1 and 3. At most one of u,w is on the path from
v. If u is outside, interchange 1 and 3 on its path and give uv
colour 1. Otherwise interchange on the path of w, recolour vw
with 1 and give uv colour 2. This contradiction proves the fact.

It remains to consider the situation where no choice above gives
a leaf. Each group must offer just one distinct nonloop edge on
its support. Otherwise omit that group and take a spanning tree.
To obtain a cycle through every vertex on restoring the group, the
tree must be a path and the added edge must join its two ends.
Two different choices cannot both do this.

Thus the support graph is a cycle on h triangles. Each group has
its two end slots on different triangles, so its inner slot must
belong to one of these two triangles. Direct the support edge
from that triangle to the other one. Each triangle has two
incidences in one group and one in the other, since its three
slots are all used. The result is a directed cycle.

Take any four-vertex path and remove the two directed edges
corresponding to its end groups. The two tails lie in different
components of the remaining forest. The four-vertex alternative
joins those tails, giving a spanning tree. If h is greater than
two, its h+2 boundary slots cannot be covered by any one of the
remaining conditions, whose sizes are at most four. The permutation
lemma applies. For h=2 the two paired inner slots can be assigned
0. In each triangle give its positive slot in a+b-e-f colour 1
and its negative slot colour 2. The expression is nonzero. This
exhausts the cases and proves the theorem.
