# A three-colour theorem with disjoint triangles

**Theorem.** Suppose a connected simple cubic graph G has a set of
vertex-disjoint triangles whose deletion leaves only isolated vertices,
single edges and paths on three vertices. Unless G is K4, it has a
2-homogeneous colouring with three colours.

All colours in this proof are in the field of three elements. A triple
of colours uses exactly two colours if and only if its sum is nonzero.
A proper three-colouring at a vertex on a triangle automatically gives
it the required neighbourhood.

## A permutation lemma

There are finitely many nodes, each with three slots. At each node
place the three colours in some order. Some slots are paired, no
slot more than once. The two slots of a pair must carry the same
colour. These pairs give a forest on the nodes, with no loops or
parallel edges. Call all other slots boundary slots, whether used
or free.

Impose disjoint additional conditions on the boundary slots. Each
condition is a nonempty linear form required to be nonzero. Its
coefficients are nonzero and sum to zero. A boundary slot occurs in
at most one condition. Assume no single condition uses precisely
the full set of boundary slots of a union of components of the
forest. Then the orders of the colours can be chosen to satisfy
all requirements.

**Proof.** Induct on the number of nodes. With no nodes this is
immediate. We first remove leaves of nontrivial components.

Let v be a leaf. It has a paired slot and two boundary slots. Deleting
v frees the paired slot at its parent. If at most one boundary slot
at v is used, drop its condition, if any, and extend a solution of
the remaining system. With the parent colour fixed, there are two
orders of the remaining colours and at most one fails.

If both boundary slots occur in the same form, their coefficients
are equal or opposite. In the opposite case their weighted sum
has two possible values, so drop the form and choose the order on
reinsertion. In the equal case their sum without coefficients is the
negative of the parent colour. Substitute this expression, using
the parent's newly freed slot. The coefficient sum stays zero over
the field. A condition covering whole components after this step
would have covered whole components before it. Every other condition
misses the new parent slot.

Now suppose the slots occur in different conditions. For fixed values
elsewhere the two slots have forbidden colours f and g. Both are
linear forms on the other slots of their respective conditions, each
with coefficient sum one. Temporarily replace the two conditions
by the single condition f minus g nonzero. It has disjoint nonempty
supports on the two sides, and coefficient sum zero. If this condition
does not cover whole components, apply induction. With f and g
different the two colours remaining at v can always be ordered to
avoid their respective forbidden values.

If the replacement would cover whole components, those components
exclude the parent component since its new slot is unused. Remove
the covered components as well as v and both conditions. No other
condition meets these components. After induction, colour their
trees arbitrarily respecting the pairs, which is possible from a
root outwards. If f and g coincide, translate all colours in these
components by the same amount to make the common forbidden value
equal the colour of the paired slot of v. Translation changes f
and g by that amount. This allows either order at v. If f and g
were already different, an order was available without translation.
All the removals above preserve the hypothesis on the remaining
conditions, since the newly freed parent slot is unused except in
the explicitly handled substitution case.

It remains to consider isolated nodes. If a node touches at most
two conditions, remove it and those conditions, and reinsert it
last using the following rules.

* For separate single slots the two forbidden values can be
  avoided by a permutation.
* If two slots occur together with equal coefficients, the
  condition forbids one value of the remaining slot. At most one
  further value is forbidden there. If their coefficients are
  opposite, first fix the remaining slot and choose the order of
  the two to meet the condition.
* If all three slots occur together with coefficients not all
  equal, the contribution is a nonzero multiple of one slot.
  It can be chosen freely. If all three coefficients agree the
  contribution vanishes identically. Delete just those terms and
  keep the condition. It cannot become empty or cover whole
  components by the hypothesis before deletion.

Finally suppose a system on isolated nodes is impossible and every
node touches three different conditions. Choose an inclusion-minimal
impossible set of conditions. Every node occurring in it still
touches three, since otherwise the one- or two-slot argument would
extend a solution. Every condition has at least two slots because
its nonzero coefficients sum to zero. The bipartite incidence graph
therefore contains a cycle.

Pick one condition on the cycle and an assignment failing only
that condition, available by minimality. At each node incident to
the failure, all three forbidden colours must be the same. Otherwise
a permutation avoiding the forbidden values on all three slots
exists, since each slot has a two-element list and their union has
size three. Hence at such a node we may either swap the two good
slots without moving the failure or swap the failed slot with any
chosen other slot to transfer the failure to its condition.

Write the cycle as v1, E1, v2, E2, ..., vr, Er, v1, starting with
Er failed. Compare the assignment with the one obtained by swapping
the two good slots at v1. In both assignments move the failure
backwards through vr, ..., v3, ending at E2. For a four-cycle no
moves are needed. The moves are the same swaps at the same nodes
in both assignments, leaving their only difference at v1. At v2
the failed slot and its actual colour agree in the two assignments.
The forbidden value at the E1 slot must equal that same colour
in both, yet it changed because E1 contains the changed slot at
v1 with a nonzero coefficient. This contradiction proves the lemma.

## Choosing the pairs

Use one node per selected triangle, with slots its vertices. Each
slot has exactly one edge leaving its triangle. Thus these slots are
used just once by the following construction.

* An edge directly between triangles gives an inequality between
  its two slots.
* An isolated remaining vertex gives a nonzero sum condition on
  its three incident slots. They cannot all belong to one triangle,
  as that would be a K4 component.
* A remaining edge has two slots attached at each end. Choose one
  slot at each end to pair for equality. Require the two unchosen
  slots to differ.
* On a remaining three-vertex path, pair the unique slot at the
  middle vertex with a slot at either end. Require a nonzero sum
  on the three other slots.

We need the chosen pairs to give a forest. For a path where three
of the four end slots belong to a single triangle and the middle
slot belongs elsewhere, insist on using an end slot from that
triangle. This prevents the three unchosen slots from belonging to
one triangle. The triangle with three end slots occurs nowhere
else, so these special pairs can be added last, each using its own
private leaf.

For every other edge or path form the graph of candidate pairs
on its incident triangles, ignoring loops. This graph is connected
on its support. For an edge it is obtained from the complete
bipartite graph between the two pairs of slots by identifying equal
triangle names. For a path it is a star after identifications.
Each support contains at least two triangles by the capacity of
three slots. In the union for any subfamily, a component involving
b members has at least ceil(4b/3) >= b+1 vertices. Its forest
rank, the maximum size of a forest, is therefore at least b.
Summing gives rank at least the number of members in every subfamily.

For completeness this rank condition suffices to choose one edge
per member without a cycle. Induct on the number of members. For
a nonempty proper subfamily attaining equality, make its choices
first by induction and contract the resulting forest. It spans
every component of that subfamily's union. For any remaining
subfamily the rank after contraction is its rank together with the
chosen subfamily minus the chosen rank. Thus the condition survives.
If no such tight subfamily exists, choose any nonloop edge for one
member and contract it. This costs at most one rank in each remaining
nonempty subfamily, all of which had at least one rank to spare.
Use the empty family as the base case.

Every nontrivial tree on b triangle nodes has b+2 boundary slots.
Thus a condition of size at most three cannot cover it. The only
other way to cover whole components is to use all three slots of
a single isolated node. This was excluded above. The permutation
lemma provides the triangle colours.

## Filling the remaining vertices

At an isolated vertex take the missing third colour. At an edge
write the outside pairs as (a,b) and (a,d) with b different from d.
Give the two ends the two colours other than a, avoiding b and d
respectively. Such an order exists since the forbidden values differ.
At each end the other end and the neighbour coloured a already
supply two different colours.

For a three-vertex path y,z,w, take the repeated paired colour a
at the middle attachment and one attachment of y. Write b for
the other attachment at y, and c,d for the two at w. Put
μ = -c-d in the field. The sum condition gives b different from μ.
Colour z with b if b differs from a, and otherwise with any colour
outside {a,μ}. Colour y with the remaining colour outside {a,c(z)}.
If c,d differ, use μ at w. If they agree, use the colour outside
{c,c(z)} at w. These choices are proper. Both y and z see two
different colours already, and the choice at w works since c(z)
differs from μ. This completes the proof.

[verification/triangles.py](verification/triangles.py) gives a constructive
implementation, with an augmenting-path search for the forest. The
function `colour_from_triangles(g, selected)` takes the adjacency tuple
and the chosen triples. Every returned colouring is checked directly.

Under 3-edge-connectivity the [longer-path argument](PATHS.md) covers paths of order four and five as well.
