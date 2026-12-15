# Decompositions with small edge boundaries

**Theorem.** Among connected bridgeless cubic graphs of carving
width at most four, the only possible failures of four-colour
solvability are members of the seven-graph list E. Section 2 of
[PROOF.md](PROOF.md) excludes every palette for those members.
The first argument below handles an even larger class. A further
section treats cyclically 5-edge-connected cores of width at most
five. Both arguments allow unbounded order.

A *carving decomposition* is a tree with
leaves bijective with the graph vertices and internal vertices of
degree three. Each tree edge partitions the leaves into two sets. The
width is the largest number of graph edges crossing such a partition.
A graph has carving width at most four if there is such a tree of
width at most four. The word *marked* below means that an edge is
subdivided once and the new vertex is exempt from the neighbourhood
condition. Equivalently a diamond may be inserted there.

## Reduction to marked cores

Consider a class of graphs closed under taking topological minors.
Suppose that, for every simple 3-edge-connected cubic H in that class
and every subset of marked edges, there is a partial 4-solution with
just the following exceptions allowed.

* No edge is marked and H is K4, A, B or J.
* One triangle edge of a triangular prism is marked.

Then every connected bridgeless cubic graph in the class outside
the seven graphs E has a 4-solution. In fact apply the minimum-order
argument in [PROOF.md](PROOF.md) within the class, through the point
where G is shown to be a simple 3-edge-connected core with diamonds
on some edges. Each auxiliary graph formed by closing a two-edge
cut is a topological minor. The new edge can be routed along the
two cut edges and any simple path in the opposite shore. The
suppressed diamond edges can also be routed along pairwise internally
disjoint paths. Thus all those steps stay in the class. Apply the
hypothesis on marked H directly. The second allowed exception gives
F1, hence neither outcome supplies a new exception. The separate
pairing construction in the last part of the proof there is unnecessary.

In particular it suffices to check marked H of order at most 14 or
carving width at most four to handle every G such that **each simple
3-edge-connected cubic topological minor of G has order at most 14
or carving width at most four**. This condition is closed under
topological minors. Every graph of carving width at most four
satisfies it. Restrict its decomposition to the leaves corresponding
to branch vertices of a topological minor, and suppress tree vertices
of degree two. Each new tree cut is witnessed by an old tree cut.
Each crossing minor edge has an edge-disjoint path through the old
cut, so the width cannot increase.

For a connected cubic graph with a bridge satisfying the same minor
condition, the only additional obstruction is the subdivided prism
from the workshop problem. Indeed use Section 1 of PROOF.md to
complete nontrivial components of the graph with bridges deleted by
expanding their degree-two vertices to diamonds. The minor condition
persists. A simple 3-edge-connected cubic topological minor cannot
have branch vertices on both sides of any two-edge cut. If all its
branch vertices belong to a single new diamond, it has at most four
vertices. Otherwise its paths through the new diamonds can be routed
through the former degree-two vertices. Every completed component
having a new diamond has an induced diamond with distinct external
attachments. Among the seven exceptions only F1 contains such a
diamond, and undoing it gives precisely the subdivided prism. The
converse is the two-port prism argument. This also proves the
four-colour implication for disconnected graphs of this class by
reusing the same palette on all components.

## Marked cores of bounded order

[The finite sweep](exploration/marks.cpp) takes the same connected
regular graph lists as the [census](CENSUS.md) through order 14.
It keeps H exactly when H minus any one edge is connected and
bridgeless. Each edge has two independent choices, keep it or
subdivide it. The solver enforces properness on every edge of the
new graph and the triple condition only at old vertices.

| Order | Cores | Subsets of edges tested across all cores | Failed choices |
|---:|---:|---:|---:|
| 4 | 1 | 64 | 1 |
| 6 | 2 | 1,024 | 6 |
| 8 | 4 | 16,384 | 0 |
| 10 | 14 | 458,752 | 2 |
| 12 | 57 | 14,942,208 | 0 |
| 14 | 341 | 715,128,832 | 1 |

The failures are the four unmarked graphs K4,A,B,J and the six
choices of one triangle edge in a triangular prism. All are excluded
with arbitrary palettes in [PROOF.md](PROOF.md).

## States for large cores

Root a width-four tree at any leaf, kept aside to the end. In the
3-edge-connected core every nonempty proper cut has at least three
edges. Thus any other subtree exposes three or four ordered ends.
It induces a connected subgraph, since two components would require
at least six outgoing edges. The following observations refer to
the core before marking.

An internal bridge would have at least two of the ends on each
side, since one side together with that bridge defines a cut of
the original graph. Thus it can occur only with four ends and
partitions them two and two. Two such bridges in the same fragment
would cut off a nonempty middle part with no ends, contradicting
3-edge-connectivity. There are three kinds of fragment.

* A fragment with three ends.
* A fragment with four ends and no bridge.
* A fragment with four ends and one bridge. Order its ends with the
  two sides occupying positions (0,1) and (2,3).

Assign an ordered pair of distinct colours to each end. The first
colour is the actual colour of its incident vertex. The second is
the colour this vertex sees along the exposed end. The *profile*
is the set of feasible tuples, testing all vertices of the fragment
and imposing marks on internal edges. A mark on a crossing edge is
handled at the join. Incidences at a single vertex have a common
first colour. Profiles are invariant under global permutations of
four colours. For k ends, there are 12^k labelled tuples, and 74
or 868 orbits for k = 3 or 4 respectively. These orbits can be
listed by replacing colour names in order of first occurrence. The
single vertex has the three tuple types with all first colours
identical and exactly two second colours.

## Joining states

If the child arities are i and j, and l edges join the children,
the new arity is i+j-2l. There are just three cases up to order.

| Children | Joined edges | New arity |
|---|---:|---:|
| 3 and 3 | 1 | 4 |
| 3 and 4 | 2 | 3 |
| 4 and 4 | 2 | 4 |

An ordinary join matches two ends with reversed ordered pairs.
A marked join matches two ends with the same second colour, the
colour of the common subdivision vertex. These conditions suffice
because all internal constraints were tested in the children.
Choices must be consistent across all joined ends at once.

In a two-edge join call a child *aligned* if it has an internal
bridge and both chosen ends lie on one side of it. Two aligned
children are impossible. The union of the selected halves has
only the two bridges to the outside. An aligned child cannot be
joined to a three-end child either, since the selected half plus
that child has just its bridge and one other outgoing edge. No
other restrictions need be assumed. The one-edge join makes a
bridge. In the two-edge join a child bridge survives exactly when
its child is aligned, since otherwise the other connected child
reconnects the two sides. Each joining edge then lies on a cycle.
In the surviving bridge case the free ends from the two children
give the new two-and-two partition.

At the root, three free ends must fit the last vertex. For each
of the eight possible mark subsets and each proposed root colour,
the outside colour of each ordinary end must equal the root colour.
The root sees the first colour on an ordinary end and the second
on a marked end. It must see exactly two colours avoiding its own.

## Finite closure and why it is enough

[The state program](verification/four.cpp) stores each profile
together with its kind and its vertex count capped at 11. An entry
can replace another of the same kind if, after a reordering respecting
the bridge split when present, its profile is a subset and its capped
count is at least as large. This is safe because every join is
monotone in both sets of boundary tuples and the capped counts add
with saturation at 11. In particular a smaller feasible set is a
stronger test at the root.

The program starts with the single vertex. For each pair of retained
entries it tries all choices of joined ends, their bijections and all
mark subsets, using the bridge rules above. Output end order is
irrelevant up to the permitted permutations. In the implementation
the unjoined ends from each child are kept in increasing order and
the joined ends may be ordered arbitrarily. For each orbit of an
output tuple, a bit set records the possible assignments on the one
or two joined ends on each side. The two sets are tested for nonempty
intersection after imposing the specified join relations.

New undominated entries are appended. Replaced entries need no more
processing because their replacements are tried against every
surviving entry. Each replacement is transitive, and the space of
profiles with kinds and counts is finite. At termination all pairs
of surviving entries have been handled, including an entry paired
with itself. By induction up the tree every real subtree profile
contains a retained profile of the same kind and at least its capped
count. For cores of order at least 12 the last fragment has capped
count 11. Every retained three-end profile of count 11 passes all
eight root tests, the desired sufficient condition.

The completed run registered 2,949 entries including subsequently
replaced ones. It evaluated 833,876,929 candidate entries including
the starting entry. The final counts for the three kinds were
66, 1,718 and 226. For three ends the capped sizes 1,3,5,7,9,11
had 1,2,6,11,21,25 surviving profiles respectively.

## Five-edge cuts with cyclic edge-connectivity five

**Additional theorem.** Suppose a connected simple cubic graph of
order at least ten has carving width at most five, and no cut of
fewer than five edges separates two subgraphs both containing a
cycle. Then it has a 4-solution except for G(7,2). Every one-edge
subdivision in this class admits a partial 4-solution.

### Shape of the decomposition

A nonempty forest on k vertices with c components has k+2c edges
leaving it in a cubic graph. Thus any cut in the decomposition with
at least three vertices on each side has size exactly five. Each
side has odd order, by the degree sum. The graph is 3-edge-connected,
since neither side of a cut of size at most two can be a forest.
It has no cycle of length three or four. Such a cycle has at most
four outgoing edges, and its complement is too large to be a forest
with that few outgoing edges.

The tree edges with at least three leaves on both sides form a
nonempty path. They form a connected set since the same property
holds between two such edges. They cannot branch since three odd
summands cannot give the even order. To see nonemptiness, if no
such edge exists orient every edge toward the side with more than
two leaves. At a sink all three complementary subtrees would have
at most two leaves each.

At either end of this path the two side branches have at most two
leaves apiece, and their sum is odd and at least three, hence is
three. At any intermediate node the remaining branch has at most
two leaves and positive even size, hence exactly two. Each such pair
of leaves induces an edge, since otherwise it would have six outgoing
edges. An end triple induces a path of length two by its cut size.

Start with that path and grow by the successive pairs. Each new pair
has two links to the old part by the degree counts. Whenever the
growing part and its complement both have at least five vertices,
all five exposed ends occur at distinct vertices. A vertex incident
to two outward ends could be removed from its side to produce a cut
of size at most four with at least three vertices on each side.
The first addition therefore joins one new vertex to each end of
the initial path and produces a five-cycle. Indeed the links must be
at different, nonadjacent old vertices to avoid triangles and squares.
The same reasoning applies at the other end.

Consequently G can be built starting at a five-cycle with its five
exposed ends, repeatedly choosing two of the five ends at nonadjacent
vertices, appending an adjacent pair of new vertices with one link
to each chosen end, and exposing a new end at each new vertex in the
same two positions. Finally join the five ends bijectively to a second
five-cycle. Extra wirings that do not meet the connectivity hypothesis
cause no problem since the test permits all final bijections.

### A finite certificate by intersection

[The five-end verifier](verification/five.cpp) uses the same ordered
colour pairs as before. There are 10,376 orbits of proper assignments
to the five ends. It enumerates the initial five-cycle with either no
mark or one specified mark. The unmarked initial profile has 320
orbits. It enumerates the reverse-pair profiles of the closing
five-cycle over every order of its ends and its permitted markings.
A mark on an exposed edge can be applied as a separate step, replacing
(a,b) with (b,c) for any c different from b. The new port is the
degree-two subdivision vertex. If a pair of vertices is appended, the
program checks properness and both new neighbourhoods. It allows a
mark on their mutual edge when the budget is available. These options
include a mark at any single location.

The following finite record indexes a lower bound for the feasible
profile. The record need not encode the whole fragment.

* Keep the adjacency graph on the five current terminal vertices in
  the underlying unmarked construction. On adding a pair, erase all
  adjacencies incident to the two positions and join them together.
* At each position remember the last two other positions paired with
  it. Until all five have participated at least twice, also keep the
  cyclic order of the initial five-cycle, up to reversal.
* Keep the number of additions capped at three and whether a mark
  has been used. For a used mark, remember its location while the
  affected positions are in the recent records. Forgetting a location
  never replenishes the mark budget.

The program canonicalises records under all permutations of the
five positions. For each record take the intersection of the images
of the current lower bounds from every transition reaching it, as
well as the initial profiles where applicable. Include every
permutation attaining the same canonical record. Reprocess the
outgoing steps whenever an intersection decreases. Only finitely
many records and bits exist. On termination, induction on the
number of operations shows that the stored set is contained in the
true profile of **every** construction reaching the record. Indeed
the assertion holds at the start, every transition is monotone, and
its image was included in the intersections at its target. This
argument permits arbitrary loss of historical information provided
all real steps are considered and the intersections still pass the
closing tests.

For every stored record with capped count three the set meets every
closing profile permitted by its remaining mark budget. These graphs
have order at least 16. The smaller cores have order 10,12,14 and
are covered by the marked sweep above. Their hypotheses exclude
the triangles in all the small exceptions other than J = G(7,2).
The unmarked calculation used 9,990 records and 16,704 processing
steps. The calculation including any single mark used 261,779
records and 278,138 steps. In both, the smallest final lower bound
at capped count three had 3,062 orbits.

## Reproduction

Use GCC 14 in C++20 mode. The five-end program uses libstdc++ bitset
iteration. D is the external data directory described in
[CENSUS.md](CENSUS.md). Only the marked sweep uses the graph lists.
Run the commands sequentially.

```bash
D=/root/data/math-research/cubic-homogeneous
export TMPDIR="$D"
g++ -std=c++20 -O3 -march=native verification/four.cpp -o "$D/four"
"$D/four" 11 1
g++ -std=c++20 -O3 -march=native verification/five.cpp -o "$D/five"
"$D/five"
"$D/five" --marked
g++ -std=c++20 -O3 -march=native exploration/marks.cpp -o "$D/marks"
for n in 4 6 8 10 12 14; do
    "$D/marks" < "$D/c$n.g6" > "$D/amark$n.txt" 2> "$D/alogmark$n.txt"
done
```
