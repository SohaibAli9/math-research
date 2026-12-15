# Arbitrarily many joins along three edges

**Theorem.** A connected bridgeless simple cubic graph G has a
2-homogeneous four-colouring unless it is in the seven-graph list E,
provided that each simple cyclically 4-edge-connected cubic
topological minor of G has at most 12 vertices. The seven members
of E have no solution with any palette.

Here cyclically 4-edge-connected means that no cut of size at most
three has cycles on both sides. A **piece** below is a simple cubic
graph with no cut of size less than four with at least two vertices
on each side. In a connected cubic graph, these conditions agree.
Indeed an induced forest with s vertices and c components has
$s+2c$ edges leaving it. A piece has no triangle unless it is
$K_4$.

The proof covers an unbounded class. For example, take any number
of Petersen graphs and join them by removing a vertex in each of
two different graphs and matching their three neighbours, in any
order. More generally the proof allows arbitrary trees of pieces.
It also permits marking **any subset** of edges of such an assembly,
as defined below. It does not impose a bound on the number of joins.

## 1. Decomposition and the marked assertion

In a simple 3-edge-connected cubic graph a nontrivial three-edge
cut has three distinct endpoints on each shore, since otherwise
a smaller cut separates off the remainder of that shore. Both
shores are connected. Cap each shore by adding one vertex joined
to its three exposed vertices. Both caps are simple cubic and
3-edge-connected, since every cut of a cap lifts to a cut of the
same size. Each cap is also a topological minor. In the opposite
shore take a tree connecting its three cut endpoints, discard
extraneous branches and use the junction of the three routes
as the cap vertex. That junction can itself be one of the
endpoints.

Split recursively until every cap is a piece. The inverse description
uses a tree with one piece at each node. A tree edge designates one
vertex in each of the two adjacent pieces, with different designations
at a node. Delete the two designated vertices and join the three
links according to a bijection. This gives a simple 3-edge-connected
cubic graph. For the edge-connectivity claim, a cut that splits
the remaining vertices on just one side lifts to that cap. If
it splits both sides, the two vertices removed from the caps
each left a bridgeless graph. Indeed each cap is 3-connected
by the cubic argument in [BIPARTITE.md](BIPARTITE.md). So at
least two links within each shore cross the cut.

In a **marked** graph replace each marked edge by a path of length
two and exempt the new vertex from the neighbourhood condition.
The order in this proof always counts only original vertices.
We prove the following stronger assertion for 3-edge-connected
cubic graphs presented as trees of pieces of order at most 12.
There is a marked 4-solution with just these exceptions allowed.

* No marks, and the graph is $K_4$, A, B or J.
* One mark on a triangle edge of a triangular prism.

By [PROOF.md](PROOF.md) those are actual obstructions. Once this
assertion is proved, the reduction in Section 1 of
[WIDTH.md](WIDTH.md) gives the theorem. All the indicated caps
belong to the required size range by the topological minor
hypothesis. This reasoning also extends the four-colour implication
to graphs with bridges in this class, using the bridge argument
there.

## 2. Boundary tests

A menu at a free link specifies the colour b of the exterior
neighbour and a second forbidden colour f distinct from b. The
inside vertex can take either remaining colour. The interior
must satisfy all its own conditions counting the specified
exterior colours. Such a menu arises at any fixed exterior
vertex with its other two neighbours fixed, by Section 1 of
[REPLACEMENT.md](REPLACEMENT.md). An exterior vertex exempt
from a neighbourhood condition allows all three colours other
than its own, so one can restrict to any two. We apply different
menus at distinct exterior vertices. In particular adjusting
one neighbour at each such vertex simultaneously is valid.

Say a three-port graph passes a menu triple if there is a filling
with the indicated conditions. It is **full** if it passes all
triples. It can replace an ordinary vertex if it passes all
triples that an ordinary vertex passes. In that case the
exterior labels use exactly two colours and the three lists have
a common colour. Similarly a graph can replace a triangle if
it passes all triples passed by the triangle. On four colours,
up to relabelling, there are 74 triples in total, 24 passed by
an ordinary vertex and 39 passed by a triangle. A triangle requires
a permutation of three colours at its ports and each exterior
colour to be one of the two other triangle colours. The counts
are checked in [menus.hpp](verification/menus.hpp).

For a shore X with three ports, its order is one less than the
order of its cap. When replacing X by a vertex or a triangle in
a smaller test graph, retain the marks on the three crossing
links, if any. From a solution of that test graph, the immediate
exterior vertices supply independent menus at the three positions.
They are distinct even if some of them are subdivision vertices.
The smaller test graph therefore suffices whenever X passes the
corresponding menus. A triangle in its place means the new leaf
piece is $K_4$. Replacing by one vertex just removes that side
of the decomposition tree.

If X is full it suffices to obtain a partial 4-solution of the
other shore, leaving its three open neighbourhoods untested.
Its cap has smaller order. Keep the marks internal to this shore
and close without marking the three new links. A solution of
the cap restricts as needed. For the four unmarked exceptions
the deletion of any one vertex works by PROOF.md, and for
the marked prism this is checked in
[links.py](verification/links.py). Any crossing mark can now
be accommodated by first assigning the subdivision vertex one
of the two colours allowed by the fixed exterior port. That
subdivision vertex then allows three choices at X, of which
we may keep two. Thus fullness suffices even in these cases.

## 3. Small tests used in the induction

All orders in the following table are cap orders. The pole is
obtained by removing one vertex and its incident edges. When
there is an internal mark, it lies on an edge of the pole.

| Unmarked cap order | Sufficient positive tests at every deleted vertex |
|---:|---|
| 6, for $K_{3,3}$ | Can replace an ordinary vertex |
| 8 | Can replace an ordinary vertex |
| 10 and 12 | Can replace a triangle |
| 14, 16, 18 and 20 | Full |

The table for orders 8 through 20 is over every simple
3-edge-connected cubic cap, regardless of the orders of its own
pieces. It follows by direct search in
[menus.cpp](verification/menus.cpp). The first entry also follows
from REPLACEMENT.md. The marked tests below are independent of
this table.

* With a nonempty matching of internal marks, poles of cap
  order four and six can replace an ordinary vertex. This
  is checked directly by links.py on $K_4,K_{3,3}$ and the
  triangular prism.
* A vertex or a triangle with at least two of its three exterior
  links marked is full. A vertex-deleted triangular prism with
  any nonempty set of marked exterior links is full. In these
  two tests there are no internal marks. The subdivision
  vertices on marked links are included on the side being filled.
* For two adjacent positions with four distinct exterior
  vertices the following two configurations are full on their
  four boundary links. In the first, the positions are ordinary
  vertices or triangles, at least one a triangle, and each
  has a mark on one of its two exterior links. In the second,
  one is a vertex or triangle with one exterior link marked
  and the other is a vertex-deleted triangular prism. All
  orientations of the prism are allowed. The link between
  positions is unmarked.

The last two items are checked by direct enumeration in
[threecuts.cpp](verification/threecuts.cpp). A position has
three ordered pairs of colours on its incident links, each
pair directed outwards. For the ordinary position check a
common first colour and exactly two second colours. For the
triangle check all three stars literally. For a vertex-deleted
prism the three ports are the two upper vertices joined by an
edge and the remaining lower vertex of the opposite triangle.
Try all 16 assignments at the two remaining internal vertices
and check all five stars. The lower port can occupy any one of
the three positions. These are all the orientations, by the
symmetry interchanging the two upper ports.

The program tests all labelled exterior menus. A marked link
requires that its subdivision colour be allowed by the exterior
menu, with the original vertex at the inside end different from
that subdivision colour. On a two-position configuration the
ordered pair on the internal edge must agree in reverse order.
There are 50,112 single-position and 186,624 two-position
requests in the two tests respectively.

## 4. Induction on the assembly

Choose an exception to the marked assertion outside its allowed
list minimizing order n first and number of marks second. Then
$n\ge16$ by the all-subsets calculation of WIDTH.md. If there are
no marks we also have $n>24$ by the census in
[CENSUS.md](CENSUS.md).

No two marked edges meet. Otherwise remove the marks at a common
vertex, solve by minimality and refill that vertex with its
incident marked links. This works by the single-position test.
All its exterior neighbours are distinct by simplicity. We may
therefore assume the marks form a matching.

Root the tree of pieces at a leaf of minimum order among its
leaves. A single piece would have order at most 12 and is already
excluded. Each node other than the root gives the pole on its
descendant side of the tree edge to its parent.

**Small descendant poles.** A pole of order three is a triangle.
A pole of order five is a vertex-deleted $K_{3,3}$ or a vertex-
deleted prism. Indeed those are the only simple cubic graphs of
order six, by taking complements. No such small pole can have
an internal mark. If it did, replace it temporarily by a single
vertex by Section 3. The smaller marked graph has order at least
12. It must be soluble unless it is the unmarked J of order 14.
In this last case J minus the cap vertex is full by the table
of Section 3, so we can also finish directly. The small pole has
a partial solution by its positive menu tests. Likewise there
is no pole from $K_{3,3}$ and there is no triangle with at least
two marked crossing links or prism pole with any marked crossing
link. In the last two cases remove those crossing marks as well
when forming the smaller graph, since the pole including the
marked links is full. For the J fallback with a full pole,
use Section 2 directly.

There must be a nonroot pole of order at least seven. Otherwise
another leaf gives a piece of order at most six, so the root
piece has order at most six by its choice. Its sole child
contributes a pole of order at most five, giving at most ten
vertices in total. Choose a deepest node giving a pole of order
at least seven, and denote that pole by X.

**Description of X.** Its base is a piece H with one vertex z
removed. Each remaining position is either an ordinary vertex,
a triangle, or a prism with one vertex removed. The latter two
correspond to the small child poles just classified. The marks
internal to X lie on links of H away from z and form a matching
there. Indeed ordinary positions meet at most one by the
original matching, a triangle has at most one marked crossing
link, and a prism position has none.

If H has at least six vertices it is triangle-free. This gives
two more restrictions.

1. A marked endpoint cannot have a prism position as a neighbour.
2. A marked endpoint with another marked endpoint as neighbour
   besides its mate has to be ordinary.

Here the restrictions concern positions other than z. To prove
them, the two positions of a forbidden pair have four distinct
exterior neighbours in H, since H has no triangle. They still
have distinct immediate exterior vertices in the assembly.
A link leading out through z is treated at its actual opposite
end. Remove one or two of the indicated marks, respectively,
solve the same order with fewer marks, and refill the pair by
the appropriate four-link test in Section 3. All other marks
are left alone. This contradicts minimality.

**Finite assertion.** For every H of order at most 12, every z
and every choice of positions and internal marks just specified,
X is full if either of these holds.

* Its cap has order above 20 and X has no internal mark.
* Its cap has order at least eight and X has an internal mark.

The order of the cap is the order of H plus two for each triangle
and four for each prism position. The test establishing this
assertion is given in Section 5.

Thus if X is internally marked it is full. If unmarked, it is
full for cap order at least 14 by combining the assertion with
Section 3. These cases are impossible by Section 2. At cap
order eight replace X by an ordinary vertex, and at orders
ten or twelve replace it by a triangle. This lowers n by at
most eight. If the original graph had marks, at least one
remains, since X was internally unmarked. The smaller order
is at least eight so this cannot give the marked prism.
If the original graph was unmarked, the smaller order is
greater than 16 and cannot be an unmarked exception either.
The resulting smaller graph is still a tree of permitted
pieces. Section 2 again contradicts minimality, completing
the induction.

## 5. Verifying the finite assertion

The program [threecuts.cpp](verification/threecuts.cpp) reads the
small connected cubic lists in CENSUS.md and tests all cuts
to select the pieces. For each H and root position z it tries
all matchings avoiding z. It then tries every permitted subset
of positions to be expanded. Prism positions have three
orientations. Two reductions keep the check finite in practice.

**Permutations and grouping.** Compute the automorphisms of H by
trying bijections preserving all pair adjacencies. Take one
representative for z, then the matching, then the expanded subset
under the successive stabilizers. This omits no orientation,
since we still consider all orientations on the representative.
For a fixed triple of choices the multiplier is the order of
the automorphism group divided by the size of its stabilizer
on that triple.

Among expanded vertices allowed to be either triangles or
prism poles, select a subset inducing isolated vertices and
single edges only. In $K_4$ select only isolated vertices.
The code finds a largest such set by recursion. If some vertex
has two neighbours in the current set, any admissible subset
omits one of the three. For $K_4$ it suffices to branch on
the two ends of an edge. Maximal size is unnecessary for
validity. The degree condition is also checked after selection.

At each selected position we may first try an auxiliary
relation on its three ordered pairs. For a tuple of pairs
$(p_i,q_i)$ at the position, the compatible exterior requests
have exterior labels $q_i$ and second forbidden labels different
from $p_i,q_i$. Admit a tuple to the auxiliary relation if
**every** such request can be filled by a triangle and also
by every orientation of a prism pole. There are five admitted
tuples up to colour permutations. The intersection of the four
sets of supported menu triples has 27 types. Both are computed
from the actual star checks in Section 3.

For a pair of adjacent selected positions we also need a joint
test. Supply a menu to each of the four exterior links. Enumerate
all 12 choices for the ordered pair on the central link, in
reverse order at the other end. If the two auxiliary relations
can be satisfied, check that **each** of the 16 combinations of
concrete positions can be satisfied as well, allowing the
internal edge colours to change. Exactly 8,064 labelled menu
quadruples trigger this test. All pass.

These tests justify using the auxiliary relations simultaneously.
Given a witness, replace each isolated selected position or each
selected pair in turn. Its outside vertices offer two-choice menus
containing the current labels. The outside vertices are distinct
for a pair because H is triangle-free whenever pairs are used.
A link to a prescribed exterior position has its given menu.
Other selected groups are not adjacent, so no additional
assumption about the auxiliary relation is needed there.
Even when two groups have a common neighbour the first change
leaves the neighbour valid and the second uses its new menu.
Every selected position can thus be realized by any of its
allowed expansions. If the auxiliary test does not work, split
a selected position into the four actual possibilities and
recurse. Failure of an auxiliary test by itself never excludes
a graph.

**Solving a configuration.** At each vertex record which of
the 12 ordered pairs on an incidence are still possible given
its assigned incidences. Use the actual tables of Section 3,
the auxiliary table at grouped positions and a two-incidence
rule at a subdivision vertex, requiring a common colour of its
own and no condition on its neighbour colours. On each link
intersect the two masks after reversal. Choose a link with few
choices and branch on its remaining letters. At a completed
assignment the checker verifies every tuple and every wire.

One witness can cover several requests at z. Keep all internal
pairs fixed. At each of the three distinct positions next to z
enumerate all choices of the remaining pair admitted by the
local table. These choices are independent before the auxiliary
groups are replaced. Take all compatible triples of exterior
menus, reducing by global colour permutations. Every one of
these triples is thereby certified. The replacement argument
applies separately to each triple. Repeat until all 74 are
covered.

**Counting coverage.** For a fixed root and marking, suppose b
positions have the two options ordinary or triangle, c positions
have those options and all three prism orientations, and the rest
are forced ordinary. Before symmetry reduction the cap orders
are counted by

$$
 x^{|H|}(1+x^2)^b(1+x^2+3x^4)^c.
$$

Sum the coefficients over the required range. Independently
the grouping calculation adds the stabilizer multipliers,
also weighting each still grouped position by $x^2+3x^4$
for the increment above one ordinary vertex. Both methods
give the same totals for each H and each number of marks.

## 6. Counts and reproduction

[The coverage file](verification/assembly.txt) has one line per
base piece. "Concrete" counts the parameter choices, including
the root, the permitted marks, all orientations and graph
symmetries. It is not a count of nonisomorphic graphs. "Groups"
counts successful tests after symmetry reduction and grouping.

| Piece order | Pieces | Groups | Menu searches | Concrete |
|---:|---:|---:|---:|---:|
| 4 | 1 | 6 | 22 | 192 |
| 6 | 1 | 54 | 351 | 9,090 |
| 8 | 2 | 1,841 | 10,414 | 1,271,008 |
| 10 | 5 | 125,198 | 651,307 | 107,077,220 |
| 12 | 18 | 10,857,132 | 54,539,926 | 11,728,472,052 |

[The independent count](verification/assembly_receipts.py)
checks the piece lists by exploring connected shores. It
counts matchings by their endpoint sets and a perfect matching
recursion, independently of the C++ symmetry calculation. This
tests the number of cases. To test the colourings themselves
rerun threecuts.cpp.

For orders through ten a separate
[direct calculation](verification/assembly.cpp) materializes each
chosen expansion. It uses no five-tuple auxiliary relation and
checks the unmarked pole assertion for cap orders above twenty.
It also tests a separate family of closed graphs of order above
twenty with the one marked edge joining two ordinary positions.
This is a cross-check on restricted families. The matching
calculation is the one needed for the theorem.

The [menu counts](verification/menus.txt) contain three passes.
The simple 3-edge-connected inputs through order twenty gave
8,522,318 vertex deletions, with all 74 menus supported in
every case from order 14 through 20. The separate one-mark
calculation through 18 gave 14,210,628 marked positions, full
in every case from order eight through 18. The third pass
checked the preservation property in REPLACEMENT.md directly
at 1,534,626 positions on the connected bipartite lists
through 24. A witness can certify several menu triples by
varying the external colours in the two allowed lists at each
of its ports and by permuting the palette. The code explicitly
checks the witness before taking these images. For the unmarked
table of Section 3, the relevant "ordinary", "triangle" or
"full" column of the log must equal the number of poles.

Use the literal connected cubic and bipartite lists of CENSUS.md.
The C++ code uses GCC 14 in C++20 mode and libstdc++ bitset
iteration. Run from this directory, with D the data directory.

```bash
g++ -std=c++20 -O3 -march=native verification/menus.cpp -o "$D/menus"
g++ -std=c++20 -O3 -march=native verification/threecuts.cpp -o "$D/threecut"
g++ -std=c++20 -O3 -march=native verification/assembly.cpp -o "$D/assembly"
for n in 4 6 8 10 12 14 16 18 20; do
    "$D/menus" < "$D/c$n.g6"
    if test "$n" -le 18; then "$D/menus" --mark < "$D/c$n.g6"; fi
done
for n in 3 4 5 6 7 8 9 10 11 12; do
    "$D/menus" --bipartite < "$D/b$n.g6"
done
mkdir -p "$D/menudata"
cat "$D"/c{4,6,8,10}.g6 | "$D/threecut" > "$D/menudata/final10.log"
"$D/threecut" < "$D/c12.g6" > "$D/menudata/final12.log"
python3 verification/assembly_receipts.py "$D" --from-runs
python3 verification/assembly_receipts.py "$D"
cat "$D"/c{4,6,8,10}.g6 | "$D/assembly"
python3 verification/links.py
```

