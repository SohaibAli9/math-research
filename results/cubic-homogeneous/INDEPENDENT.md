# Prescribing the vertices that must see both other colours

**Theorem.** In a connected bridgeless simple cubic graph H, let
S be any specified independent set. There is a proper colouring
with three labels in which every vertex of S sees two colours,
with just the following exceptions.

* H is K4, for any S.
* H is K3,3 with one vertex expanded to a triangle and S is the
  common neighbourhood of the two remaining twins in that part.

There is no requirement on neighbourhoods outside S. In particular
this statement by itself does not give a fall 3-colouring. Below
we also give a substitution rule that does enforce every
neighbourhood in the resulting graph.

## 1. Independent vertices and affine offsets

All labels in this section lie in the field of three elements.
For every vertex u outside S make a variable x_u. Use a row
x_u - x_v for each edge between two variables. For each vertex
in S use the row x_a + x_b + x_c on its three neighbours. Each
row must be nonzero. The sum condition means the neighbours have
exactly two colours, since the field has three elements. Thus
a solution gives the theorem by colouring each vertex of S
with its missing neighbour colour, and conversely.

Allow an arbitrary additive constant in each row. Here are all
the possible pairs (H,S) in which some choice of constants
can make the system insoluble.

1. K4, with S empty or a single vertex.
2. K3,3 with S an entire part.
3. K3,3 with one vertex expanded to a triangle, with S as in
   the theorem.

Apply the [classification of ternary constraints](TERNARY.md).
Each variable occurs three times. The incidence graph between
rows and variables is H with each edge between two variables
subdivided by its row. It is connected and stays connected
on deleting any vertex. Indeed a cut vertex in a bridgeless
cubic graph is impossible and subdividing any edge preserves
2-connectivity here. Therefore the row graph stays connected
on deleting a row. A path in the incidence graph projects to
a walk of rows.

Two variables with proportional columns must be nonadjacent twins
whose three neighbours are in S. If they shared an edge row,
their coefficients there would be opposite. They cannot share
another edge row by simplicity, so the other two shared rows have
equal coefficients, impossible for proportional columns. After
combining twins there is no unary row, except when an original
sum row has all three of its variables merged. Those three twins
and their three common neighbours exhaust H by connectivity,
giving K3,3 as in item 2.

This disposes of the cycle case of the classification. In its
four-row case all distinct column supports have size three.
With two supports some row is unary, already excluded. With
three supports there is one row of length three. It is a sum
row and uses all three variables with no repetitions, so no
twins were combined. The other three rows have length two and
must be the three edge rows, giving K4. With four supports
every row is a sum row on three original variables. Its matrix
is the four by four all-ones matrix minus the identity, up to
permutations. It has rank three over this field, not two.

In the six-row case every pair of effective variables appears
in its own binary row. Every sum row must then contain one
combined pair of twins and one singleton. There cannot be two
different combined pairs, since their common row could not
contain four original variables. If there are no twins, all
rows are edges of K4. Otherwise the three other effective
variables form an ordinary triangle and each is linked to both
twins through a vertex of S. This gives item 3.

With all offsets zero the K3,3 case is soluble by using both
of two labels on its variable part. K4 has no proper three-
colouring. In item 3 the three variables on the triangle take
three different values. Adding the sum of the twin labels to
each gives zero in one row, proving impossibility and completing
the theorem.

## 2. A substitution rule for full solutions

Fix an independent set S in a connected bridgeless simple cubic
base H. Replace each vertex outside S by a graph with three
labelled ports, one for each old incident edge. Inside a piece,
prescribe an ordered triple of field colours at its ports. Assume
the following local property for that triple.

* At a port leading directly to another piece allow any exterior
  field colour different from the port colour.
* At a port leading to S one can use the same permission, or
  require the exterior colour to be a fixed fourth label. For
  each vertex of S use one of these two conventions at all its
  incidences.
* For **every** permitted choice of these exterior colours,
  the piece can be filled properly, respecting the prescribed
  triple, so that each vertex of the piece sees exactly two
  colours including any prescribed external neighbours.

In this description a single vertex can serve as several ports.
If a piece admits a prescribed triple it also admits every
global permutation of its three field labels, by relabelling.
Assume the assembled graph is simple cubic.

**Substitution theorem.** If the prescribed triples can all be
taken nonconstant, the assembled graph has a 4-solution. It has
a 3-solution if the local extensions all use field colours and
no fourth label was prescribed. Constant triples are also allowed
without qualification for base pairs outside the three-item
list in Section 1.

To see this, orient each port triple p_u by an arbitrary sign
and translate it by a variable x_u. Every direct link gives
an affine difference row for properness. Each vertex of S
gives an affine sum row for two neighbour colours. Give it
the fourth label where prescribed and its missing field colour
otherwise. This meets the hypotheses for filling every piece.
It remains to show that signs can avoid the exceptional cases.

For K4 with no S and for the expanded K3,3 in item 3, the row
matrix after combining identical columns is an oriented incidence
matrix of K4 up to signs on rows and variables. In item 3 simply
negate the combined variable. By the classification, failure with
offsets means the offsets lie in the column space. Indeed the
constraints forbid translated equalities along the edges, and
the consistency of the three-edge cycles in case 4 of TERNARY.md
means these forbidden differences are vertex-potential differences.
Any vector in that space supported on the three edges at a
single vertex must be a multiple of that vertex's column,
since the other three vertices form a connected graph.

For K4 with a single vertex in S the three variables contribute
three differences and their sum. These four rows have rank two
and give the pencil in case 2 of TERNARY.md. Failure again
requires the offset vector to lie in the column space, by the
common zero. Within that two-dimensional space vanishing on
the one row away from a given vertex leaves just the line
spanned by its column.

In either situation reverse the sign at a single nonconstant
triple. The offset change is supported on its three incidences
and is not a multiple of its column, since the three port values
are not all the same. Both sign choices cannot fail.

Finally suppose H is K3,3 and S a part. The three rows have the
same variable sum. Failure requires the three offsets to use all
three values. If a port triple uses two labels, its sum is
nonzero. Negating it changes the total offset sum, so one
choice gives nonzero sum and cannot be rainbow. Otherwise all
three triples are permutations. Use their independent label
permutations to agree at corresponding vertices of S. The
offsets are then all zero. This proves the substitution theorem.

### Examples

* A triangle accepts the three distinct port colours with every
  proper exterior choice from those three labels. A vertex-deleted
  3-connected det-extremal bipartite cubic graph accepts a
  two-colour port triple by [HLR, Lemma 3.5](https://arxiv.org/pdf/2611.16649#page=9).
  Thus on an arbitrary connected bridgeless simple cubic base,
  replacing a vertex cover by any mixture of those pieces gives
  a fall 3-colouring. The case of triangles only is also
  covered by [TRIANGLES.md](TRIANGLES.md).
* In a simple 3-edge-connected cubic graph take disjoint triangles
  and an independent set W with no edge to a selected triangle.
  Suppose each remaining vertex has exactly two neighbours in W,
  or has all three neighbours among the vertices with exactly two
  neighbours in W. Then the graph has a 4-solution. Indeed,
  contract the triangles. The quotient is simple cubic and
  bridgeless. A parallel pair after contraction would give a
  two-edge cut, or just two triangles with three links. In the
  latter case the triangular prism is already solved. A vertex
  outside the selected triangles cannot meet two vertices of
  one triangle except in K4, excluded by the hypotheses.

  Take S to be W together with the vertices having three neighbours
  of the first kind. Prescribe the fourth colour at W. The vertices
  with two W neighbours act as single-vertex pieces with constant
  port triples. They always see the fourth colour and a single
  other field colour. The contracted triangles have nonconstant
  port triples. The K4 and expanded K3,3 exceptions of Section 1
  can only cause trouble if every piece is constant, by the
  one-sign-change argument. With no triangles, [MATCHING.md](MATCHING.md)
  already applies. In the exceptional K3,3 pair every variable
  vertex is adjacent to S, so no triangle piece occurs and the
  offsets are zero. This proves the claim.

## Direct checks on the independent-set assertion

[The check](verification/independent.cpp) takes the connected cubic
lists in [CENSUS.md](CENSUS.md) through order 20. It keeps bridgeless
graphs. A verified full three-colour solution certifies every subset
at once. Otherwise the program enumerates independent sets, searches
the proper three-colourings with the first edge fixed by symmetry,
and removes a set from the pending list only when a colouring works
on it. An independent set left pending after this search is a
negative instance.

There were 542,145 connected bridgeless inputs, with 505,130 full
three-colour witnesses and 37,015 graphs checked via the subset
search. The negative pairs were K4 with the empty set or a singleton,
and graph6 `GCY^B_` with vertices 4,6,7 prescribed. In the latter
input these are the neighbours of both 1 and 2. The remaining
vertices 0,3,5 form a triangle.

```bash
g++ -std=c++20 -O3 -march=native verification/independent.cpp -o "$D/independent"
for n in 4 6 8 10 12 14 16 18 20; do
    "$D/independent" < "$D/c$n.g6"
done
```
