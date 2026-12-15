# Search notes

The reusable search sources here are the domain solver in
[solve.hpp](solve.hpp) and its three frontends
[census.cpp](census.cpp), [marks.cpp](marks.cpp) and
[edits.cpp](edits.cpp). Reproduction is documented in
[CENSUS.md](../CENSUS.md) and [WIDTH.md](../WIDTH.md).
The separate Python verifier and second C++ solver were written
to check the results independently.

## Routes that do not suffice

* A distinguished singleton need not point back. In a ring
  construction even simultaneous swaps of arbitrary subsets
  carrying two names cannot change the high-colour pattern.
  [RECOLOURING.md](../RECOLOURING.md) proves this and gives
  a three-colour solution on the same input.
* A natural attempt starts with a proper three-colouring minimizing
  the number of monochromatic neighbourhoods, then changes some
  subset of vertices to the fourth colour. The cube has two such
  defects at optimum and graph6 `K?ABApok?[P_` has only one.
  Neither admits a repair of this kind from any optimum. Both
  have four-colour solutions. The check enumerates all optimum
  three-colourings up to fixing the first edge, then all subsets.
* For four labels, group them into two pairs and count, at
  each vertex, the edges crossing the resulting binary partition.
  Graph6 `ICOf@pSb?` has a 4-solution. In every 4-solution
  and every such partition some vertex has only one crossing
  edge and some vertex has three. Thus one cannot demand a
  maximum cut, or even a cut with two or more crossing edges
  everywhere. One cannot always require a same-side neighbour
  everywhere either.
* The previous two controls are in
  [limitations.py](../verification/limitations.py).
* Arbitrary exterior colours on a cycle and arbitrary replacement
  lists at those neighbours are different tasks. The cycle
  automaton solves the first apart from constant input on an
  odd cycle. It cannot be used to delete a cycle from a cubic
  graph without taking account of the conditions at the exterior
  vertices.
* Many 3-pole profiles in small catalogues are large. Requiring
  hypothetical profiles to pass small closing gadgets still
  permits abstract pairs that cannot be joined. No inference
  that an arbitrary pair of nontrivial three-edge shores works
  is used. The matching-sign argument applies under the bipartite
  hypotheses in the linked proofs.
* A term with a single negative incidence could not be discarded
  in signed matching calculations. The four-vertex piece in
  [ADJACENT.md](../ADJACENT.md) and the analogue of a two-colour
  menu after passing through a diamond in [SERIES.md](../SERIES.md)
  were needed to repair overly strong intermediate claims.
