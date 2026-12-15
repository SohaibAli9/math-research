# Screening record, 14 December 2026 UTC

Borut Lužar and Roman Soták, section 5, p. 6 of A. Onderko (ed.),
[Open problems of the 33rd Workshop on Cycles and Colourings](https://arxiv.org/pdf/2511.02892#page=6)
(2025). A 2-homogeneous colouring is proper and every open neighbourhood
has exactly two colours. Graphs are finite, simple and undirected.

> Problem 5.1 If a cubic graph admits a 2-homogeneous coloring, then 4 colors are always sufficient.

Problem 5.2 asks whether connected bridgeless cubic exceptions to
2-homogeneous colourability have bounded order. The exact quantifiers in
[the Lean transcription](https://github.com/google-deepmind/formal-conjectures/blob/9bcc9b619788fd8cc98b530b208f708f0d0e7244/FormalConjectures/Arxiv/2511.02892/HomogeneousColouring.lean)
are

```lean
∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
  N < Fintype.card V → G.Connected → G.IsRegularOfDegree 3 →
  (∀ u v, G.Adj u v → ¬ G.IsBridge s(u, v)) →
  ∃ c : V → ℕ, IsHomogeneousColoring G 2 c
```

[Both statements](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB2511.02892%C2%BB/HomogeneousColouring/)
are tagged research open with proof placeholders. Problem 5.1 quantifies
over all cubic graphs, including those with bridges and disjoint unions.
The palette in its conclusion is Fin 4, with no surjectivity requirement.

## Bounded prior-art check

* [Janicová, Madaras, Soták and Lužar (2017)](https://dlib.si/stream/URN%3ANBN%3ASI%3ADOC-8L0DJRCU/25688b45-2a8d-433b-8e3b-297e461d9763/PDF#page=155),
  Proposition 2.1 and Theorems 1.2 and 1.3, encode neighbourhood triples
  as non-monochromatic, non-rainbow (NMNR) hyperedges. For the bipartite
  case one can refine colours by the side of the bipartition to achieve
  properness. In general the original edges impose additional inequalities.
* [Madaras and Šurimová (2023)](https://dml.cz/bitstream/handle/10338.dmlcz/151530/MathBohem_148-2023-1_8.pdf)
  give prism results and observe that deleting a vertex of the cube
  gives a triangle-free obstruction when all degree-two vertices must
  also see two colours. Our partial problem leaves those vertices free.
  Their full homogeneity palette means an interval of attainable local
  counts, which can be a singleton.
* [Hao, Liu and Romaniello (2026)](https://arxiv.org/pdf/2611.16649),
  Theorem 1.1 settles the bipartite case with four colours. Section 4
  explicitly asks the general 5.1 again and observes that connected
  claw-free cubic graphs other than K4 admit fall 3-colourings.
  Their Lemma 3.8 explains why splicing two already colourable graphs
  along an edge of each preserves a common palette bound.
* The workshop gives a triangular prism with one triangle edge subdivided
  as a local obstruction. Its sole attachment to the rest of a cubic graph
  is a bridge. K4 itself is a single bridgeless exception.
* Searched English spellings of homogeneous and homogenous colouring,
  cubic graphs, NMNR, bridgeless, the authors' names, both arXiv IDs
  and the Lean theorem names, including web searches targeting Mathlib,
  OEIS, GitHub, Palomar and certXiv. Also examined the [2019 slides](https://luzar.fis.unm.si/materials/Bled19_Luzar.pdf),
  [Palomar](https://palomar-registry.org/) and the [certXiv archive](https://certxiv.org/archive).
  A direct title scan included 1,209 distinct Palomar entries across
  the 2026 math.CO and 05C15 daily lists and 100 certXiv article URLs.
  The [formalization issue](https://github.com/google-deepmind/formal-conjectures/issues/9432)
  also identifies both general questions as open. Exact-name GitHub
  issue searches found only the [transcription PR](https://github.com/google-deepmind/formal-conjectures/pull/9434).
  No general solution was found in the records checked. This is a
  dated search, not evidence that work elsewhere cannot exist.

## Scope and plan before solver construction

The first question tests whether the sharp bipartite palette bound extends
to every colourable cubic graph. A single graph with a colouring and a
proof excluding four suffices for a negative answer. The second asks whether
obstructions persist arbitrarily far beyond the examples. One needs an
unbounded family with all hypotheses checked, or a proof of an order bound.
A census alone cannot decide either universal positive statement.

Build a standard-library checker with independent palette and equality
searches. Check small cubic graphs, then examine boundary colour patterns
of subgraphs with a few missing edges. Analytically, select the equal pair
within each neighbourhood and contract required equalities. Look for an
unavoidable contradiction or a lower bound on the chromatic number of the
remaining inequality graph. A singleton choice at each vertex need not be
reciprocated.

## Additional sources consulted during the proofs

The [Ye and Zhang paper on Pfaffian braces](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i4p37/pdf)
gives the general and cubic tri-sum theorems used in the matching
arguments. [Cullen's note on signed hypergraphs](https://jscul.dev/notes/pfaffian-hypergraph-colourings.pdf)
also discusses the relation between Pfaffian signs and binary
nonconstant rows. The short matching-digraph proof is included
here to make the treatment of rows of length two explicit. The
binary criterion alone gives no proper four-colouring theorem
for an arbitrary non-bipartite graph.
## Additional search for the asymptotic statements, 15 December 2026 UTC

Searched for fall three-colourings, partitions into independent
dominating sets, frozen proper three-colourings, and locally
surjective maps to a triangle on random regular and random cubic
graphs. No matching asymptotic count or threshold result was
identified in this bounded search. This is not a priority claim.
The [survey by Wormald](https://users.monash.edu.au/~nwormald/papers/regsurveyfull.pdf)
covers the pairing model, small subgraph conditioning, connectivity
and transfer to unlabelled graphs. [Greenhill, Janson and Ruciński](https://arxiv.org/abs/0907.0958)
discuss lattice factors in small subgraph conditioning for a
different counting problem. [RANDOM.md](RANDOM.md) and
[FALL.md](FALL.md) include their own conditioning and lattice
calculations.

For graph covers the search also included locally surjective
homomorphisms to a triangle, frozen proper colourings and
colouring random lifts. [Nir and Pérez Giménez](https://arxiv.org/abs/2109.13347)
study ordinary proper colourings in this setting. The two-colour
condition on every neighbourhood is an extra restriction.
[LIFTS.md](LIFTS.md) gives its own calculation, including a
finite coefficient certificate. The small-degree constructions
are in [COVERS.md](COVERS.md).
