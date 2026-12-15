# Two questions on homogeneous colourings of cubic graphs

**Partial result. Neither general conjecture is settled here.** No
example requiring five colours and no infinite family of bridgeless
exceptions was found. All statements below use finite simple graphs.
A solution is a proper vertex colouring giving exactly two colours
on every open neighbourhood.

The targets are Lužar and Soták's
[Problems 5.1 and 5.2](https://arxiv.org/pdf/2511.02892#page=6).
The [screening record](SCREENING.md) gives the quantifiers, the
[Lean statements](https://github.com/google-deepmind/formal-conjectures/blob/9bcc9b619788fd8cc98b530b208f708f0d0e7244/FormalConjectures/Arxiv/2511.02892/HomogeneousColouring.lean)
and the limits of the prior-art search. The
[bipartite case](https://arxiv.org/pdf/2611.16649) is prior work.

## Results

**Almost all cubic graphs admit three colours.** For a uniform
simple cubic graph on n vertices the log of the number of named
three-colour solutions divided by n tends in probability to
$\tfrac12\log(3/2)$. This holds for labelled graphs and uniform
isomorphism classes, including when restricted to connected
bridgeless graphs. The [three-colour proof](FALL.md) uses small
subgraph conditioning and gives a positive limit law after
rescaling. The [four-colour proof](RANDOM.md) gives an explicit
asymptotic count using the cycle lengths of the graph. The proofs
share the configuration and lattice calculation in RANDOM.md.
These are density results. Infinitely many exceptions are still
possible.

**Covers.** Almost all random lifts of any fixed cubic graph
have exponentially many three-colour solutions, even when the
base is one of the seven exceptions. For each connected base
there is an explicit connected cover in every degree at least
two with four colours, and in every degree at least three with
just three colours. For K4 and all three larger F graphs, **every** connected
regular cover with
a nontrivial abelian quotient of its covering group admits four
colours. A colouring need not descend to the base.
[Cyclic covers of K4](CYCLIC.md), [prism pieces](PRISM-LIFTS.md),
[Three colours and all moments](FALL-LIFTS.md),
[four colours](LIFTS.md) and [constructions](COVERS.md)

**Every cubic graph with at most 26 vertices per connected component
satisfies Problem 5.1.** There are exactly seven connected bridgeless
exceptions to colourability in this range. They have orders
4, 10, 10, 10, 14, 16 and 22. Each is impossible with every palette.
The [census and replay instructions](CENSUS.md) give the provenance
and limits of the computation. On 2,220,297,317 connected graphs
the searches checked four-colour witnesses for 2,219,147,061 and
found the workshop's subdivided-prism obstruction in 1,150,249.
The remaining seven graphs are the bridgeless exceptions.

**The main reduction** in [PROOF.md](PROOF.md) is independent of
the large census. It gives the exact equal-pair characterization,
constructs the seven exceptions and reduces Problem 5.1 to its
connected bridgeless case. Outside the seven, a smallest connected
bridgeless graph without a 4-solution must be 3-edge-connected or
come from such a graph by replacing one edge with a diamond.
Both general problems would follow from the proposed classification
of these cores at arbitrary order, which remains unproved.

**Three-edge cuts.** [The assembly theorem](ASSEMBLY.md) proves
the seven-exception classification for connected bridgeless
graphs whose simple cyclically 4-edge-connected cubic topological
minors all have order at most 12. It allows arbitrarily many
pieces and arbitrary sets of marked edges in the reduced graph.
[The bipartite replacement theorem](REPLACEMENT.md) permits
replacing any vertex of any graph with a four-colour solution
by an arbitrary vertex-deleted connected cubic bipartite graph.
In particular a smallest new 3-edge-connected obstruction in the
main reduction cannot have a bipartite side of a nontrivial
three-edge cut.

### Three operations on a cubic bipartite graph

For a connected simple cubic bipartite starting graph, the following
statements concern the non-bipartite graphs obtained by the
operations. They use the [bipartite theorem and boundary results
of Hao, Liu and Romaniello](https://arxiv.org/pdf/2611.16649).

| Operation | Conclusion | Argument |
|---|---|---|
| Insert a diamond on one edge | Four colours suffice | [Matching signs and a one-vertex sign lemma](BIPARTITE.md) |
| Replace one vertex by a triangle | Four suffice except for the cube input, giving B | [Three rooted cores](EXPANSION.md) |
| Replace the endpoints of one edge by two triangles | Four suffice except for the K3,3 input, giving A | [Cuts, signed matchings and finite transfer](ADJACENT.md) |

Here a diamond is K4 minus an edge, attached by its two tips.
The two exceptions A and B have no solution with any palette.

### Further infinite classes and an obstruction to recolouring

* **Symmetry.** Among connected cubic graphs with an abelian
  automorphism group acting with at most two vertex orbits, only
  K4 and G(7,2) fail. Every other member has a 4-solution. This
  covers all generalized Petersen graphs. The proof uses an
  eight-cell circle construction and a finite list of checked
  witnesses. [Proof](ABELIAN.md)
* **Small cuts.** The seven-graph list suffices for connected
  bridgeless cubic graphs of carving width at most four, and
  more generally when every simple 3-edge-connected cubic
  topological minor has order at most 14 or carving width at
  most four. In the cyclically 5-edge-connected class of width
  at most five and order at least ten, only G(7,2) fails.
  [Finite-state arguments and checks](WIDTH.md)
* **Partial solutions.** In a subcubic graph impose the two-colour
  condition only at vertices of degree three. Four colours suffice
  if those vertices induce a graph without a K4 minor. This allows
  any starting cubic graph with diamonds on all edges of an edge
  cover. [Cactus construction](CACTUS.md) and
  [series-parallel extension](SERIES.md)
* **Vertex partitions.** In a connected cubic graph outside K4,
  three colours suffice when removing disjoint triangles leaves
  only paths of order at most three. For 3-edge-connected graphs
  this holds through path order five. Four colours suffice if
  removing an independent set leaves edges and three-leaf stars.
  [Triangles](TRIANGLES.md), [longer paths](PATHS.md) and
  [independent sets](MATCHING.md)
* **Prescribed independent set.** Apart from K4 and one prescribed
  set in the eight-vertex triangle expansion of K3,3, every
  connected bridgeless cubic graph has a proper three-colouring
  satisfying the neighbourhood condition on any specified
  independent set. The proof classifies obstructions to avoiding
  affine equations over the field of three elements when each
  variable occurs at most three times. It gives a substitution
  rule for full solutions.
  [Equations](TERNARY.md) and [applications](INDEPENDENT.md)
* **Prescribed pseudoforest.** In any simple 3-edge-connected
  cubic graph other than K4, four colours suffice to impose
  the neighbourhood condition on any vertex set inducing at
  most one cycle per component. Outside two small graphs the
  remaining vertices need only three labels. Replacing those
  remaining vertices by vertex-deleted cubes gives a theorem
  about full solutions. [Forests](FORESTS.md) and
  [pseudoforests and substitutions](PSEUDOFORESTS.md)
* **Trails and palette size.** Every solution gives paths pairing
  the vertices, but the paired endpoints need not be adjacent.
  No solution uses more than two thirds as many colours as there
  are vertices. The sharp leading fraction at growing girth is
  one third. [Bounds and equality cases](TRAILS.md)
* **Recolouring.** Even on non-bipartite cubic graphs of arbitrarily
  large girth and cyclic edge-connectivity with three-colour
  solutions, keeping the singleton choices can force arbitrarily
  many colours. No sequence of solution-preserving two-colour
  switches can change those choices in the basic construction.
  [Family and proof](RECOLOURING.md) and
  [other unsuccessful strategies](exploration/NOTES.md)

The [formal certificates](FORMALIZATION.md) prove all seven
impossibility results and the graph hypotheses in a standalone
Lean model. In particular any proposed threshold in 5.2 must
be at least 22. The general reductions and finite-state arguments
are written proofs with executable checks. The [audit record](AUDIT.md)
distinguishes these results from exploratory evidence. No independent
external review is claimed.

## Quick verification

Run from this directory with Python 3.13. No third-party Python package
is required. The basic verifier runs independently of the census.

```bash
python3 verification/verify.py --suite
```

[verify.py](verification/verify.py) accepts a small graph6 string or
a JSON file with integer `n`, an undirected edge list `edges` on
vertices 0 through n-1 and an optional `witness` array of natural
numbers. It rejects loops, duplicate edges and invalid vertices.
The two searches use fixed-palette assignment and unrestricted
equality branching respectively. A palette limit means at most that
many colours. Use `--surjective` to require every label. Both searches are exponential in the worst case.
For example,

```bash
python3 verification/verify.py --example J --colours 4 5 6
python3 verification/verify.py --example K33 --colours 3 4
```

The first graph is G(7,2), impossible with every palette. The second
is K3,3, for which the minimum is four. The bigger computations
have separate replay instructions so no data download is needed
for the short checks.
