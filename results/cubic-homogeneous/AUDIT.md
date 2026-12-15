# Audit and limits

**Tier: partial-result.** Neither general conjecture is resolved.
The [Lean certificates](FORMALIZATION.md) cover the seven
exceptions, their graph hypotheses, the prism and a threshold lower
bound in a standalone model. The general arguments are written
proofs with finite checks. No independent fresh-context reviewer has
certified them.
The checks below are a separate self-audit and, where specified,
independent implementations. The search for prior work was bounded,
so priority is not asserted.

## What was checked

The [screening record](SCREENING.md) gives the primary statements.
The local requirement is exactly two colours on the **open**
neighbourhood in addition to properness. A 4-solution can omit
labels. Problem 5.1 allows disconnected graphs and bridges.
Problem 5.2 is about order of connected bridgeless exceptions up
to isomorphism. The empty graph satisfies the colouring implication
vacuously. The bounded census implies no bound on exceptions beyond
its last order. None of the seven negative graphs distinguishes
four colours from an unbounded palette.

The [standalone checker](verification/verify.py) was written before
the discovery searches. It uses no graph library. The fixed-palette
search assigns labels, whereas the unrestricted search merges only
pairs required by neighbourhoods still in three classes. The
backtracking proof in [PROOF.md](PROOF.md) is essential for the
negative result. A failed greedy colouring or a failure to colour
one quotient would say much less. The quotient may have loops
from properness or from collapsing a required inequality.

* The controls enumerate all assignments at small orders, test
  optional versus compulsory labels, verify an empty input, K4,
  K3,3 and the prism, distinguish disconnected graphs from a
  graph with a bridge and reject malformed edge lists.
* Seven named graphs are constructed from their definitions and
  separately decoded from graph6. Their distinctness, degrees,
  bridges and negative answers for 4,5,6 and every palette are
  checked. For G(7,2), an independent word enumeration finds
  20 outer patterns and 1,383 candidate full assignments after
  checking the outer neighbourhoods. None survives inside.
* The two-edge-cut transition table and all the edge-deletion
  claims used as positive lower bounds are checked directly.
  No nonappearance of a pattern in exploratory data is used as
  a negative theorem. In particular switching the two shores
  swaps T with H and L with R.
* A preliminary interpretation of singleton arrows as a perfect
  matching fails already for K3,3. A feasible equality quotient
  may require arbitrarily many colours. The examples in
  [RECOLOURING.md](RECOLOURING.md) have a separate three-colour
  solution. This rules out the proposed fixed-choice proof
  strategy without giving a counterexample to Problem 5.1.

## Large searches

The [census record](CENSUS.md) distinguishes three computations.

1. Domain propagation on connected inputs through 24 checks 3,
   then 4, then a palette as large as the order if required.
2. A separately implemented four-label solver recomputes all
   positive witnesses and checks them against the exact adjacency
   lists. For other cases it either identifies the impossible
   seven-vertex subdivided prism or passes the input to the Python
   checker. A full replay through 24 passed on 125,816,453 inputs.
   The separate minimum-three column is supported by the first
   computation only.
3. The four-label filter connected directly to snarkhunter gave
   the same combined counts and exception types through 24 and
   checked a further 2,094,480,864 inputs at order 26. The sum
   through 26 is 2,220,297,317. Witnesses are checked in memory.
   The final counters and the seven small negative graphs are
   retained, so verifying every positive witness again requires
   rerunning the filter.

The count of graphs containing a subdivided prism is a count of
graphs, not a count of occurrences. The prism finder tests a
triangle, three distinct outside neighbours, two links of a
path between them and an additional common neighbour outside
all six. In a simple cubic graph these force the seven-vertex
obstruction. Its sole edge out must be a bridge. A large false
negative of the colouring search would have had to give a genuine
obstruction or be emitted separately. A mislabeled or duplicate
generator input is a different risk. Completeness relies on the
graph sources, with independent published totals and saved hashes
where catalogues are used. The C generator compiler warning and
versions are recorded in CENSUS.md.

The [marked sweep](WIDTH.md) checked all 730,547,264 edge subsets
on 3-edge-connected inputs through 14. A repeat with explicit
witness validation gave the same failures. It exempts the new
degree-two centres, preserves the constraints at old vertices and
checks every new edge. The two width arguments use finite closure
with monotone lower bounds. Dropping supersets is safe only with
matching interface records. In the five-end calculation every
incoming image is intersected, and history loss is conservative.
The empty and small-order cases are handled separately. C++ checks
using assertions must be built without defining NDEBUG.

## Checks of the structural arguments

**Bipartite operations.** The binary sign argument requires a
strong matching digraph, or reachability of a consistent cycle
from every index. Before deletion a nontrivial cut in the matching
digraph has at least two arcs each way by regularity and
3-edge-connectivity. After deleting a matched pair the digraph
can lose strong connectivity. Only its unique sink is used
for the directed labelling construction. The two possible
crossing choices at a split are tracked separately. The one-vertex
sign lemma applies to simple cubic bipartite caps, not to
arbitrary contractions. The hypotheses of the
[Pfaffian brace theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i4p37/pdf#page=4)
are checked on the simple support, and the
[HLR boundary lemma](https://arxiv.org/pdf/2611.16649#page=9)
is applied only to det-extremal 3-connected cubic bipartite caps
on three local colours.

Two defects in attempted shortcuts were found and corrected.

* The edge-deleted bipartite matrix need not retain matching
  signs of both kinds. The 22-vertex graph in
  [bipartite.py](verification/bipartite.py) exercises the extra
  case in the proof for one subdivision.
* After contracting the two degree-two endpoints there can be a
  four-vertex multigraph with parallel edges. A one-sided change
  of signs is then possible. The 16-vertex regression example
  in that script refutes the earlier simplification. Section 4
  of [ADJACENT.md](ADJACENT.md) includes the two-vertex interior
  and Section 5 keeps the signs on the four open edges. A
  preliminary rung prescription also failed its literal checks
  and was corrected before the final transfer run.

In [EXPANSION.md](EXPANSION.md) all 41,096 required substitutions
get actual edge-end assignments. The bare cube is intentionally
excluded, but a nontrivial neighbouring pole also permitting T
has a separate U check for each candidate singleton. In the
adjacent case the empty internal chain is checked separately
so the sole omitted negative test cannot replace a nonempty
one. The outer transfer returns to its actual step-four families
at step five. A separate direct test on 544,570 connected
bipartite inputs through 26 found only the eight cube and nine
K3,3 choices predicted by the theorems.

**Other constructions.** The [abelian proof](ABELIAN.md) checks
both step orderings, the exceptional wrap of length two, circle
endpoints, and stabilizers for actions that are not free. The
finite remainder requires 83 directly checked solutions and
two presentations of G(7,2). The triangle and independent-set
arguments were also tested over all admissible partitions of
45,981 connected cubic inputs of orders 6 through 18. They gave
1,427 grouped partitions, 1,191 short-path partitions and 121
longer-path partitions. The longer-path test uses a general
three-label search after finding the partition. Its local
extension tables are checked separately.

The [partial-colouring result](SERIES.md) requires controls on
how often terminals are used. An equality consumes both named
occurrences, so a pair propagated to a root must be released
before either occurrence enters the signed row there. In a
noncycle block the released menu need not give U. A diamond
with that input only offers binary tip colours. The proof and
checker therefore allow the option of serving both binary
literals. A separate test through order 11 on connected
subcubic inputs checked 7,178 graphs in the stated class and
the constructive cactus algorithm on 5,511 of them.

**Affine forms.** The comparison of two assignments in the
defect argument compares ratios only away from their common
zero. A repeated support is combined only if its columns are
proportional. A column with three incident rows can have a unary
row away from a shortest cycle. Retaining those rows is why the
signed cycle family in [TERNARY.md](TERNARY.md) is needed.
A separate enumeration tried every offset on the listed small
matrices. On graph inputs the independent-set test covered
542,145 connected bridgeless graphs through order 20. The only
failures were the five independent sets of K4 and one set
in the triangle expansion of K3,3. This test imposes the
neighbourhood requirement only on the designated set.

**Three-edge cuts.** The bipartite replacement theorem needs
only three tests on a brace with one flipped end. In the case
where the flip is at the surviving vertex it is essential that
the exterior singleton is at that vertex. The stronger constant-
port test for arbitrary positions in that case did not pass.
The ordinary four-colour replacement condition was also checked
directly on 1,534,626 bipartite vertex deletions through order 24,
including graphs with two-edge cuts. The general menu computation
uses no symmetry among unused labels within a search, since
a forbidden colour can distinguish two otherwise unused labels.

In [the assembly calculation](ASSEMBLY.md) exterior menus apply
at distinct opposite vertices. That is why the auxiliary
two-position rule is used only in triangle-free pieces.
A recurrence over matchings by their vertex sets checks the
coverage counts, and a different direct calculation through
order ten checks the unmarked assertions with concrete graphs.
Each coverage multiplier counts choices of descriptions.
Isomorphic expanded graphs can have several such descriptions.

**Prescribed forests.** A first attempt required a rainbow
signal at every vertex of an unfillable tree. The three-leaf
example in [FORESTS.md](FORESTS.md) refutes it. The corrected
argument requires rainbows only at possible parents during
pruning. The stronger intermediate proposition allows any
independent set of weak vertices. An independent enumeration
of its signals checked 156,742,431 marked cases through order
14. A direct search also checked 5,275,494 prescribed
pseudoforests, including the forests. The repeated-variable
argument keeps multiplicity when counting occurrences and
uses the separating-row property only after cancelling
opposite incidences. In the cube substitution, the two
twins of the eight-vertex base exception can both take the
fourth label in a full solution. Supplying this label only
on the prescribed forest can be impossible.

**Asymptotic counts.** The entropy estimates for four and three
colours are distinct. With three colours two neighbour slots
are correlated, so treating the slots as independent would give
the wrong answer. The covariance and cycle transition in
[FALL.md](FALL.md) keep this correlation. The Gaussian precision
must be positive on the sum-zero space. A path of nonzero
determinants establishes this for three colours. A positive
determinant at just one endpoint would be insufficient. The
first and second moment type sums agree with literal pairing
counts at orders two and four and, for the three-colour case,
at order six. A separate exact first-moment calculation through
selected orders up to 400 checks the predicted constant. These
are checks on specific steps of the written proofs. The limit
law still allows an infinite family of exceptions.

**Coverings.** The random lift argument cannot use the same
exchangeability of the three neighbour slots as the pairing
model. It uses a stronger three-function norm estimate, checked
by 492,032 integral coefficient comparisons across the two
orders of the labels. For four colours the two local laws have the same second
moments and difference lattices even with the three slots
separated. The [fall lift proof](FALL-LIFTS.md) uses both
conditional and unconditional entropy estimates. The former
keeps the negative correlation of the two allowed labels.
The latter uses exactly the law of the four-colour neighbourhood
with one fixed centre. The singular Gaussian calculation was
checked independently in free integer coordinates for all seven
exceptional bases and K3,3 for the first moment and K4 for
the second. The compatible lattice and the projection volume
are needed to get the determinant normalization right.

For the explicit covers the program verifies
each vertex-to-fibre bijection and each neighbourhood, including
after every component join. It tested 72 connected covers. A
five-sheet cover of J was also supplied to the standalone
verifier as JSON and passed its independent searches.

**Cyclic covers.** A ten-cell candidate was invalidated by
simultaneous changes at two incident edges. The three boxes
in [CYCLIC.md](CYCLIC.md) use independent rounding at every
edge, including corner choices, and the nine auxiliary words
check breakpoints and open intervals separately. The final
14-cell word has been cross-checked against the file after
correcting a transcription error. A direct point test checks
the box bitsets on all the small triples through prime 19.
The grouping of opposite frequencies retains the real parts,
including the factors of two on cosine terms. The reduction
modulo a prime checks nonzero cross products by bounding their
gcd before division. All 139 direct witnesses were rechecked
with the standalone colouring predicate.

For the [F-graph extension](PRISM-LIFTS.md), equal exterior
colours really are required at every lifted prism port. The
checker includes these as neighbours, tests the port lists,
checks all 152 triples of consecutive strips and verifies
the 199 finite witnesses. The ternary interval of the two
moving shifts uses their order of rounding at the common
vertex. The binary incidence argument uses the connected
prime-order translate graph only when the three residues
are distinct. Repeating a residue requires the separate
strip and interval arguments.

**Formal scope.** The Lean checker uses the actual three
neighbours in every row, with the colour set specified by
membership. The spanning witnesses are checked in both deletion
orientations. The graph statements and impossibility results
passed the fresh replay of Examples, including its imports.
A low memory setting in an initial build was too small for the
kernel. The final script caps Lean's own memory setting at 900
MiB with one compute thread. No use of native proof reduction
or extra axioms is needed. The scripts do not prove that the
large catalogues exhaust all isomorphism types.

## Recheck

From this result directory, with D set as in CENSUS.md, the
following use the small executable arguments and saved inputs.

```bash
python3 -O verification/verify.py --suite
python3 verification/structures.py "$D" --through 18
python3 verification/subcubic.py --through 11
python3 verification/replay.py "$D" --receipts-only
python3 verification/receipts.py "$D"
g++ -std=c++20 -O3 -march=native verification/series.cpp -o "$D/sercheck"
"$D/sercheck"
```

The Python checks use explicit exceptions so the -O run retains
the checks. The full regeneration and width calculations have
separate instructions in their respective documents. All checks
are local. No changes were made to the Lean repository.
