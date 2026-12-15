# Arbitrary bipartite vertex replacements preserve four colours

**Theorem.** Let G be a finite simple cubic graph with a
2-homogeneous four-colouring. Delete any vertex u and replace it
by any connected simple cubic bipartite graph H minus one vertex z.
Match the three cut edges by any bijection. The resulting graph
has a 2-homogeneous four-colouring. All old vertices other than u
may keep their original colours. This operation may be iterated.

**Consequence for minimal obstructions.** Suppose G is a smallest
connected bridgeless cubic graph outside the seven-graph list E of
[PROOF.md](PROOF.md) having no 4-solution. In the case where G
itself is 3-edge-connected, **no nontrivial three-edge cut of G
has a bipartite shore**. The qualification on G matters if the
reduction there gives a core with a marked edge.

This uses the matching facts of [BIPARTITE.md](BIPARTITE.md)
and the structural argument about signed braces in
[ADJACENT.md](ADJACENT.md). The outside graph in this theorem
need not be bipartite.

## 1. The local statement

Write the exterior colours at the three ports of $H-z$ as A,A,B,
where $A\ne B$. At each port prescribe a list of two permitted
port colours, neither equal to the corresponding exterior colour.
Suppose the three lists have a common colour C. Use D for the
fourth name. We claim the pole can be filled properly, satisfying
the lists and giving each vertex two neighbour colours including
the exterior labels at the ports.

This proves the theorem. A former neighbour of u sees two other
vertices besides u. When their colours differ, the permitted list
for the replacement neighbour consists of these two colours. When
they agree, use the two colours avoiding that neighbour's own colour
and the common colour. These lists all contain the old colour of u.
Each of the three distinct old vertices makes just one such request.

The local statement is itself preserved by replacing any internal
vertex of a successful pole by another pole satisfying the statement.
Use the same argument at its three neighbours. When one of the
three links is an exterior link of the original pole, use its
original list and exterior colour directly. The old colour still
belongs to that list. Simplicity ensures that the three requests
come from different incidences.

## 2. A bipartite brace

First suppose H is 3-edge-connected and has no nontrivial
three-edge cut. This gives a brace by the Hall argument in
BIPARTITE.md. Write $z\in Y$ for the removed vertex, and
$x_1,x_2,x_3\in X$ for its neighbours, in the order of the
prescribed exterior colours A,A,B.

We use the binary criterion of Section 1 of BIPARTITE.md.
For H or H minus any one edge, a signed binary labelling on
one part making all rows of the other part nonconstant exists
if the signed matching signs vary. The matching digraph is
strong in either orientation, also after one edge deletion,
by the cut calculation in Section 3 of that file. A negative
incidence reads a binary label complemented.

**Exterior binary prescription.** We can give $Y-z$ the labels
A,B so that all vertices of X see two colours, counting the
given exterior A,A,B at the three ports. In H flip the sign on
$zx_3$. Signed matching signs must vary. Otherwise the ordinary
sign depends only on the edge at z, with both signs occurring
since every edge is in a perfect matching. The one-vertex sign
lemma of BIPARTITE.md excludes this. Apply the binary criterion
and complement the labels globally to have A at z before reading
the flip.

Consider binary assignments on X making every row of $Y-z$
nonconstant. If there is one with the three ports identical,
call that label C and the other D. Combining with the exterior
binary prescription proves the claim. In particular this covers
ordinary det-extremal H. In that case flip one incidence at z
and label X by the same signed criterion. The unsigned graph
does not allow all its rows nonconstant, so precisely the omitted
row at z must be constant.

Assume now that the three ports cannot be identical. To make
$x_i$ the singleton of the three, delete $zx_i$ and put a
single negative sign at z on one of its two remaining incidences.
If the signed matching signs vary we obtain an assignment with
the other two port colours equal. By the assumption $x_i$ must
differ. The only possible failure of this construction is

* **Case I.** For some i the graph $H-zx_i$ with one flip at z
  has constant signed matching sign.

We treat this case in Section 3. Otherwise all three singleton
positions are available. If some list allows D, give that port
D and the other two C. Use the exterior binary prescription
as before.

If no list allows D, the lists are $\{B,C\},\{B,C\},\{A,C\}$.
On X choose the assignment giving B at $x_1$ and C at $x_2,x_3$.
For the opposite part use H minus $zx_3$, flipping one of the
two remaining incidences at $x_3$. If the signed matching signs
vary, use the binary criterion to label Y by A,D with A at z.
All rows of X are nonconstant except that the two remaining
neighbours of $x_3$ agree in their actual labels. Restore the
exterior B there, so $x_3$ too sees two colours. The internal
palettes are disjoint and the exterior colours at the other
two ports are the required A. This leaves only

* **Case II.** The graph $H-zx_3$ with one flip at $x_3$ has
  constant signed matching sign.

## 3. The two one-flip cases

For the distinguished edge use the chain decomposition in
Sections 3 and 4 of ADJACENT.md. The proof in those sections
allows either bit at each endpoint, keeping the negative
incidence when the bit is one. Here there is a one at the first
endpoint z and a zero at the last in Case I, and the reverse
in Case II. There are no earlier three-cut substitutions within
this brace.

For clarity, remove the distinguished edge and contract its two
degree-two endpoints by identifying each pair of remaining
neighbours. In the resulting bipartite graph with two degree-four
vertices, the four signs at a merged vertex are equal when its
old bit was one, and split into two opposite pairs when it was
zero. This is the cofactor sign calculation in ADJACENT.md.
Split at the tight four-edge cuts there. Its Pfaffian brace
argument reduces the intervening sections to the two-vertex,
Heawood and eight-cycle blocks described in that file. The
four-parallel-edge case would connect the two forks as $K_{2,2}$,
with both sign bits equal. Indeed the four signs agree in each
of the two row pairs and in each of the two crossed column
pairs, up to global reversal on one side. Thus the chain has at
least one intervening block.

We show in these cases that all three ports can use C. The check
uses only A,B,C relabelled 0,1,2. Starting at the deleted vertex
z, take the boundary colours at the two opening fork vertices
and at the opposite endpoint of the distinguished edge in that
order. In Case I the exterior word is 001 or 010, up to
interchanging the two opening positions. In Case II it is
necessarily 001. These are precisely the three tests below.

Use the transfer of Section 5 of ADJACENT.md. A wire letter is
the ordered pair of distinct colours, the processed end first.
All vertices use the ordinary rule in this application. Start
with the two letters $(b_1,2),(b_2,2)$ where b is the test
word. In the opening fork these are the two exterior incidences
at the first two ports. Pass through the four-link blocks with
the sign and origin flags of that section. Only a state with
the opposite sign bit to the initial one can close. After the
closing fork both unprocessed ends must have colour 2, the
colour of the last port. The two processed ends together with
$b_3$ must use exactly two colours. These are all the tests at
the last port.

[replacement.py](verification/replacement.py) computes the
three finite closures. It uses only the ordinary choices in
the tables of [double.py](verification/double.py). In particular
the Heawood relation is computed with no substitution and the
first eight-cycle table is the ordinary one. For each combination
of the origin and sign flags the program keeps minimal sets of
four-wire words. It applies every allowed block and permutation,
adding a resulting set unless it contains one already covered.
A new smaller set may replace an older one. Every permitted
closing with the required bit must pass the final test.
Monotonicity and finiteness justify the computation at arbitrary
length, as in ADJACENT.md.

| Case | Exterior word | Four-link states processed | Terminal sets tested |
|---|---|---:|---:|
| I | 001 | 82 | 18 |
| I | 010 | 72 | 18 |
| II | 001 | 115 | 43 |

All pass. This proves the local claim for a brace.

## 4. General connected H

If a 3-edge-connected cubic bipartite H has a nontrivial three-edge
cut, cap both sides with new vertices. Both smaller graphs are simple
3-edge-connected cubic bipartite graphs by the argument in
BIPARTITE.md. In the side containing z apply the local claim
inductively. The other side replaces its cap vertex, so the
preservation observation of Section 1 applies. This also covers
z adjacent to the cap vertex.

Otherwise, for an H with a two-edge cut use the two simple end
poles and intervening rungs of Section 4 of BIPARTITE.md. The
ordinary ends have patterns L and R, still available after any
number of ordinary rungs. These are the notation and transition
table of [PROOF.md](PROOF.md).

If z is in an end, apply induction to the simple closure of
that end. If z is not an endpoint of its closing edge, open the
edge again. Its internal colouring offers both L and R by the
two permitted outside choices at each port. Match to the other
end with all rungs absorbed there. If z is a port, let u be the
colour on the surviving end of the former closing edge and b
the prescribed exterior colour there. On the other side choose
L in the form $(u,b,t,u)$, with t the second permitted neighbour
colour at the surviving end, distinct from u and b. This puts
u at the new port seeing b, so its original list is respected.

Finally suppose z lies on a rung. Absorb the other rungs towards
it from both sides. Place C on the surviving vertex w of this
rung. On each side use L of the form $(C,b_i,t_i,C)$, where
$b_i$ is the exterior colour at the port formerly joined to z.
There are two choices of $t_i$, avoiding $C,b_i$. The two
$t_i$ can be chosen to give exactly two colours together with
the prescribed exterior colour at w. Indeed fix the first choice
and use the second two-element list in the two-option argument
of FORESTS.md. All three ports have C. This finishes the proof
of the theorem.

## 5. The exceptional closures at a three-edge cut

Suppose G as in the consequence has a nontrivial three-edge cut
with one bipartite shore. The ports of either side are distinct,
since a repeated endpoint would expose a smaller cut on deleting
that endpoint from its shore. A bipartite shore has all ports in
one part by counting degrees modulo three. Cap each shore by
one vertex to obtain the simple 3-edge-connected cubic graphs
H and K, with H bipartite. If K is 4-soluble, replacing the cap
vertex by the original bipartite shore works by the theorem. By
minimality and [PROOF.md](PROOF.md), it remains to consider K
equal to $K_4$, A, B or J.

For $K_4$ this is exactly a single vertex of H expanded to a
triangle. By [EXPANSION.md](EXPANSION.md) the only failure is
B, already excluded.

For A, B and J it suffices to treat the case where H has no
nontrivial three-edge cut. Indeed in a split of H first use the
smaller cap containing the distinguished vertex. Then perform
a further bipartite replacement at the new cap vertex by the
theorem. Thus suppose H is a brace.

If H is det-extremal, use the boundary relation R of
[Hao, Liu and Romaniello, Lemma 3.5](https://arxiv.org/pdf/2611.16649#page=9)
as in [EXPANSION.md](EXPANSION.md). At each of the 34 possible
deleted vertices in A, B and J there is a direct check that
the remaining pole fits a triple with two colours on the H
ports and at most three colours overall. This is a subcase
of R. Permutation of positions causes no restriction.

Otherwise use disjoint binary palettes on H. On X arrange
that every Y row is nonconstant by the binary criterion. This
gives port colours p using exactly two labels. Fixing an internal
colouring of $H-z$ gives two possible exterior colours at each
port independently. Encode the allowed pair at i by excluding
$p_i$ and a further label $f_i$. A **box** here is the tuple
$(p_1,p_2,p_3,f_1,f_2,f_3)$, up to simultaneous relabelling.
There are 74 types since only $p_i\ne f_i$ is required.

* For B, J and the square vertices of A, take any ordinary
  binary solution on the other part of H. The three lists
  have a common permitted colour, the old colour of z. Thus
  the six entries of the box use at most three colours.
* For a triangle vertex of A we instead arrange that at least
  one $f_i$ is outside the pair of labels in p. On $Y-z$
  require nonconstant rows at $X-\{x_1,x_2,x_3\}$ and require
  the two remaining neighbours of $x_1$ to be equal. To do
  this identify those two variables. Before identification
  any k positive number of the specified three-element rows
  has at least $k+2$ neighbours by the brace surplus proved
  in BIPARTITE.md. After identification it has at least $k+1$.
  Hence choose a pair from every row so that the pairs form
  a forest, by the forest selection argument of
  [TRIANGLES.md](TRIANGLES.md). Give opposite binary labels
  across those pairs. The resulting equal inner neighbours
  at $x_1$ make their common label the extra forbidden colour
  $f_1$, which belongs to the Y palette.

For these two bullets the checker tests **every** box of the
specified kind. For a position of A, B or J it fixes p as
the exterior colours there and tries all choices of the port
colours avoiding $p_i,f_i$. It directly checks a witness in
the opposite pole. All 906 tests and the 34 tests for R pass.
This establishes the consequence for three-edge cuts.

## 6. Reproduction

The structural input about the one-flip cases is the signed
brace decomposition of ADJACENT.md, which uses
[Ye and Zhang's Pfaffian brace theorem](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i4p37/pdf#page=4).
No matching-sign characterization for a general non-bipartite
graph is being assumed. The finite transfer and exceptional
cap checks are run by

```bash
python3 verification/replacement.py
```

