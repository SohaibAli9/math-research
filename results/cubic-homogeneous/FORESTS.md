# Prescribing a forest of neighbourhoods

**Theorem.** Let G be a finite simple 3-edge-connected cubic graph.
Let S be any set inducing a forest, and let T be its complement.
There is a proper colouring of G with four labels, using at most
three on T, in which every vertex of S sees exactly two colours,
with just the following exceptions.

* G is $K_4$.
* G is $K_{3,3}$ with one vertex expanded to a triangle. Let a,b be
  the two remaining twins in that part, and U their three common
  neighbours. The exceptional sets are $U,\ U\cup\{a\},\
  U\cup\{b\}$.

If the palette on T is unrestricted within the four labels, only
$K_4$ is exceptional. In the eight-vertex case there is even a
full 4-solution. In general the theorem does **not** impose
neighbourhood conditions at T.

The [independent-set theorem](INDEPENDENT.md) has a stronger palette
conclusion and weaker connectivity hypothesis when S is independent.
We again use the [classification of ternary systems](TERNARY.md).
One extra feature here is that the constraints coming from a tree
can be weaker than a single linear condition.

## 1. Boundary signals on a tree

Take a nonempty finite tree P with a boundary edge added at each
missing incidence to bring every vertex to degree three. Its
$|P|+2$ boundary edges end at exterior colours, prescribed in
$\mathbb F_3$. A filling uses the three field colours and a fourth
label on P. It must be proper and every vertex of P must see two
colours, including the boundary incidences. Distinct incidences
can have the same prescription.

A **signal** on the tree assigns field values to its edges, keeping
the boundary values, so that the three entries at every vertex sum
to zero. A directed branch has a computed value at its end, found
by starting with boundary values and replacing two inputs u,v by
$-u-v$ at each vertex. The computed value is a linear form with
coefficient $+1$ or $-1$ on every boundary occurrence of the
branch. If a signal exists it is unique and agrees with all the
branch computations. Its existence is equivalent to

$$
 \sum_{v\in P}\sigma_v\sum_{\text{boundary at }v} x_e=0,
 \tag{1}
$$

where $\sigma_v$ are the alternating bipartition signs. Indeed the
internal contributions cancel in the signed sum. Conversely root
the tree anywhere and compute all edges upwards. Only the root
equation remains, and it follows from (1). When (1) holds, the
three signal values at a vertex are either all equal or all
different.

We mark certain vertices **strict**. Allow the following pruning
operation on P or any remaining tree. Delete a leaf v together
with its neighbour w, keeping the remaining components. Here
leaf means degree one inside the current tree. Mark as strict
every vertex that can occur as w in **some** such sequence,
taking the union over sequences. Call the other vertices weak.
The weak vertices are independent. In fact for an edge uv
process each side from its leaves towards u or v, leaving uv
intact unless one of u,v is deleted with a child leaf. At a
vertex whose children have already been processed, any child
still present is a leaf. If there is one, delete it with its
parent. Other remaining children become isolated. If neither
u nor v was used as parent, just the edge uv remains in their
component, and either end can be the parent.

**Tree lemma.** If the boundary cannot be filled, a signal exists
and its three entries at each strict vertex are all different.

For a tree of one vertex, failure is exactly that its three
boundary labels are constant or rainbow, equivalent to (1).
Otherwise take a leaf v with prescribed exterior colours a,b
and neighbour w. Give w a field colour y different from
$\mu=-a-b$. Then $\{a,b,y\}$ has size two and v can take either
of the other two labels of the four. Once the other neighbours
of w have been chosen properly, some choice for v always works
at w. If those other neighbours differ, choose one of their
colours, at least one of which is available among the two
options. Both options avoid y and so do the two other neighbours.
If the two neighbours agree, avoid that common colour.

Each of the two remaining branches at w forbids at most one
field choice for y. For a boundary incidence this is just its
prescribed colour. For an internal branch apply induction with y
as the new exterior colour at the cut. Only the computed branch
value can fail by (1). Thus failure requires three distinct
forbidden values, namely $\mu$ and the two other branch values.
They sum to zero. This supplies a signal on P, rainbow at w.
Moreover each remaining tree must itself fail at its computed
boundary value. Otherwise that choice of y works on both sides
and at v,w. The induced signals are the restrictions of the
original one. Apply this argument along any pruning sequence.
This proves the lemma.

It is important that only the marked vertices are required to be
rainbow. For example take a three-leaf star and give its leaf
pairs $(0,0),(0,1),(0,2)$. The centre is forced simultaneously
to differ from 0, to be in $\{0,1\}$ and to be in $\{0,2\}$.
The boundary fails even though the first leaf has constant signal.

## 2. A more general system of constraints

Use variables in $\mathbb F_3$ at the vertices of T. In this
section S may have **any** marking with the weak vertices
independent. Use a row for each edge within T, requiring unequal
values. Use a row for each tree P of S, forbidding a signal
rainbow at every strict vertex of P. A row is satisfied if no
such signal exists. Each edge from P to T uses one occurrence
of the corresponding variable. A variable has three occurrences,
possibly in fewer than three rows.

We will prove the following assertion.

> If the system is impossible, G is $K_4$ or the eight-vertex
> expanded $K_{3,3}$. In the latter case the three vertices U
> of the theorem are weak vertices of S.

The result about actual colourings will follow from the tree lemma
and a small check. Several observations about the system will be
useful.

* A tree row is satisfied whenever the signed form in (1) is
  nonzero. We call requiring this its linear constraint.
  For an edge row the linear constraint is the original difference.
* A variable used once in a row has at most one forbidden value,
  fixing the others. If it occurs twice in a tree at distinct
  vertices it has at most two forbidden values. For occurrences
  of the same sign this follows already from (1). For opposite
  signs take a strict vertex on the path between the occurrences,
  which exists since the weak vertices are independent. At this
  vertex the incoming branch signals along the path vary with
  nonzero slope and the third one is fixed. Make one equal to
  the fixed one, which precludes a forbidden signal. In fact
  the three slopes here are $+1,-1,0$ in some order.
* Consequently in any inclusion-minimal impossible set of rows
  every variable present uses three occurrences there. Otherwise
  remove the rows on that variable, solve the others and choose
  its value last. This also applies if some rows have been
  replaced by linear constraints, counting each nonzero coefficient
  there as one occurrence, with total usage at most three.
  In particular a connected incidence component with a deficient
  variable is soluble. Connectivity here is in the bipartite
  graph of variables and rows, ignoring edge multiplicities.
  A constant row is a component by itself.
* The original incidence graph is connected, so in an impossible
  instance every proper subset of rows is soluble. For each
  tree row P we can choose values satisfying all other rows,
  and every such assignment must admit the forbidden signal
  at P.

We argue by induction on the order of G, assuming the system is
impossible and G is not $K_4$. In particular G contains no
diamond. Its two exterior links would give a cut of size two.

## 3. Two ways to contract twins

First suppose a variable x occurs three times at one tree P.
Consider the three incident boundary edges in P, and the smallest
subtree joining their exterior ends, treated as separate leaves.
It has a single three-way junction w. All other internal vertices
of this subtree lie along its three arms.

If some vertex along an arm other than w is strict, one incident
branch contains just one x and an off-arm branch contains none.
Choose x so the two computed signals there agree. No other row
uses x. Starting with an assignment satisfying the other rows
gives a contradiction. Thus all arm vertices other than w are
weak. Each arm has at most one such vertex, by independence.
By simplicity at most one occurrence of x is directly at w.
If exactly one is direct, x and w are adjacent and have two
common neighbours, a diamond. Therefore all three arms pass
through weak vertices $u_1,u_2,u_3$ and w is strict.

Replace $x,w,u_1,u_2,u_3$ by a single new **strict tree vertex**
with the three old remaining links of the $u_i$. This preserves
the forest on S. Indeed in P this contracts the three edges
$wu_i$. The new system is still impossible. To see the direction,
write $l_i$ for the computed value on the remaining branch at
$u_i$. In a forbidden signal the three values at w are
$-x-l_i$. Consequently the $l_i$ sum to zero and are all
different, giving the required forbidden signal on the contracted
tree. Any solution of the contracted system would therefore work
before contraction, choosing x arbitrarily.

A second contraction will be used in Section 5. Suppose two
variables x,y have the same three weak neighbours $u_1,u_2,u_3$,
each in a different tree row. Replace these five vertices by
one **variable** z with the three remaining links of the $u_i$.
Take $z=-x-y$. At a weak $u_i$ the outgoing signal must be z.
If the remaining neighbour is a variable t the old singleton
row thus says $z\ne t$. If it is in S the remaining tree has
exactly the new boundary prescription. Hence a solution after
contraction extends by choosing x,y with the specified sum.

In both operations the five vertices form a copy of $K_{2,3}$
with three outgoing links. Their three exterior ends are distinct
unless the entire graph is $K_{3,3}$. Indeed two links meeting
the same outside vertex would leave a cut of size at most two
around the five vertices and that vertex, unless there is nothing
else. For the first operation on $K_{3,3}$ the three $l_i$ would
all equal the last variable value, precluding a rainbow at w.
That last vertex must be a variable, since putting it in S
would make a cycle. For the second operation on $K_{3,3}$ give
the last variable and z different labels. Again the last vertex
cannot be in S since the $u_i$ are in different trees.

Otherwise the contracted graph is simple cubic and 3-edge-connected,
since every cut lifts to a cut of the same size. Weak vertices
are still independent. The new vertex is not weak and has **no
weak neighbour**, since each old $u_i$ was weak. In the eight-vertex
exception every vertex outside U has a neighbour in U. By induction
the contracted impossible instance must therefore be $K_4$.
Undoing the operation gives the eight-vertex graph with U weak,
as claimed. We may henceforth exclude both configurations.

## 4. A variable occurring twice in one tree

Suppose now that some variable occurs twice in the row P.
Every such variable has its two occurrences at opposite signs.
Otherwise the row excludes at most one value by (1), and the
last occurrence excludes at most one more, so we could extend a
solution of the rows omitting that variable. Call these variables
paired at P. Each other boundary variable is single at P.

**Separation.** In the incidence graph with row P removed,
no component meets both paired and single variables of P.
Otherwise replace the row by its linear constraint. Only the
single variables occur in it, since the pairs cancel. The
component containing the new row has a deficient paired variable.
All other components also have a deficient paired variable, since
they were attached only by pairs. Section 2 gives a solution, a
contradiction. Thus in any assignment satisfying all other rows
we may translate the variables of one component meeting paired
variables, without affecting the single variables. All row
conditions are invariant under a common translation, because
adding a constant to all incident signals preserves sum zero
and rainbows.

For a paired x let $R_x$ be its only row other than P, and let
$D_x$ be the set of strict vertices on the path in P between
its occurrences, endpoints included. This set is nonempty.
Fix a strict vertex w in $D_x$. At w the three computed branch
values are affine functions of x with slopes $+1,-1,0$ in some
order. Therefore every difference between two of them depends
nontrivially on x. For a different paired variable y the same
holds if $w\in D_y$. If $w\notin D_y$ each value is independent
of y, since both occurrences are on the same branch and cancel.

**Groups.** We show that the paired variables split into disjoint
groups of just the following two kinds.

1. Two variables joined by their remaining edge.
2. Three variables whose remaining edges all go to the same
   weak singleton of S.

Within each group the sets $D_x$ coincide, and across groups
they are disjoint.

To prove this fix the values outside P from any assignment
satisfying the other rows. If $D_x$ and $D_y$ meet at w and
$R_x\ne R_y$, we may vary x and y independently over at least
two choices each, keeping their two remaining rows satisfied.
Any difference at w depending on both variables then attains
zero, contrary to forced rainbows. Hence $R_x=R_y$. Conversely
if these rows coincide but some w belongs to just one of the
two sets, first choose the corresponding variable to force
equality of two branch values at w. Assign the other variable
to satisfy the common remaining row. This is again a contradiction.

Thus at w all contributing paired variables have a common
remaining row R. There must be at least two. With just one,
translating its component as above would allow a difference at
w to vanish. Freeze all variables except those k contributing
ones. Any choice making a particular difference at w zero
must fail R. This is an affine hyperplane of $3^{k-1}$ choices.
Failure at R is contained in the zero hyperplane of its own
linear form, also of size $3^{k-1}$ since each variable occurs
there exactly once. Hence these two hyperplanes coincide.
In particular the coefficient vector of the difference is
proportional to that at R, and **every** assignment on the
hyperplane fails R.

If R is an edge, k is two. If R is a tree, vary two of the
variables along a line keeping the R form zero. Their occurrences
in R cannot be separated by any strict vertex of that tree.
Indeed the third branch at such a vertex stays fixed while
one other branch value varies through the field, making a
rainbow avoidable. The same applies to two occurrences at
the same strict vertex. Weak vertices are independent, so
the k occurrences must all be at a single weak vertex of R.
Their coefficients there are identical. Translating their
component of the incidence graph with P removed leaves all
single variables fixed, and the difference at w must never
vanish. Thus the sum of the k coefficients in that difference
is zero. Proportionality forces k divisible by three, so k is
three and R is the weak singleton. This proves the group claim.

**Shape of a group.** If the common set D of strict vertices
has one member w, each paired variable has one attachment at
w and one through an adjacent weak vertex. Indeed the endpoints
of its path have opposite parity and no two weak vertices are
adjacent. Three variables would use all three incidences at w
directly, leaving no arm for the other attachments. For two
variables the remaining arm must have a common weak vertex
carrying both, giving $K_4$ with their joining edge.

For $|D|\ge2$ let s,t be its two extreme vertices on the common
path through D. Every group variable has one attachment beyond
each end, counting an attachment at the end itself. At s,
besides the direction towards t there are two arms. Each group
attachment here is direct at s or at a weak neighbour on one
of the arms. Consider the first arm value minus the second.
The coefficients of occurrences on the first arm are $+1$
if direct and $-1$ through a weak vertex. On the second arm
the signs reverse.

For a three-variable group all coefficients must agree by
proportionality with the singleton sum row. Thus two attachments
are through a common weak neighbour and one is direct on the
other arm. The same holds at t. Together s,t, the two weak
neighbours, the three group variables and their weak singleton
use all incidences except the two links on the path from s to t.
By 3-edge-connectivity these must be the same edge st, and the
eight vertices exhaust G. The same variable is direct at both
ends because its attachments have opposite parity. It makes
a triangle with s,t. The other two variables are twins and their
common neighbours are the three weak vertices. This is the
claimed exception.

For a two-variable group x,y the two coefficients must be
opposite, by the difference row on xy. Thus there is one
attachment on each arm, either both direct or both through
weak neighbours. If both ends use direct attachments, x,y
are adjacent with two common neighbours, a diamond. It remains
to rule out an end s using two weak neighbours u,v.

**Freeing an arm.** Let $l_u,l_v$ be the branch values on the
remaining links at u,v, after accounting for the attachments x,y
and the two links to s. The two signals arriving at s on these
arms are $-x-l_u,-y-l_v$. We will satisfy all rows outside P
and xy with $l_u\ne l_v$. We can then choose $x\ne y$ to make
these two signals equal, a contradiction.

In the two remaining branches no paired variable can have just
one occurrence in a branch. Its path would pass through s,
making it a member of the chosen group. Paired variables with
both occurrences there cancel from its computed value. Moreover
their groups are wholly within that branch. Indeed their
nonempty strict path sets are in it and all members of such
a group share that set. Thus the sums $l_u,l_v$ involve only
single boundary variables of P, with coefficients $+1$ or $-1$.

Here are details justifying the extra inequality. Delete P
from the row graph in the sense of removing its row in the
incidence graph. Components meeting paired variables are just
the separate groups and their remaining rows. All other components
use the single variables. At least one such component meets a
single occurrence in these two branches **and** a single occurrence
elsewhere on P. Otherwise the two branches with their attached
groups and all their outside components could be separated from
the rest of G by at most two edges, the remaining links at u,v.
For this cut include all tree vertices and all variable vertices
of an attached component. If a branch is just a boundary link,
include the component of its endpoint. The only possible paired
connections are internal groups as just proved. The shore is
nonempty, and s lies outside it. This proves the assertion.

On the single-variable components keep their original rows and add
$l_u-l_v\ne0$. All single boundary variables were deficient by one
before this addition. A component meeting both the selected and
unselected positions supplies a remaining deficiency in the
component of the new row, and every untouched component also
has a deficiency. By Section 2 this system is soluble. Other
groups can be filled independently at their own remaining rows.
This proves the required inequality and completes the repeated
case.

## 5. All slots in each row are distinct variables

Require the linear constraint in every row. The resulting system
is impossible and every proper row subset of **the linear system**
is soluble. Indeed occurrences are all distinct within a row, so
the linear incidence graph is the original connected one, and
minimality follows by the same occurrence count. Thus for any row
we may arrange that only its linear form vanishes.

Proportional columns are impossible in this case. Suppose variables
x,y have proportional columns, and take any common tree row P.
Start with just its linear form zero and vary x,y in a nonzero
kernel direction supported on them. If their positions in P are
at different vertices, their path contains a strict vertex. If
their positions are at the same strict vertex, use that vertex.
At the indicated vertex one incoming branch varies through the
field and a third is unchanged. Forcing equality there satisfies
the original P constraint while every other row is still nonzero.
Hence every common tree row uses x,y at the same weak vertex.
Their coefficients there agree, so no shared edge row with
opposite coefficients can occur. Simplicity rules out having
only shared edge rows. Thus we have the second twin contraction
of Section 3, already treated.

Consider the row graph in [TERNARY.md](TERNARY.md), joining rows
that share a variable. Each column has three entries and its
support is a triangle of the row graph. Take a leaf block, or the
entire graph if there is no cut vertex. A block here is a maximal
subgraph with no cut vertex and at least three vertices. Every
edge belongs to a triangle so there are no bridge blocks. If
there is more than one block, a leaf block has just one separating
row r. Each variable belongs to the unique block containing its
support triangle. Restrict a separating row in a block to terms
of variables of that block. By the separating-row argument for
homogeneous forms in TERNARY.md, every such block system is
impossible. No new proportionality is introduced because all
three occurrences of each retained variable are in this block.

At a separating row r the part of its form in a leaf block has
at least three variables. Indeed deleting r in the incidence
graph separates that side. The original vertices represented
on that side, excluding the tree of r itself, have as many
edges to the rest as there are occurrences of r on the side.
For an edge row the separation would give a bridge, so it
cannot be a separating row. The claim follows from
3-edge-connectivity. All other rows of the leaf block are
unchanged and have at least two variables.

Now use the four cases of the ternary classification. Three
proportional rows cannot obstruct a homogeneous system. The
cycle obstruction requires a unary row, which we do not have.
The six binary rows are possible only with no separating row,
and come from the six edges of $K_4$. For the four-row case
there are at most four columns since all supports must differ.
With fewer than three columns some row has fewer than two
entries. With four columns each row has length three. At least
three rows are unchanged, hence are sums from singleton trees.
These three rows are independent, since they are three rows of
the four by four all-ones matrix minus the identity, up to signs
and permutations. This contradicts rank two.

With three columns one row uses all three and the other three
are binary rows, giving the edges of a triangle of variables.
If there is no separator this is $K_4$. Otherwise the long row
is precisely the portion of r on this side. Its three coefficients
are equal, since rank two puts it in the span of the differences
on the triangle. Thus the variable triangle is attached to the
tree of r at three positions of the same bipartition parity.

**The separating tree.** Keep all other linear rows satisfied
and the form of r zero. The variable triangle can use an arbitrary
permutation of the three field colours. Its contribution to r
is always zero. As in Section 3 take the three-way junction w
of its attachment arms in the tree. A strict vertex on an arm
other than w would allow us to force equality there by translating
all three triangle colours, since one incoming signal contains
just one of them and another contains none. Hence at most one
weak vertex lies along each arm. The equal parities imply either
three direct attachments, giving $K_4$, or three weak neighbours
$u_1,u_2,u_3$ of w bearing the attachments. In the latter case
let $l_i$ be the computed signals at their remaining links.

We can satisfy the other rows outside the triangle with
$l_1\ne l_2$. Indeed the seven vertices of the triangle, w and
the three weak neighbours have three links out, and their
complement is connected by 3-edge-connectivity. Each of the
three remaining branches supplies a nonempty collection of
terminal variables, disjoint by the no-repetition hypothesis.
Some outside incidence component must touch both the first two
branches taken together and the third branch. Otherwise this
complement would be disconnected. Just as in Section 4, after
replacing the tree row by $l_1-l_2\ne0$, its new component has
a deficient variable from the third branch and every untouched
component also has a deficiency. This proves solubility.
Choose the two corresponding triangle colours $x_1,x_2$ so that
$-x_1-l_1=-x_2-l_2$, possible with distinct values. Complete the
triangle permutation. The junction w is strict and cannot carry
a rainbow signal. This final contradiction proves the assertion
of Section 2.

## 6. Returning to actual colourings

Take the pruning marks of Section 1. A solution of the system
colours T properly with field labels, and the tree lemma fills
each component of S independently within the four labels.

In $K_4$ a proper colouring uses four labels, so T cannot have
only three when S is empty and every nonempty S contains a
rainbow neighbourhood. For the other graph the assertion says
that U consists of weak vertices. No triangle vertex can then
be in S. In fact such a vertex is attached to one $u\in U$.
If it has no triangle neighbour in S it is a leaf of the forest
and makes u strict. If two adjacent triangle vertices are
selected and neither twin is in S, they and their two attached
vertices form a four-vertex path. Either end can be made strict
by pruning the opposite end with its neighbour. If a twin is
also in S these vertices form a cycle through it. Three triangle
vertices in S would themselves be a cycle. Thus the only possible
sets are U and U with one twin. Including both twins would make
a four-cycle.

For U alone, the three triangle colours are distinct. If a,b
are given the same label, the vertex of U attached to that
label sees a constant neighbourhood. If a,b differ, the vertex
attached to the third label sees three colours. For U with
one twin the other twin must have a triangle colour. The
star obstruction of Section 1 applies with the three leaf
pairs ordered accordingly. This proves all the negative cases.

For a full four-colour solution without a restriction on T, give
the triangle colours 0,1,2. Give the vertices of U attached in
that order the labels 1,0,0. Give a,b both label 3.
Every triangle vertex sees its other two triangle colours and
a repeat. Each member of U sees 3 and a single triangle colour,
and each twin sees 0 and 1. This proves the final assertion.
## 7. Direct checks

[forests.cpp](verification/forests.cpp) uses the connected cubic
lists in [CENSUS.md](CENSUS.md), selecting just the simple
3-edge-connected graphs. The direct search gives all vertices
of T a three-element list, those of S a four-element list, and
requires two neighbour colours only at S. It searches vertex
assignments with the first T colour fixed by symmetry. It checks
a returned witness on all edges and required triples.

A separate calculation tries every independent weak set in
each forest. For every proper T assignment up to permutation
it computes signals from the leaves upwards. When the root
equation holds, the forbidden signal exists precisely when
every monochromatic signal vertex of that tree is weak. Only
weak sets not yet certified by a T assignment remain under
consideration. This tests the stronger assertion of Section 2.

There were 419 cores through order 14, with 3,962,917 induced
forests, 156,742,431 choices of forest and marking, and
5,275,494 induced pseudoforests including the forests. The
direct forest search failed on the 11 forest choices of $K_4$
and the three stated choices of the expanded $K_{3,3}$. The
marking calculation failed on 27 choices in $K_4$ and 15 in
the eight-vertex graph, all with U weak. In the direct
[pseudoforest extension](PSEUDOFORESTS.md) the only additional
failures were the four triangles in $K_4$.

```bash
g++ -std=c++20 -O3 -march=native verification/forests.cpp -o "$D/forests"
for n in 4 6 8 10 12 14; do
    "$D/forests" < "$D/c$n.g6"
    "$D/forests" --pseudo < "$D/c$n.g6"
done
python3 verification/branches.py
```

