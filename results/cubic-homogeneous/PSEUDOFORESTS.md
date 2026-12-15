# One cycle per component and a full substitution theorem

**Theorem.** In [the prescribed-forest theorem](FORESTS.md) one can
allow every component of the graph induced by S to have at most
one cycle. The exact same exceptions apply. In particular every
simple 3-edge-connected cubic graph other than $K_4$ has a proper
four-colouring giving exactly two neighbour colours at all
vertices of any such prescribed S.

**Corollary for full solutions.** In a simple 3-edge-connected
cubic base G leave the vertices of any such S unchanged. Replace
each remaining vertex by a cube with one vertex removed, attaching
the three former edges at its three degree-two ports. The resulting
graph has a 2-homogeneous four-colouring except when G is $K_4$
and exactly one vertex is replaced. That case is B, impossible
with every palette.

We retain all notation from FORESTS.md, in particular the three
field colours and a fourth label. Only the two forest exceptions
need a separate check in the proof of the theorem.

## 1. Two kinds of branches

Look at a cycle of an S-component. Its third edges lead either
directly to a variable of T or into disjoint trees with prescribed
field colours on all their remaining boundary incidences. Call
each such attachment a branch and the corresponding cycle vertex
its parent. A response is the colour the parent sees down the
branch. We count the parent colour in the condition at the root
vertex of a nontrivial branch.

Assign one of two types according to the shape alone.

* A direct incidence is of list type.
* At a branch vertex with two children, assign choice type if
  both children are of list type, and list type otherwise.

The following description of the possible responses holds with
the exterior variables fixed.

1. For list type there is a fixed nonempty set of colours.
   The possible responses are exactly this set minus the parent
   colour, for each of the four possible parent colours.
2. For choice type, for each parent colour there are either
   no responses or at least two.

To prove this, a direct incidence gives a singleton list. When
both children have lists, take any pair of allowed child colours
which together with the parent colour give exactly two colours.
Both remaining colours are then possible at the branch vertex,
since choosing either avoids the two child colours. If there is
no such pair, there is no response.

When one child has choice type, take for the new list every
colour at which both children have responses. This includes at
least one field colour. Indeed by the tree lemma a child branch
excludes at most one field colour of its parent, and a direct
incidence has the same bound. At such a list colour, for any
proper parent colour, select a response from the other child.
At least two options on the choice branch suffice to meet the
neighbourhood condition, by the two-option argument in the tree
lemma. Thus the list description is exact. This proves both
claims by induction.

## 2. Opening some cycles

First suppose G is neither $K_4$ nor the expanded $K_{3,3}$.
For every cycle with a choice branch, remove its parent from
S and include that vertex in T. This opens the cycle into
trees. The other unicyclic components are unaffected. It is
enough to prove the theorem after these removals. Each removed
parent is then given a field colour. Its chosen branch is
already feasible and so has at least two responses. Refill
that branch to make the parent see two colours. These operations
are independent since each is inside its original S-component
and changes no exterior variable.

If no cycle remains, apply FORESTS.md. We now treat the case
where at least one unicyclic component remains, all of whose
cycle attachments are of list type. In the rest of the proof
S and T refer to the sets after the removals.

## 3. Using two branches at a remaining cycle

Use variables on T with edge inequalities within T. For each
component of S require that it admit a filling. Every variable
has three occurrences. An ordinary tree row excludes at most
one value when a variable occurs there once, and at most two
when it occurs twice. These are the bounds in Section 2 of
FORESTS.md, since actual failure implies the forbidden signal.
They hold also for two boundary incidences at a common vertex
with the same variable, since in (1) of that file their total
coefficient is nonzero.

A cycle with its branch lists can be filled if the cycle is
even or the lists permit a nonconstant word. This is the
[literal cycle rule](CACTUS.md) with its finite automaton
verification for arbitrary lengths. After selecting the word
and filling the cycle, fill each branch with the response it
promised. Thus failure requires that **all lists are the same
singleton**.

Choose any two different cycle positions. Cut off their branches
and join their exposed ends by a new edge. For direct incidences
use the corresponding variables as the ends. If both are direct,
choose different variables. Such a choice can always be made,
even with a specified first branch. Otherwise every incidence
would be direct to the same vertex, giving a triangle and its
common neighbour, or $K_4$. If at least one branch is nontrivial
the result is a tree with exterior variables, possibly repeated.
Require a filling of this tree or, for two direct incidences,
inequality along the new edge.

This new row suffices for the old cycle row. If the old row failed,
both lists would be the same singleton, making the new edge
improper. In particular for a variable occurring once or twice
in the old row, choose a pair including a branch containing
that variable. The new row still uses it at least once and at
most the original number of times. The tree or edge bound proves
the same one- or two-value exclusion bound for the old row.

Now actually replace **one** cycle row by the joined row, retaining
all the other component requirements. We claim every component
of the resulting incidence graph has a deficient variable. Indeed
all components not meeting the new row have lost occurrences at
the old cycle, by original connectivity. If the component of
the new row has lost none, take all the original vertices
represented by it, including the two selected branches but
excluding the old cycle. For a selected direct incidence include
its variable vertex. Since no incident occurrence has been lost,
the only edges leaving this nonempty shore are the two selected
links to the old cycle. This contradicts 3-edge-connectivity.

The occurrence argument of FORESTS.md now applies directly.
Every component is soluble, proving the theorem in this case.
The proof also shows that besides its original tree and cycle
parts, S can have additional cycles opened by distinct parents
with private choice branches. More precisely, we may move a
set of parents from S to T to obtain the prescribed pseudoforest,
provided each parent has a disjoint tree branch of choice type
whose only other exterior incidences are to the original T.
The parent repair of Section 2 still works outside the two
small base graphs.

For the two small graphs, [branches.py](verification/branches.py)
enumerates every prescribed pseudoforest and every proper four-
colouring. It checks which sets contain the fourth label class
and avoid every defective neighbourhood. For $K_4$ all 15 proper
subsets fail. For graph6 `GCY^B_` only masks 208,210,212 fail.
Here $U=\{4,6,7\}$ and the twins are 1 and 2, exactly as in
FORESTS.md. Without the palette restriction on T the full
witness there suffices.

## 4. Inserting cubes

A cube minus a vertex has ports $x_1,x_2,x_3$, inner vertices
$y_1,y_2,y_3$ and a common vertex z. Vertex $x_i$ meets the two
$y_j$ with $j\ne i$, and z meets all three y vertices. Give all
ports the same colour 0. For **any** exterior colours
$b_i\in\{1,2,3\}$, this pole can be filled.

Choose $c(z)$ missing from the $b_i$ if possible, otherwise
take $b_1$. Choose a singleton index i equal to 1 in the latter
case and arbitrary in the former. Use both remaining nonzero
colours on the y vertices with singleton at i. Choose the
repeated colour different from $b_i$. At $x_i$ we see the
repeated colour and $b_i$. At every other port j the two inner
colours differ and $b_j$ is among them, since $b_j\ne c(z)$.
Each y sees 0 and $c(z)$, and z sees the two chosen colours.
Properness holds throughout.

Use the theorem without the extra palette restriction, giving
each inserted cube its former vertex colour at all three ports.
The calculation just given works after any relabelling. The
neighbourhoods of all unchanged vertices are preserved. For a
$K_4$ base there is at least one substitution, since the whole
graph has more than one cycle. The case of a single substitution
is the cube with one vertex expanded to a triangle, namely B
of [PROOF.md](PROOF.md). For two, three and four substitutions
the following witnesses are checked in branches.py. The port
order is immaterial by symmetry of the cube.

| Substitutions | Colours in the vertex order of `cube` in branches.py |
|---:|---|
| 2 | `0001132100233132` |
| 3 | `0001132110322013102032` |
| 4 | `0001132133002110132202120031` |

The argument for a base other than $K_4$ works for any mixture
of replacement pieces admitting the same constant-port property
under arbitrary proper exterior colours.

