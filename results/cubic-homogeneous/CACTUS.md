# A partial colouring theorem for subcubic graphs

**Theorem.** Let G be a finite simple graph of maximum degree at
most three. Suppose the vertices of degree three induce a cactus,
meaning that each edge of this induced graph is on at most one
cycle. Then G has a proper four-colouring giving exactly two
neighbour colours at every degree-three vertex.

Consequently any cubic graph in which a set of edges is replaced
by diamonds has a 4-solution if the edges left unreplaced induce
a cactus on the original vertices. This includes replacing an
arbitrary edge cover, since the remaining maximum degree is at
most two. The initial cubic graph can have arbitrarily large
carving width. The theorem also applies to the partial problems
obtained by deleting bridges in [PROOF.md](PROOF.md).

The proof uses four small finite automata. A separate local fact
may be useful elsewhere. On a cycle prescribe one external
neighbour colour at each vertex from a palette of four. Then one
can fill in the cycle properly so that its vertices see exactly
two colours **unless the cycle is odd and all prescribed colours
are the same**. There are no restrictions on how often the other
colours appear.

## 1. Terminals and binary variables

Write D for the graph induced by the degree-three vertices.
Every missing incidence of D has a terminal, representing the
colour seen along that incidence. Initially we use only 0 and 1
at the terminals. Each component of G minus D has at most two
attachments, by the degree bound. If it has two, give both terminals
the same binary variable. Otherwise each terminal has its own.
There can be two terminals at a single vertex of D from one such
component. In the interim problem we count both incidences.

At the end we can always fill in G minus D. At a single lower-degree
vertex with two attachments the two prescriptions agree. When a
path between attachments has at least three lower-degree vertices,
its ends can have the same colour and the interior is easy to
colour. When there are just two such vertices the prescribed
colours are equal on adjacent vertices. Fix one of the two ends
and change the other to the second permitted neighbour colour
at its vertex of D. Such a colour always exists because the other
two neighbours there allow exactly two choices from a palette of
four. This works even if the two ends attach to the same vertex
of D. Make the changes one at a time. All remaining lower-degree
vertices can be coloured greedily.

## 2. Local relations

Root each component of D as described below. A branch attached
by one edge can offer a menu of colours to its parent vertex.
A menu is a set of pairs (x,b) of distinct colours, the colour
of the branch end and the colour of the parent. Say a menu
**serves** another if it always allows the parent's requirements
whenever the other does. More precisely, for each b and each
pair a,c of other neighbour colours different from b, existence
of an offered x with exactly two colours in a,c,x for the second
menu implies this existence for the first.

This implication composes. Solve at a parent using promised menus,
then replace the provisional choice for each child in turn by an
actual one preserving the condition at the parent. Each child
branch has just one edge to the parent. Its internal colouring
can be chosen independently once the terminal labels are fixed.

We use the following menus, always excluding x=b.

| Menu | Offered x for a given b |
|---|---|
| X_i | Just i if b differs from i, otherwise none |
| L_i | All if b differs from i, otherwise none |
| F | Either 2 or 3, subject to x differing from b |
| U | All |
| P | All if b is 0 or 1, otherwise none |

X_i is a literal prescribed colour, usually binary. The **soft**
menus are L_0, L_1, F and U. At a parent they respectively forbid
just the indicated parent colour, allow either of two auxiliary
neighbour colours, or impose no further condition. In particular
L_i serves X_i. Both F and U serve X_2 and X_3.

Here are the tree rules. They apply at a vertex with two child
menus and one edge to its own parent. Letters i,j are binary.

* Two X_i give L_i. Two different binary literals give P.
* X_i with F gives L_(1-i). X_i with any other soft menu gives
  F or U.
* Two soft menus give F or U.
* At a root without a parent, two X_i and any soft menu can
  be satisfied.

In these rules giving a menu means serving it. They follow by
enumerating all colours in the two child menus and the four
choices of the vertex colour, checking properness and the
neighbourhood. For example, with equal literal inputs i the
parent colour b must avoid i and the vertex can take either
of the remaining two colours. Those two choices suffice for
any two other neighbours of the parent.

## 3. Cycle rules

A rooted cycle has one vertex r whose third edge goes to its
parent. Every other vertex has a side menu. In the rules for a
whole cycle every vertex has such a menu.

1. With literal colours anywhere in 0,1,2,3 at all the side
   positions of a rooted cycle, the cycle serves X_i for **any**
   colour i among those literals. A whole cycle with nonconstant
   literal colours can always be filled. For constant colour i,
   every two cycle neighbours at a vertex must have equal colours,
   so this works exactly for even cycles.
2. With only soft side menus a rooted cycle gives U unless all
   its side menus are the same L_i. In that case it gives L_i.
3. At a rooted cycle with P at one side position and all other
   side menus in L_0,L_1,U, the cycle gives U.
4. A whole cycle with just one P and all its other positions
   soft or binary literals can always be filled.

Here is the finite verification for **arbitrary lengths**.
Use the 12 ordered pairs of distinct colours as states. A menu
M gives the relation from (a,b) to (b,c) when it offers a colour
x at b with exactly two colours in a,c,x. Compose these Boolean
relations along a word of menus. The cycle closes exactly when
some diagonal entry is true. At a rooted cycle compose just on
the nonroot vertices. Its outgoing menu contains (x,b) exactly
if there is a path from (x,u) to (v,x) in this product for some
u,v with exactly two colours in u,v,b. This tests the root
vertex itself.

[The checker](verification/cactus.py) starts at the identity
relation and visits every reachable product until closure. It
keeps length capped at two to distinguish cycles of length at
least three, testing whole cycles on the next step. For rule 1
it remembers the number of literal names used and admits one
new name at a time up to permutation. For rule 2 it remembers
whether all side menus are the same L_i and which one. For
rules 3 and 4 it records whether P has already appeared and
disallows a second P. With those records the complete numbers
of states, including the initial states, are respectively
7,599, 68, 51 and 2,212. The menu implication is tested directly
by inclusion of the corresponding one-step relations.

## 4. Planning the binary constraints

In a subcubic cactus, different cycles are vertex-disjoint.
Contracting the cycles leaves a forest. In each component containing
a cycle, root this tree at a cycle. In a tree component of at
least two vertices use a leaf as root. Work from children to
parents without yet choosing the binary labels.

A literal carries the identity of **one terminal occurrence**.
This is initially the terminal itself. A soft branch comes
with one of the following guarantees, valid when the required
equalities below are imposed.

* **Free.** The menu is F or U.
* **Single.** The menu is F or U, or else L_i with i equal to
  one reserved binary occurrence, possibly complemented.
* **Pair.** Two reserved occurrences are required to be equal.
  The menu is U or L_i with i their common value. If we release
  this requirement and the values differ, it gives P or U.

Branch guarantees and literals use disjoint terminal occurrences.
A reserved occurrence can be passed upwards without being used
again lower down. Occurrences carrying the same variable through
G minus D remain distinct occurrences.

At a nonroot ordinary vertex use these rules.

* Two literal children give the pair guarantee. Record the
  equality of their occurrences, allowing the release described
  below.
* One literal and one soft child give the single guarantee,
  reserving the **complement** of the literal. Indeed the only
  possibly restrictive soft result occurs with child menu F.
* Two soft children give the free guarantee.

At a nonroot cycle with a literal child, pass one such literal up
unchanged. All other children can be provisionally treated as
literals by choosing any colour they serve. Cycle rule 1 applies.
With only soft children use rule 2. If any child has the free
guarantee, the result is free. Otherwise, if a child has the
single guarantee, pass its reserved signed occurrence up. A
restrictive result requires all children to give the same L_i.
Finally, if all children have pair guarantees, pass up just one
of those pairs, keeping all other equalities. If its equality is
released and the values differ, its child gives U or P and the
others give U or some L_i. Rules 2 and 3 give U. Thus the pair
guarantee is preserved. These are all cases. In particular a pair
can be released only along a sequence of the indicated cycles,
never underneath an ordinary parent with another obligation.

At an isolated root impose a not-all-equal condition on its
three literal occurrences. At a leaf root require its two literal
occurrences equal. The remaining child is soft by the tree rules.

At a root cycle no new constraint is needed for even length or
in the presence of a free guarantee. Choose provisional literals
as above. In the latter case one position can be chosen to avoid
a constant word. No constraint is needed either if there are no
literal inputs. If all soft inputs reduce to L_i menus with no
free choices, colour the cycle properly respecting just the one
forbidden colour at each vertex. Lists of size three suffice by
greedy colouring. F or U would already allow a nonconstant word.

The remaining root cycle has odd length, at least one literal
and no free guarantee. Form a not-all-equal row from all literal
inputs and all reserved signed occurrences of single guarantees.
If any pairs occur, choose one of them, release its equality
and include both occurrences in the row, uncomplemented. Keep
the other pair equalities. The row has length at least three.
Indeed without pairs there is one position per cycle vertex,
and with a pair there is also a literal.

To see sufficiency, any F or U menu allows a nonconstant word
if there is no P, and a P is covered by rule 4. Otherwise, the
selected pair if present has equal values, and all the entries
of the row are exactly the available provisional literal colours
on their positions, counting the selected pair twice. So there
are two different prescribed colours, and rule 1 fills the cycle.

## 5. Satisfying the plan

Each terminal occurrence has its original variable and is used
in at most one equality or one row. All equalities are positive,
even when some entries of rows are complemented. Identifying
variables across these equalities still leaves each variable
occurring at most twice in the rows. To see this, link the two
occurrences, when present, of each original variable and also link
the two ends of each required equality. Components of this graph
are paths or cycles, allowing a parallel pair. Row occurrences
can occur only at free ends or at an isolated vertex.

For each row choose two occurrences of different variables so that
the chosen pairs form a forest on the variables. The forest
transversal argument in [TRIANGLES.md](TRIANGLES.md) applies.
Indeed each subfamily of h rows touches at least ceil(3h/2)
variables. The candidate pairs for each row form a connected
graph on its support. In every component of the union of a
subfamily there is thus at least one more variable than rows,
as required by the rank test. Now assign bits along the forest,
requiring the two signed literals of each chosen pair to differ.
There is no parity contradiction on a forest. This satisfies
all rows and all the equalities. The branch and root rules and
Section 1 finish the proof.


## Construction and checks

[verification/cactus_colour.py](verification/cactus_colour.py)
constructs a colouring given the adjacency tuple of G. It finds
vertex-disjoint fundamental cycles of D and rejects overlapping
cycles. The plan above fixes the binary labels using the forest
transversal routine. With those labels fixed it recomputes exact
branch menus from the bottom up, then recovers witnesses from
the top down and checks the final colours directly. The basic
suite includes 70 fixed-seed inputs. An independent catalogue
check is described in [SERIES.md](SERIES.md), which extends the
theorem to all D without a K4 minor.
