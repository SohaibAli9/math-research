# Extending the cactus theorem to series-parallel blocks

**Theorem.** A finite simple subcubic graph G has a partial
4-solution if the graph D induced by its degree-three vertices has
no K4 minor. Thus in an arbitrary simple cubic graph H, replacing
by diamonds any set of edges whose deletion leaves a K4-minor-free
graph gives a 2-homogeneous four-colourable graph.

The hypothesis is on D. In particular H can have unbounded treewidth.
The proof extends [CACTUS.md](CACTUS.md), with one extra case at
a rooted block. We use its definitions of serving, literal and soft
menus and its tree rules. The only computation needed in addition
is the finite closure in [verification/series.cpp](verification/series.cpp).

## 1. Networks in a block

Remove all bridges of D. Each remaining nonsingleton component is
a 2-connected block. Indeed its edges lie on cycles and a cut
vertex in a bridgeless subcubic graph is impossible. The blocks
and the remaining single vertices are linked in trees by the
bridges. A port of a block is a vertex of degree two inside it,
with one side incidence. We will use the following elementary
network description.

Open a block by deleting an edge, leaving its endpoints with
one open edge end each. Alternatively delete a port r and leave
one open edge end at each of its two former neighbours. Orient
the network from one open end towards the other. It can be built
by series and parallel operations from single vertices with
one side incidence.

* A series operation joins two nonempty networks by joining
  the second end of the first to the first end of the second.
* A parallel operation takes two new vertices s,t as outer
  endpoints. Between them insert two branches, each either
  one direct edge or a nonempty network joined to s and t at
  its two ends. Do not use two direct edges together. The
  remaining incidences at s,t are the two new open ends.
  Neither s nor t has a side incidence.

To verify this description, in an opened block every internal
edge belongs to a simple path between the two exposed vertices.
For example two edges in a 2-connected graph lie on a common
cycle, by subdividing both and applying Menger's theorem. For
the deletion of r, any cycle using one of its two block edges
uses both. Closing the exposed vertices by a new edge gives
a K4-minor-free graph, since the path through r can be contracted.

Now induct. A network with one vertex is an initial vertex.
Any bridge separates the exposed vertices by the path property,
so it gives the series operation. If there is no bridge and
more than one vertex, the two exposed vertices s,t are distinct,
have internal degree two and the network is 2-connected. If
there is an edge st, use it for the direct branch. Otherwise
take two internally disjoint s-t paths. No path avoiding s,t
can join their interiors. Such a path trimmed to run between
the two interiors would give a subdivision of K4 together with
the closing edge. Thus removal of s,t separates the two interiors,
and there are exactly two resulting components by the two degrees
and the path property. These give the parallel operation. In both
operations the smaller networks inherit the path property, and
any closing edge can be routed through the rest of the closed
network. This proves the description.

Every nonempty network therefore has at least one initial vertex,
corresponding to a port of the original block that was not
deleted. Applying this first to an edge deletion and then to a
port deletion proves each block has at least two ports. A network
formed by deleting a port has at least two vertices because
the block is simple.

## 2. Five tests for rooted blocks

Root a block at any port r. Its other ports carry side menus.
For the resulting outgoing menu at r we have the following facts.

1. If at least one other port carries X_0, and the rest have
   binary literal or soft menus, the block serves X_0. The same
   holds for X_1 by symmetry.
2. With only soft menus the block serves U, except that when
   all those menus are the same L_i it need only serve L_i.
3. With one P and all the rest L_0,L_1 or U, the block serves
   U or serves both X_0 and X_1.
4. If the root itself has side menu P and its other ports have
   soft or binary literal menus, the block can be filled.
5. If there are just two ports the block can be filled with
   X_0 on both, or by symmetry X_1 on both.

In test 3 serving both binary literals is useful even though the
interface need not serve U. For example, take a diamond with P
at its other tip. The tips are equal in colour and that colour
has to be binary. The resulting outgoing menu serves both binary
literals, yet a parent coloured 0 cannot require this tip to
have a colour other than 1.

Here is the complete verification method. Use ordered pairs
of distinct colours as in CACTUS.md. A network relation is a
12 by 12 Boolean matrix. A row is indexed by (left exterior,
first endpoint) and a column by (last endpoint, right exterior).
At a single vertex use the one-step relation of CACTUS.md.
A direct edge has the identity relation. A series operation
is Boolean matrix multiplication. For a parallel operation
try all colours s,t of the two new vertices. A branch relation
must connect (s,i) to (j,t), giving that branch's neighbour
colours i,j at the two new vertices. Choose such a pair in
each branch and check both new neighbourhoods including their
outer neighbours. All operations are monotone in the input
relations.

For a network relation Q after deleting r, root colour x and
exterior colour b are feasible exactly when x differs from b
and Q connects some (x,i) to (j,x) with i,j,b using two colours.
Test serving by implication on the two other neighbour colours
at the parent, as in CACTUS.md. For test 4 check that at least
one feasible pair has x binary. For test 5 check that at least
one has b equal to 0.

The following table gives the initial side menus, auxiliary record
and resulting number of minimal relations for each test. In
every test we distinguish the single-vertex network so it cannot
replace a larger network in a root check.

| Test | Initial menus | Additional record | Retained |
|---|---|---|---:|
| 1 | X_0,X_1,F | Contains X_0 | 363 |
| 2 | L_0,L_1,F | All L_0, all L_1, or neither | 57 |
| 3 | L_0,L_1,P | Number of P, at most one | 52 |
| 4 | X_0,X_1,F | None | 304 |
| 5 | X_0 | Exactly one initial vertex | 3 |

The smaller alphabets suffice by serving. In tests 1 and 4
replace L_i by X_i. In tests 1,2,4 replace U by F, and in
test 3 replace U by L_0. The records combine by union of the
recorded information in either operation. Test 5 permits arbitrarily
many parallel operations with a direct edge while retaining
just one initial vertex.

The checker retains a relation only if no earlier surviving
relation with the same records is a subset. It deletes any
supersets it replaces. It tries both series orders and the
parallel operation on every surviving pair, including two copies
of the same relation. It also tries the parallel operation with
a direct edge. Each newly inserted relation gets its own turn
unless replaced. There are finitely many relations and each
replacement strictly decreases under inclusion, so this process
terminates. At termination all surviving pairs have been processed.
Monotonicity then proves by induction that every actual relation
contains one of the retained relations with the right records.
All five tests are positive existential checks, preserved on
passing to supersets. The checker verifies them when relations
are admitted, so this establishes the five facts at every order.

## 3. Application of the terminal plan

Carry out the construction of CACTUS.md with a block in place
of each cycle. Root any component with a block at one of its
blocks. Tree components consisting of single vertices and bridges
are handled as before.

At a nonroot block with any literal, pass one of the literals
upwards by test 1. With only soft children use test 2, giving the
same free and single guarantees as in CACTUS.md. If all children
are paired, pass up one pair as there. Expand the pair guarantee
in just one way. With its equality released and its two values
different it may now also serve **both** binary literals. A
nonroot block propagates this option by applying test 1 to either
literal with all its other side menus unchanged. If a P is
passed up from the chosen child, test 3 gives one of the allowed
outcomes. The other pairs are kept equal. Release is never
propagated through an ordinary parent vertex.

At a root block there is no parity exemption. The following
observations justify exactly which rows to impose.

* Two side positions serving opposite binary literals suffice.
  Use one for the root and apply test 1 to the other. Indeed,
  serving X_i gives at least one root colour for each exterior
  colour different from i. The same reasoning handles a binary
  literal and an F or U position, using the latter at the root
  with external colour 2.
* If all positions are soft, designate any one the root. The
  other positions give U or L_i by test 2. For every exterior
  colour b other than i in the L_i case, the outgoing menu must
  offer at least two root colours. A single offer x could not
  cope with the other two colours at the parent both being x.
  Thus if the root's own side menu is L_j one may avoid j,
  and for F or U one can take b=2 and any available root colour.
* Any two-port block works without a row, by these observations
  and test 5. A P at the root works by test 4, and the option
  of both binary literals can always be used opposite a literal
  elsewhere.

For a root block with at least three ports, a literal present
and no free guarantee, impose the row of CACTUS.md using every
literal and single guarantee, plus both occurrences of one
released pair if any. This row again has at least three entries.
In the absence of a free choice or P the row produces two
opposite binary literals as required. Otherwise the preceding
observations apply. The other root blocks need no row.
The signed forest argument of CACTUS.md finishes the proof.

## Reproduction

```bash
g++ -std=c++20 -O3 -march=native verification/series.cpp -o "$D/sercheck"
"$D/sercheck"
python3 verification/subcubic.py --through 11
```

D is the data directory used in [CENSUS.md](CENSUS.md). The last
command is an optional check with nauty-geng. On 8,095 connected
subcubic inputs through order 11, 7,178 passed the K4-minor-free
test on D and all had direct witnesses. Of these 5,511 had a
cactus D and also passed the constructive cactus algorithm.
