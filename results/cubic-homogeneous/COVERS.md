# Small connected covers of every cubic graph

**Theorem.** Every finite connected simple cubic graph G has a
connected k-sheeted cover with a 2-homogeneous four-colouring
for every $k\ge2$. For every $k\ge3$ one can require a fall
three-colouring. If G is bridgeless, so is the cover.

This includes bases with no solution at all. In particular a
solution on a cover need not descend to a solution of either
problem on the base. [LIFTS.md](LIFTS.md) gives a separate
probabilistic result for large covers.

A k-sheeted cover here has k vertices over each vertex of G
and one perfect matching over each edge, with no other edges.
The aim is to choose those matchings. First allow disconnected
covers. We will join their components at the end.

## 1. Orientations with specified outdegrees

Suppose L and U are integer lower and upper bounds on outdegrees,
with $0\le L\le U\le3$. An orientation exists if for every
vertex set S the number of internal edges satisfies

$$
 e(S)\le \sum_{v\in S}U_v,\qquad
 e(S)\le \sum_{v\in S}(3-L_v).
$$

Start with any orientation. At a vertex exceeding its upper
bound, follow directed paths until reaching a vertex below
its upper bound and reverse the path. Such a vertex exists
because the set reachable from the starting vertex has no
outgoing edge. If it had no vertex below its upper bound, the
sum of outdegrees there would exceed the first bound. Likewise
a vertex below its lower bound can be fixed one unit at a time
by following paths backwards, using the second bound. Each
step reduces the total violation without creating a new one.

In particular we can require every outdegree to be one or two.
Also, in any proper three-colouring h of G by residues modulo
three we can impose two additional rules.

* If the neighbours of v all have label $h(v)+1$, require
  outdegree one.
* If they all have label $h(v)-1$, require outdegree two.

Indeed each of these two specified vertex sets is independent.
For either one, let t count its members in S. Then
$3t\le3(|S|-t)+|\delta(S)|$, by counting incident edges.
Hence $e(S)=(3|S|-|\delta(S)|)/2\le2|S|-t$. Apply this to
the first set for the upper bounds and to the second for
the lower bounds.

## 2. Two and three sheets

The bipartite double cover, joining opposite copies across
every edge, has a four-colour solution by
[Hao, Liu and Romaniello](https://arxiv.org/pdf/2611.16649).

For three sheets use the orientation with outdegrees one or
two. Over each vertex use the labels $0,1,2$ exactly once.
Across each directed base edge match label i at its tail to
label $i+1$ at its head, modulo three. Every lifted vertex sees
both other labels, by the presence of incoming and outgoing
edges.

For $K_4$ there is also a fall three-colouring on two sheets.
Assign the four fibres omitted labels $0,0,1,2$ and use the
other two labels once in each fibre. Between two fibres there
is a unique perfect matching avoiding equal labels. In a fibre
omitting a, the vertex of colour b sees a at a neighbour fibre
omitting the third colour, and that third colour at a neighbour
fibre omitting b. Both exist. This handles four and five sheets
for $K_4$ by adding covers.

## 3. Four and five sheets

For $G\ne K_4$ use a proper three-colouring h by Brooks' theorem.
Use the orientation of Section 1 with the two extra rules.
In the local colour order $h(v),h(v)+1,h(v)-1$ use fibre sizes
$(2,1,1)$ for four sheets and $(1,2,2)$ for five sheets.

At an edge vw put $r=1$ if it goes from v to w and 0 otherwise.
Set $\delta=1$ if $h(w)=h(v)+1$ and 0 otherwise, and $t=r+\delta$.
The following matrices prescribe the numbers of matched pairs
from each colour at v to each colour at w. Use **v's local order
on both axes**.

$$
 M_4=\begin{pmatrix}
 0&t&2-t\\
 1-r&0&r\\
 r&1-r&0
 \end{pmatrix},\qquad
 M_5=\begin{pmatrix}
 0&r&1-r\\
 2-t&0&t\\
 t&2-t&0
 \end{pmatrix}.
$$

The row and column sums are the required multiplicities and the
diagonals vanish. Looking from w gives exactly the transposes in
the original names. One checks this by replacing $r,\delta$ by
$1-r,1-\delta$ and rotating the local order.

Summed over the three links at v, r is one or two and t lies
between two and four. Indeed if all three $\delta$ are zero
or all are one the extra orientation rules apply. Consequently
in every row of multiplicity m, each of the two allowed target
colours is requested between m and $2m$ times across the three
links.

These counts can be realized separately at every fibre.
For a row of multiplicity m, number its copies cyclically.
On the three links in succession give the first target colour
to the prescribed number of consecutive copies, continuing
the cyclic count from one link to the next. Give the second
target colour to the remaining copies on each link. The bounds
just proved mean every copy takes the first target once or
twice. Thus each copy will see exactly both other colours.
For each base edge and each ordered pair of different colours
the two sides request equal numbers of matches. Join them by
any bijection. This realizes the prescription and proves the
four- and five-sheet claims.

## 4. Joining components

Every integer at least three is a sum of threes, fours and
fives. Start with a disjoint union of the corresponding covers.
Over a connected base each component of a covering maps onto
the entire base. Choose a base edge belonging to a cycle. Every
edge over it belongs to a cycle, since the preimage of a cycle
is a disjoint union of cycles. This also proves the assertion
about bridgelessness.

Take one edge over this base edge in each of two components.
Relabel the palette of the second component so the colours on
the two edges agree at corresponding ends. Switch the matched
partners of the two edges. This preserves all neighbour-colour
multisets, keeps the covering property and joins the components
since neither edge was a bridge. Repeat to obtain a connected
cover. This works also for the disconnected bipartite double
cover of Section 2.

## 5. Executable construction

[covers.py](verification/covers.py) builds the covers, checks
the matrices, verifies the covering bijection at every vertex
and tests the resulting colouring. Its auxiliary ordinary
three-colouring and two-sheet bipartite search are exhaustive
algorithms, with no polynomial running time claim. The suite
checks 72 constructions, including covers of all seven exceptions.

```bash
python3 verification/covers.py
python3 verification/covers.py --example J --sheets 5 > "$D/J-five.json"
python3 verification/verify.py --json "$D/J-five.json" --colours 3
```

The fibre over v in the output is the block of k consecutive
indices starting at $kv$. The final command also launches the
exponential independent searches. The construction itself checks
the witness without those searches.

