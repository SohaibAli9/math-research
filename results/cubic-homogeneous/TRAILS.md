# Trails, endpoint pairs and the number of labels

There is a matching associated with every solution, though its
pairs need not be adjacent in the input graph. There is also
a sharp upper bound on the number of labels used by an individual
solution. The latter is a different parameter from the minimum
number in Problem 5.1.

## The endpoint matching

At every vertex pair the two incident edges that lead to the
equal-coloured neighbours. Follow the paired edges through the
vertex, stopping at an unpaired incidence. This decomposes the
edges into paths and cycles. Indeed every continuation preserves
the unordered pair of colours on the traversed edge. The subgraph
on any two colour classes has maximum degree two, and a
continuation is exactly a step through a vertex of degree two
in that subgraph. The nontrivial components are simple paths or
even cycles, with alternating colours.

At every vertex the singleton edge is an endpoint incidence of
one path. The other two edges belong to a different piece in
which the vertex is internal. Thus for n vertices there are n/2
paths. Their endpoint pairs form a perfect matching of the
**vertex set**. In the terminology of
[Fouquet and Vanherpe](https://arxiv.org/abs/1201.5729) the
endpoint condition is related to normal partitions. Here we
keep possible cycle components as well and place no oddness
condition on the paths. Each endpoint pair has equal colours
for an even path length and distinct colours for an odd length.

Conversely, take a decomposition into simple paths and even
cycles with each vertex an endpoint once and internal once.
Assign to each piece two labels on its alternating positions.
At each vertex identify the two occurrences of its colour.
Require the two labels of each piece to differ, and at each
vertex require the opposite-position labels of its two pieces
to differ. A consistent assignment is exactly a solution with
those transitions. This is the [quotient test](PROOF.md)
expressed in terms of trails.

## A sharp palette bound

Let p be the number of colours used in a solution of a nonempty
simple cubic graph on n vertices. Then

    p <= 2n/3.

Equality is attainable exactly on disjoint unions of rings of
copies of K3,3 minus one edge, joining their exposed tips in
cyclic order. A ring of one copy is K3,3. Every graph attaining
equality also admits a four-colour solution.

For the proof put an edge between the equal neighbours of each
centre, retaining multiplicities. Call this multigraph F. It has
n edges, no loops and maximum degree three. Its components are
monochromatic. Write X for the nonisolated vertices and Y for
the isolated ones. Then 3|X| is at least 2n by the degree sum
and p is at most |Y| + |X|/2. This gives the bound.

At equality every vertex of X has degree three in F and the
nontrivial components are pairs joined by three parallel edges.
In the original graph each such pair has identical neighbourhoods.
Every vertex now has two neighbours in X and one in Y, since an
X vertex belongs to the equal pair at all its neighbours. Thus
X induces a union of cycles. Two twins with the same two X
neighbours force a four-cycle. Each opposite pair of each
four-cycle has a common Y neighbour. These Y vertices are all
distinct, and Y induces a matching. This gives exactly the
claimed rings. Conversely use distinct labels on all opposite
pairs, and on all Y vertices individually, to attain equality.
For four colours, alternate 0 and 1 around each square and use
2 and 3 at the two ends of each matching edge of Y.

## Girth bounds

If the girth g is at least five then p is at most n/2. More
precisely, put

    h = ceil(g/2),    B = max(h, 2^floor((h-1)/2)).

Then

    p <= min(n/2, n/3 + 2n/(3B)).

F is now simple, since two centres giving the same pair would
make a square. Any cycle of F gives a closed walk of twice its
length in G without immediate reversals. The centres of successive
edges are distinct and each edge has two distinct ends. Such a
walk contains a cycle, so F has girth at least h.

For a component of F on b vertices with e edges, simplicity
and the degree bound give e at most 2(b-1). This follows by the
complete graph bound for b up to four and the degree sum for
larger b. If the total component count is q, summing gives
n at most 2(n-q), proving the first assertion.

We also have

    e <= (3B / (2(B-1))) (b-1).

Indeed it suffices to check components with 2e greater than
3(b-1). Such a component contains a cycle and has total degree
deficit 3b-2e at most two. It has at least h vertices and also
at least 2^r vertices for r = floor((h-1)/2). To see the second
bound count breadth-first levels from any root up to distance r.
All paths of length at most r from the root without immediate
reversals are simple and have distinct endpoints, since otherwise
there is a cycle of length at most 2r. If the deficit in level j
is d_j, the first level has 3-d_0 vertices. At subsequent levels
each vertex gives two new vertices before subtracting the level's
deficit. The total deficit at most two therefore leaves at least
2^(j-1) vertices at each positive level j up to r. Summing proves
the bound. Now b is at least B, and the displayed inequality
follows from 2e at most 3b. Sum over components and use q at least p.

The leading coefficient one third as girth grows cannot be
reduced. Start with an eight-cycle X indexed modulo eight. Add
four vertices y_i for 0 <= i < 4, joining each to i and i+4,
then add y_0 y_2 and y_1 y_3. This graph is cubic, connected,
bridgeless and non-bipartite. Give X alternating colours 0,1.
One may use a different fresh label at every y_i, or give each
added matching edge the two labels 2,3. Both are solutions.

Raise the girth by the covering construction in
[RECOLOURING.md](RECOLOURING.md), now using vectors modulo three
and an arbitrary orientation for adding the edge coordinate,
subtracting in the reverse direction. Every projected cycle
traverses each used edge at least twice, as its signed count is
zero modulo three. Thus the girth at least doubles at each lift.
An odd cycle lifts after at most three traversals to an odd
closed walk, preserving non-bipartiteness. Take a connected
component at every step. Edges over cycles are on cycles, so
bridgelessness persists. Pull back the two X labels. The lifted
Y vertices still form a matching and each has two X neighbours
of the same colour. Distinct fresh labels on Y give n/3+2
colours while the two labels on matching edges still give a
four-colour solution.
