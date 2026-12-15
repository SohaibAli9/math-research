# Finite terminal calculations for Diwan's weighted-cycle question

**Theorem (computer-assisted).** For $k=4$, every finite simple undirected graph of minimum degree at least $5$, with arbitrary integer vertex and edge weights, has a simple cycle whose total weight is divisible by $4$. The same calculation gives the known case $k=3$ at minimum degree $4$.

This is a partial answer to [Diwan's Question 2](https://arxiv.org/pdf/2407.01198v1#page=14). The proof uses a finite exhaustive calculation with two implementations. It has no Lean formalization. [Flowers](https://github.com/lflowers01/cycles-weight-divisible-by-k/blob/773e6c906b131b36ee17c635c7cdf516c23e1d8c/paper/cycles-weight-divisible-by-3.md) already gives the full modulo-three case and the modulo-four case for even vertex labels. The calculation here permits mixed vertex parities.

**Sharpness.** In $K_5$ put weight one on three vertices and zero elsewhere, including on the edges. Every cycle uses between one and three marked vertices. This is the order-five instance of Diwan's construction and has minimum degree four. For every $n\ge5$, joining a weight-one triangle to a weight-zero tree of order $n-3$, with all edge labels zero, gives the same obstruction. The graph has $3+3(n-3)+(n-4)=4n-10$ edges. Conversely, more than $4n-10$ edges imply that a nonempty subgraph of minimum degree at least five survives deletion of vertices of degree at most four. If all vertices could be deleted, counting edges until four vertices remain gives at most $4(n-4)+6=4n-10$. Thus the theorem also gives the sharp edge-count threshold $4n-9$ for every $n\ge5$.

## Reduction to finitely many local continuations

Write $A=\mathbb Z/k\mathbb Z$. All graphs here are finite, simple and undirected. A path weight includes its two ends, each once. A cycle weight includes every vertex and edge once. We call a graph zero-free if no simple cycle has weight zero in $A$.

Suppose that a zero-free graph $G$ exists with $\delta(G)\ge k+1$. Delete a current minimum-degree vertex at every step until one vertex remains. Read this ordering in reverse, so the vertex $v$ just added has minimum degree in the new induced graph. Write $H$ for the current induced graph. Every $H$ is zero-free. No connectivity assumption is needed.

An elementary change of labels will be useful. For a unit $u$ of $A$, a constant $c\in A$ and arbitrary $t_x\in A$, make the change
\[
  a'_x=u a_x+c+2t_x,\qquad
  e'_{xy}=u e_{xy}-c-t_x-t_y.
\]
Every cycle weight is multiplied by $u$. A path from $x$ to $y$ has new weight $u w(P)+c+t_x+t_y$. This holds even for the singleton path at $x=y$. The change is invertible, and may be extended to the full graph when only $H$ is in view. In particular there is no division by two.

### The data kept at a step

There are distinct marked vertices of $H$, called terminals, with positive integer degree caps $d_i\le k$ bounding their degrees in $H$. There are always at least two terminals attaining the minimum cap. A **model** is a zero-free weighted, 2-connected graph $M$ with distinct terminals carrying the same indices and caps. The caps refer to degrees in $H$, not degrees in $M$. The vertex label at terminal $i$ in $M$ is called $a_i$.

For a matching $D$ of the terminal indices and a set $Z$ of other terminal indices, let $L_M(D,Z)$ be the set of total weights of systems of pairwise vertex-disjoint simple paths, one joining the ends of each pair of $D$, avoiding every terminal of $Z$. Unspecified terminals may occur internally. The empty system has weight zero. Use $P_{ij}$ for $L_M(\{\{i,j\}\},\varnothing)$.

We require the following relation, after an allowed change of labels of the host. Write $b_i$ for its actual terminal labels and $F=\{i:b_i\ne a_i\}$. For every $D,Z$ as above require
\[
                L_M(D,Z\setminus F)\ \subseteq\ L_H(D,Z).                 \tag{1}
\]
The right hand side requires avoiding every terminal in $Z$. The stronger requirement on paths near a terminal with mismatching label accounts for a possible extra path from the model to the actual terminal. Fewer conditions suffice for some of the steps, but using (1) throughout makes the substitutions precise.

Forgetting terminals is always valid, retaining their underlying vertices as unmarked. Replacing a model by a second one with identical terminal labels and identical linkage sets preserves (1). We can make the displayed label change in the model and the host simultaneously. On systems with $q$ paths the weight change is $s\mapsto us+qc+\sum_{i\in V(D)}t_i$. The set of mismatches is unchanged. Thus a change matching the two models' terminal labels and linkage sets also permits replacement.

### Starting and ending

Before there is a model, keep a single vertex of degree zero, or two vertices of degree at most one joined by a path. Initially the graph has one vertex. An addition missing the tracked vertices changes nothing. Meeting the singleton gives a new pair of degree at most one because the new vertex is a minimum-degree vertex. Meeting one of the pair replaces that end by the newcomer and extends the path. On meeting both ends, the path and the two new edges make a simple cycle with three distinct terminals of degrees at most two. We initialize a triangle as described below. A graph with minimum degree $k+1$ cannot retain any of the preliminary configurations.

A pair of terminals of caps at most $k$ with $P_{ij}=A$ ends the calculation in our favor. Relation (1) gives paths of every weight between the corresponding host terminals. During later additions an untouched pair persists. If just one end is hit, replace it by the new vertex and extend every path by the new edge. The new vertex has degree at most the degree of the untouched end, and adding a fixed weight preserves the full set of residues. If both ends are hit, a suitable path and the two new edges make a zero cycle. Thus the original minimum degree rules out a full pair.

### Triangle initialization and reset

Any three distinct terminals of caps at most two in a model permit a restart with a triangle, even after forgetting all other terminals. Take a minimal tree joining the three marked vertices. Its three arms meet at a point $u$, with one arm possibly trivial. Since $M-u$ is connected, take a shortest path there joining two different nonempty arms. Its interior misses all three arms, by minimality. The path and the initial segments of the two arms form a cycle. The remaining segments of those arms and the third arm are disjoint paths from three distinct points of this cycle to the three terminals. Trivial paths are allowed.

Compress the three cycle arcs to edges by taking the sum of all their labels except the two ends. Retain the three point labels. The triangle has the same nonzero cycle weight. To see (1), a path between triangle points extends along the two terminal paths by fixed gains $s_i,s_j$, where $s_i$ excludes the cycle point. Apply the host change $t_i=-s_i$ at the terminals, with $u=1,c=0$. For a terminal off the cycle, every path between the other two lifted along this construction avoids it. For a trivial terminal path, if a mismatch needs to be allowed, (1) from before the reset supplies that avoidance. With three terminals a nonempty matching consists of a single pair, so this proves the required relation. The same proof applies to the actual cycle in the initialization.

Normalize each direct triangle path to weight zero. If its three direct path weights are $p_{ij}$, solve $p_{ij}+c+t_i+t_j=0$ by setting $t_0=0$, $c=p_{12}-p_{01}-p_{02}$, $t_i=-p_{0i}-c$ for $i=1,2$. Every normalized triangle has vertex labels $-r_i$, edge labels $r_i+r_j$, and total weight $r_0+r_1+r_2\ne 0$. The alternate path through terminal $i$ has weight $r_i$. Start the calculation at all nondecreasing triples of residues having nonzero sum. All three caps are two.

### One addition

Let $S$ be the set of terminal indices adjacent to the newcomer $v$ in $H+v$. Put
\[
                 d'_i=d_i+[i\in S],\qquad h=\min_i d'_i.
\]
We have $|S|\le\deg_{H+v}(v)\le h$. This is the only use of the choice of deletion order in this step. Adjacencies of $v$ to untracked vertices will be ignored.

* If $S$ is empty nothing changes.
* If $S=\{i\}$, replace terminal $i$ by $v$ with the old cap $d_i$. Another terminal has cap at most $d_i$, so $h\le d_i$. Change labels only by a potential at $v$ so that the added edge plus the label of $v$ sums to zero. A path ending at the old terminal can be extended along this edge at no weight cost. A path system avoiding $v$ can ignore the old terminal's index in its avoidance request. Thus (1) holds for the same model, including any new mismatch at $i$.
* Otherwise, discard the choice when $|S|>h$. For a possible choice the new terminal has cap $h$ and the old ones have caps $d'_i$. Forget those with cap greater than $k$. If $h\le k$ the minimum cap is still attained at least twice, once by $v$ and once by an old terminal. The case $h>k$ would extinguish all terminals. The finite check must exclude every such extension.

Here is the model update in detail for $|S|\ge 2$. First use a potential at $v$ to normalize its label $g$ and the edge gains $f_i=g+e_{vi}$ so that $f_{\min S}=0$. This always works, since a potential at $v$ adds its value to each $f_i$. Enumerate every $g$ and all remaining $f_i$ in $A$. Reject the star if some pair $i,j\in S$ satisfies
\[
                 g-f_i-f_j\in P_{ij}.                                  \tag{2}
\]
By (1) the two host edges and the corresponding path would give a zero cycle. No choice passing (2) is allowed when $h>k$.

For each retained hit terminal enumerate its actual label $b_i$ in $A$. Start from the old model and add $v$ with label $g$. Join it to all members of $S$ as follows.

* For a retained hit $i$ with $b_i\ne a_i$, put a new vertex of label $b_i$ between $i$ and $v$. The edge from the old position to this vertex has label $-b_i$ and the edge from it to $v$ has label $f_i-g$. The new position is now terminal $i$.
* For every other hit, join the old position directly to $v$ with label $f_i-g$.

The underlying model stays 2-connected. Adding a vertex adjacent to at least two different vertices preserves 2-connectivity, as does subdividing the added edges. A new cycle uses two spokes at $v$ and an old path. Its weight is the old path weight plus $f_i+f_j-g$, so (2) has ruled out zero. If the updated list has at least three terminals of cap two we may now reset. This alternative can be counted before enumerating labels, since any realizable star is zero-free.

### Why adjoining the star preserves (1)

Take any matching and requested avoidance set in the updated list. Consider a model path system avoiding the required terminals except for allowed mismatches. Every retained hit now has the actual label and the new center has the same label as in the host. Mismatches can persist only at unhit terminals.

Remove the new center and strip off the new spoke edges and any added intermediate vertices. The old portions are disjoint paths between old terminal positions. If a resulting portion is a singleton at a position where a path ends directly at a hit terminal, treat it separately. The remaining nontrivial portions form a matching on the old terminals. Request avoidance in the old host of the old indices of all required avoided terminals and of any terminal used for a direct singleton. When an old label matched, the model paths left those positions free. When an old label mismatched, the new intermediate vertex may have been avoided or used for the singleton while the old position occurs internally. This is precisely where $Z\setminus F$ in (1) permits the old position to be used. No old portion can end at an index in the requested avoidance set, since its only access to the new center is along that terminal's spoke.

Relation (1) gives disjoint host portions with the same **total** weight, the prescribed pairing, and all required avoidances. Reassemble with the actual spokes at $v$. Using an intermediate vertex and the edge of weight $-b_i$ incurs zero extra cost. A direct singleton contributes $b_i$ on either side. An extension to $v$ adds $f_i$, and joining two portions through $v$ adds $f_i+f_j-g$. If the new center was absent, no adjustment is required. The prescribed end pairing and vertex-disjointness are preserved, and hence so is the total weight. This proves (1).

### Four-terminal compression

In the modulo-four calculation, whenever the active list contains exactly two terminals of cap two and at least two of cap three, retain the two of cap two and the first two of cap three. Keep their order. The new center was appended last. Test for a full pair before forgetting. This projection is optional mathematically and makes the computation smaller.

For a list with caps $2,2,3,3$ up to permutation, the entire relation is represented by 31 entries.

* Four vertex labels.
* For each of six pairs, four weight sets, one for each subset of the other terminals to avoid.
* For each of the three perfect matchings, the set of total weights of disjoint path pairs.

Empty matchings always give $\{0\}$. We may identify lists by a permutation preserving caps, unit multiplication and the label change above. The computation memoizes actual tuples, without assuming that distinct tuples have different hashes. A repeat is a valid transition to a previously listed state, even to one under consideration. This is an induction on the number of additions to the host. There is no induction on the exploration tree or on the number of different tuples.

### What the computation must establish

Starting with all normalized triangles, each allowed addition must give a new model in the explored collection, a repeat, a triangle reset, or a full pair. An extension incompatible with a zero-free host can be discarded. The only other possibility would be a realizable star with $h>k$. If all such stars are excluded and the entire finite calculation closes, applying the implications along the reverse deletion order gives at least one actual terminal of degree at most $k$ in the final graph. The preliminary and full-pair cases were already disposed of. This contradicts the assumed minimum degree. The proof is independent of the order of the host graph.

## Exhaustion and verification

The following pseudocode fixes the rules of the finite calculation. Arrays of terminals preserve their order on deletion or replacement. The new center is appended last. All loops over labels range over the entire residue group subject only to the normalization and the displayed tests.

```text
Visit(M, d)
    A full pair closes this branch.
    If k = 4 and there are exactly two caps 2 and at least two caps 3
        Retain the two caps 2 and the first two caps 3.
        Form the four-terminal key and return if it has been visited.
        Otherwise register it now.
    Check that at least two terminals attain the minimum cap.
    For each subset S of at least two terminals
        Increase the caps in S by one and take the minimum h.
        Skip if |S| > h.
        If two old caps are still 2, reset to a triangle and continue.
        For each g and each list of gains on S with first gain zero
            Skip if any old pair satisfies (2).
            If h > k, fail the entire verification.
            For every assignment b to the retained members of S
                Build the extended model, forgetting old caps greater than k.
                Visit it with the updated caps and the new cap h.

Start Visit at every sorted nonzero-sum triangle with caps (2,2,2).
```

The tests for a full pair can be made as soon as enough paths are known. In particular, if $i$ is retained, the full path weights from $i$ to $v$ include
\[
  \bigcup_{j\in S\setminus\{i\}} (P_{ij}+f_j)
\]
and, for $i\in S$, the value $b_i+f_i$. These are all the possibilities by the last edge of the path. For two retained hits $i,j$, the path through the new center has weight $b_i+b_j+f_i+f_j-g$. Other full-pair shortcuts in the explicit graph implementation use a direct spoke from $i$, followed by another spoke to $z$ and an old path from $z$ to $j$. For $b_i=a_i$ the old path must avoid $i$. For $b_i\ne a_i$ the old position of $i$ is free because the terminal moved. These are sufficient tests, and skipping a shortcut only increases the computation.

For the four-terminal key, put the two caps of two first. Enumerate both orders within each cap class, $u\in\{1,-1\}$, and $c\in\{0,1\}$. For each label let $z_i$ be the representative of $u a_i+c$ in $\{0,1,2,3\}$. Choose
\[
 t_i=-\lfloor z_i/2\rfloor+2\varepsilon_i,\qquad
 \varepsilon_i\in\{0,1\},\quad \varepsilon_4=0
\]
using one-based indices here. Use the lexicographically least transformed tuple. Only valid label changes are used, so equality of keys is enough, even without any assertion about counting all orbits. Simultaneously toggling every $\varepsilon_i$ leaves the tuple unchanged.

* [network.cpp](verification/network.cpp) builds an explicit model graph. It lists simple paths by vertex-avoiding depth-first search. For a two-path linkage it forbids the other endpoints on the first path, then forbids the entire first path on the second. It tests full pairs before projection. Its key is the actual sequence of 31 bytes.
* [linkages.cpp](verification/linkages.cpp) does not construct these graphs. It computes a weight set on demand by deleting the newest star. The center is absent, is an endpoint, or is internal to exactly one path. In the first case use the predecessor linkage directly. In the second, select its single spoke and add the corresponding gain. In the third, split the affected path across two distinct spokes and add the two gains minus $g$. Nontrivial segments have different endpoints disjoint from the other requested endpoints. Direct singleton segments contribute $b_i$ and put the old position on the forbidden list unless the terminal was moved. Forbidden moved terminals cannot use their spoke, but their old positions are available to the predecessor. These cases are exhaustive and reversible in the model. The same sums and avoidances used to prove (1) therefore suffice to compute every key entry.

Both programs stop with an error on extinction of all terminals or exhaustion of a storage bound. No time, depth or node cutoff is accepted as a closing case. The runner [reproduce.py](verification/reproduce.py) executes the two programs separately and checks their output. The elementary graph-verifier tests are additional controls.

| Modulus | Visit calls including repeated keys | Stars passing (2) | Distinct four-terminal keys | Key reuses | Maximum expanded depth | Maximum retained terminals |
|---|---:|---:|---:|---:|---:|---:|
| 3 | 234 | 4,454 | 0 | 0 | 3 | 5 |
| 4 | 16,052,113 | 1,675,191,923 | 49,052 | 167,920 | 19 | 8 |

The depth and width in the table are observations about the calculation. The induction on the host graph imposes no such bounds on the host. Together with the preceding argument, finite closure proves the stated cases. The calculation does not establish closure at any $k\ge 5$.
