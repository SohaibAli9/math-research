# A uniform degree bound for finite abelian groups

**Theorem (computer-assisted).** Let $A$ be a finite abelian group of order $k\ge3$. Give each vertex and edge of a finite simple undirected graph an arbitrary label in $A$. If the minimum degree is at least $2k-2$, some simple cycle has sum zero.

The case $k=3$ is the known sharp case, since every group of order three is cyclic. For $k\ge4$ this improves the sufficient degree in [Diwan, Theorem 2](https://arxiv.org/pdf/2407.01198v1#page=10) by one. The bound here agrees with $k+1$ only for $k=3$. The [separate modulo-four calculation](PROOF.md) reaches five for cyclic labels of order four. The [two-missing-weight argument](TAIL.md) uses this intermediate result to obtain $2k-3$ when $k\ge5$. None of these bounds settles the full conjecture.

## 1. The setup and the extra step needed

Suppose $k\ge4$, and consider a zero-free host of minimum degree at least $2k-2$. Follow the reverse minimum-degree deletion order, using the model graphs and relation (1) of [the terminal argument](PROOF.md). The setup, initialization, single-hit transfer, star extension, and triangle reset there work over an arbitrary abelian group. Use only unit $u=1$ here. In particular subtracting a constant from every vertex label and adding it to every edge label preserves every cycle sum. No fraction of a group element occurs.

Recall that a model has marked positions, or terminals, with degree caps in the host prefix. On adding a vertex, let $S$ be the set of old terminals it hits. Increase each hit cap by one. The smallest updated cap $h$ bounds the degree of the newcomer, so $|S|\le h$. Normalize the gain $f_i$ of its first spoke to zero and call its vertex label $g$. Here the gain is the edge label plus $g$. A zero cycle is forced if an old $i$-$j$ path has full weight $g-f_i-f_j$ for distinct hits $i,j$.

A retained hit whose actual label $b_i$ differs from its model label $a_i$ moves to an intermediate vertex of label $b_i$ on its new spoke. The edge from the old to the new position has label $-b_i$. Thus every old path between marked positions continues to a path of the same weight between their new positions. The new edge to the center has label $f_i-g$. If $b_i=a_i$, the old position stays marked and takes this edge directly. This description will be used in both the symbolic calculation and the rank argument. All paths mentioned below include both endpoints in their weights.

Put
\[
           t_s=2s-3,\qquad 3\le s\le k.
\]
We use the following two configurations, adapting Diwan's types C and D.

* $C_s$ consists of two terminals with caps at most $t_s$ and $s$ paths of distinct weights between them. The paths may overlap.
* $D_s$, for $3\le s<k$, has three distinct terminals $x',y',z'$ with caps at most $t_s+2,t_s+1,t_s+1$, respectively. There are disjoint legs from $x,y,z$ to these terminals, allowing trivial legs. There are also two spokes $xz,yz$ and $s$ paths from $x$ to $y$ with distinct weights. Here $x,y,z$ are distinct. Spokes may be paths. The two spokes, three legs and any one of the $s$ paths form a subdivision of a triangle with three attached legs. In particular the $s$ alternatives can meet each other, while each avoids the interior of both spokes and all three legs except at its prescribed ends.

We can forget all other marks and raise these caps to the displayed bounds. Every bound is at most $2k-3$. Lemma 1 below shows that any of these configurations suffices to finish by induction. The new part of the proof is a finite **symbolic** check forcing one of $C_3,D_3,C_4$, or a special two-path configuration. It is the same check for every $A$.

## 2. Propagation of the ranks

**Lemma 1.** If the current model has $C_s$ or $D_s$, every further addition either forces a zero cycle or leaves some $C$ or $D$ configuration.

For $C_s$, a single hit simply moves the hit end to the newcomer, adding a fixed weight to the paths. The minimum-degree condition keeps its cap at most $t_s$. If both ends are hit, a zero cycle is immediate when $s=k$. Otherwise the new center and the two old ends, extended to their new marked positions if necessary, give $D_s$ with three trivial legs. The three caps are at most $t_s+1$.

For $D_s$, a single hit extends the corresponding leg. The degree of the new endpoint is at most $t_s+1$ since at least one of the two lower caps is untouched. If just $x',y'$ are hit, extend the $x$-leg to the newcomer and the $y$-leg to the updated $y'$ if its position moved. The newcomer has cap at most $t_s+1$ by the untouched $z'$. The $y'$ cap is at most $t_s+2$. Interchange the two endpoint roles to recover $D_s$.

It remains to consider a hit on $z'$ together with at least one other terminal. Name a hit endpoint $x'$ so that the other endpoint $y'$ has updated cap at most $t_s+2$. This works when all are hit by leaving the originally lower-cap endpoint as $y'$. When only $y',z'$ are hit, interchange the endpoint roles. Denote the new vertex by $v$. Both $v$ and the updated $z'$ have caps at most $t_s+2=t_{s+1}$. Use the updated terminal positions in the following paths. We no longer need to mark $x'$.

By a uniform shift and a vertex potential, normalize the label of $v$ and the edge $vz'$ to zero. Write $c$ for the label of $z'$. Let $B$ be the set of the $s$ distinct weights of the $x$-$y$ alternatives in this normalization. Compare the following families.

1. Go from $v$ to $x$ via the $x'$ arm, then along an alternative and the $y$-leg to $y'$. Call the weight set $Q$.
2. Go from $v$ through $z'$ and its leg to $z$, along the spoke to $x$, then along the same alternatives and the $y$-leg to $y'$. Call the weight set $Q'$.

Each set is a translate of $B$. If their union has more than $s$ values we have $C_{s+1}$ on $v,y'$. Otherwise $Q=Q'$. Prepend $z'v$ to family 1 and remove $vz'$ from family 2. These give $z'$-$y'$ paths of weight sets $Q+c$ and $Q'$. Unless $C_{s+1}$ holds again, $Q+c=Q$, hence $B+c=B$.

Finally take the $v$-$z'$ paths along the $x'$ arm, an alternative, the $yz$ spoke and the $z$-leg. Their weight set is again a translate of $B$. If it lacks $c$, the direct edge $vz'$ supplies the extra value for $C_{s+1}$. If it contains $c$, invariance under translation by $c$ implies it contains zero, since equality of sets also gives invariance under $-c$. The direct edge has label zero, so a zero cycle results. These paths are simple by the specified disjointness. This proves Lemma 1.

**Lemma 2 (the order-two case).** Two terminals of caps at most two with path weights $p,p+t$, where $t\ne0$ and $2t=0$, suffice as well.

Their property persists on a single hit by replacing an endpoint. On a double hit, let $B=\{0,t\}$, a subgroup. The old two paths have weight set $p+B$. For the two old ends $i,j$ the new center has paths to $i$ of weights $p+f_j+B$ and a direct path of weight $b_i+f_i$. Symmetrically the paths to $j$ include $p+f_i+B$ and $b_j+f_j$. All caps are now at most three. Unless one of these pairs gives $C_3$, both direct values belong to the indicated cosets. The extra path between $i,j$ via the center then has weight
\[
 b_i+f_i+b_j+f_j-g\ \in\ 2p+f_i+f_j-g+B.
\]
If this coset meets $p+B$, then $p+f_i+f_j-g\in B$, so one of the original two paths closes to a zero cycle through the center. Otherwise the extra path gives $C_3$. This also explains why canceling a factor of two would be unsound and unnecessary.

## 3. Symbolic check

The calculation starts at the triangle of caps $(2,2,2)$ with vertex labels $-r_i$, edge labels $r_i+r_j$, and sole constraint $r_0+r_1+r_2\ne0$. All three $r_i$ are independent formal variables. We now specify the check completely.

At every state consider all subsets $S$ of the marks of size at least two with $|S|\le h$, as in Section 1. Empty hits and single hits preserve the current configuration by the transfer rule, since the minimum cap is attained at least twice. If at least two old caps stay at two, the new center supplies a third and we reset to the initial triangle. Otherwise introduce arbitrary labels $g,f_i,b_i$ with the first gain zero. Require every old path between hit positions to avoid the forbidden weight $g-f_i-f_j$. Split according to which $b_i$ equal their old labels, inserting the intermediate vertices exactly at the mismatches. **For these tests keep all the hit endpoints, even those whose caps just reached five.**

In the resulting model impose the necessary conditions for failing to reach a favorable configuration.

1. For a terminal pair of caps at most three the full path-weight set has size at most two, by $C_3$. For every other pair it has size at most three, by $C_4$. Indeed every cap is at most five at this point.
2. A pair of caps at most two cannot have two distinct path weights differing by an element of order two, by Lemma 2.
3. For terminals $i,j$ with one cap at most four and the other at most five, consider any three paths between them. Delete the union of their vertex sets. If a surviving connected component contains a terminal of cap at most four and touches both $i$ and $j$, the three paths cannot have three distinct weights. Otherwise one obtains $D_3$. Inside that component, join the two neighbors of $i,j$ and the third mark by a tree. The branching point, possibly equal to a specified vertex, gives the two spokes and third leg. The other two legs are trivial.

After these tests forget marks with cap five. When exactly two caps are two and at least two caps are three, retain the two of cap two and the first two of cap three, in that order. Otherwise keep the list in its existing order. If a state satisfying the conditions loses every mark, the proof attempt fails. The programs do not use memoization for this uniform argument.

### Exact meaning of a symbolic branch

An integer row $v$ denotes the group element $\sum_j v_j X_j$ in independently chosen group variables. Maintain rows known to vanish and a list of rows known to be nonzero. Any integer linear combination of vanishing rows vanishes. Consequently one can reduce other rows modulo this integer lattice. If a required nonzero row reduces to zero the branch is impossible. There is no assumption that a nonzero formal row evaluates to a nonzero element of the group.

To require at most $r$ values in a set, take any $r+1$ formally different rows from it. Some two must evaluate equally. Branch on the vanishing of their pairwise differences, omitting differences known to be nonzero and optionally excluding equalities already handled in earlier branches. Reapply the rule until every set has at most its allowed number of formally different rows. For the order-two test, if twice the difference reduces to zero, require the difference itself to vanish. Tests can be applied on a subset of paths before building all the paths. Any missed simplification leaves extra cases to check.

Integer elimination uses Euclidean row operations. A unit pivot can be eliminated by substitution. A nonunit pivot remains an integer relation, and is never inverted in the group. In particular the check is valid even when distinct formal variables have torsion or are dependent.

### Implementations and termination

* [uniform.cpp](verification/uniform.cpp) eliminates unit pivots between stages. It checks supports of path triples and tests connectivity after deletion. For each value it can discard a path support containing a smaller support of the same value.
* [uniform.py](verification/uniform.py) uses arbitrary-precision integers, keeps all earlier coordinates, and combines lattice rows by explicit Bézout transformations. It enumerates connected sets through the protected terminal and finds the paths avoiding those sets. It chooses the mismatch pattern before introducing the new labels of mismatching terminals.

The graph and coordinate storage limits are guarded. Reaching an unresolved depth or an empty list of marked positions is a failure, never an accepting leaf. The terminal-count check below concerns the models, not the number of vertices of $G$.

With the exhaustive calculation closed, every reverse prefix either has a preliminary configuration, carries a symbolic model, or has reached a configuration covered by Lemma 1 or 2. Every option leaves a marked vertex of degree at most $2k-3$ or forces a zero cycle. At the final host the former is impossible. This proves the theorem, subject to the stated computer-assisted verification.

## 4. Replay and comparison

Run `python3 -B verification/reproduce.py uniform` from this directory. The programs construct different case partitions. Both finish in at most four successive multi-hit extensions between resets. At most six marked positions and ten model vertices occur at the states entered for further expansion.

| Sorted caps | C++ symbolic states | Python symbolic states |
|---|---:|---:|
| 222 | 1 | 1 |
| 2233 | 768 | 756 |
| 3333 | 6 | 6 |
| 33333 | 6 | 6 |
| 33444 | 9 | 9 |
| 4444 | 3 | 3 |
| 44444 | 9 | 9 |
| 444444 | 6 | 6 |
| **Total** | **808** | **796** |

The separate [comparison](verification/compare.py) checks that the two partitions describe exactly the same labeled models, counting multiplicity. For each of the 279 graph shapes, including its ordered marked positions and caps, let $Y$ list all its vertex and edge labels in a fixed order. A symbolic state has parameters $X$, equations $EX=0$, nonzero constraints $fX\ne0$, and model labeling $Y=LX$.

First reduce the integer equations $EX=0,\ LX-Y=0$ with the $X$ columns first. The comparison explicitly checks that **every parameter has a unit pivot**. Thus the parameters are uniquely eliminated by substitution in every abelian group. Nonzero conditions become conditions on $Y$. By inclusion-exclusion, the state's indicator function is a signed sum of indicators of systems of homogeneous equations in $Y$. Row operations preserve these systems. Collect the terms by their integer row Hermite forms. Subtracting the signed sums for the two implementations leaves every coefficient zero, separately for every shape. In particular three graph shapes have different numbers of branches and the same labeled-model counts. This check is symbolic, with no restriction to a sample of group orders.

The comparison audits the discrepancy in the two finite calculations. It does not replace the proof that the stated tests and transfer rules are valid.
