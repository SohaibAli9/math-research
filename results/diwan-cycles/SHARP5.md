# The sharp minimum degree for modulus five

**Theorem (computer-assisted).** Every finite simple undirected graph of minimum degree at least six, with arbitrary integer vertex and edge weights, contains a simple cycle whose total weight is divisible by five.

**Sharpness.** Join a clique of four vertices labeled one to a tree of order $n-4\ge2$ labeled zero, and set all edge labels to zero. A simple cycle uses at least one and at most four labeled clique vertices. This is [Diwan's construction](https://arxiv.org/pdf/2407.01198v1#page=14). The minimum degree is five. The graph has $6+4(n-4)+(n-5)=5n-15$ edges. Conversely, if vertices of degree at most five can be deleted until just five remain, there were at most $5(n-5)+10=5n-15$ edges. This gives the sharp threshold $5n-14$ edges for $n\ge6$.

The proof below works in $\mathbb Z/5\mathbb Z$. The exact computations are [sharp5_graph.cpp](verification/sharp5_graph.cpp) and [sharp5_linkages.cpp](verification/sharp5_linkages.cpp). They have different representations of both path systems and projections. No enumeration of host graphs occurs in either calculation.

## 1. Inductive data

Suppose a zero-free host of minimum degree six exists. Use the reverse minimum-degree order, the preliminary configurations, the change of labels, and the transfer relation (1) from [the terminal argument](PROOF.md). The degree caps now range from two through five after the initial cycle is found. They bound the degrees in the corresponding host prefix. All lists have at least two positions attaining the minimum cap.

We spell out the information needed even for the parts of the calculation that work with incomplete tables. For a matching $D$ of the marks and a set $Z$ of other marks, a table gives a set $L(D,Z)$ of total weights. Each weight is a promise of a system of vertex-disjoint paths with the indicated end pairing and avoidance. Every path includes its two ends. There is also a label $a_i$ at each position. The precise promise is
\[
 L(D,Z\setminus F)\ \subseteq\ L_H(D,Z),\qquad
 F=\{i:a_i\ne b_i\},
\]
where $H$ is the actual prefix in the current choice of labels, and $b_i$ are its terminal labels. Use $\{0\}$ for the empty matching for every avoidance set. Put $P_{ij}=L(\{\{i,j\}\},\varnothing)$ and $P_{ij}^{z}=L(\{\{i,j\}\},\{z\})$. A zero-free 2-connected model is maintained for the main calculation. Two subsidiary calculations need only the promises.

At a multi-hit addition choose a subset $B$ of at least two positions. Write $e_i=d_i+[i\in B]$ and $h=\min_i e_i$. Require $|B|\le h$, since the new center $v$ is a minimum-degree vertex. Use every possible label $g$ on the center, and every list of gains $f_i$ on the hits, with the first gain normalized to zero. A gain includes the new edge and the center. A necessary condition for a zero-free host is
\[
                         g-f_i-f_j\notin P_{ij} \qquad(i\ne j\in B).
\]
If $h=6$ and a choice survives, this attempt to close the branch fails. Otherwise discard marks of cap six, give the center cap $h$, and try every actual label $b_i$ of each retained hit. A retained hit with $b_i\ne a_i$ moves to an intermediate vertex of label $b_i$ with canceling edge $-b_i$ back to its old position. The edge from the new position to $v$ has label $f_i-g$. All other hits attach directly at their old positions with that edge label. All paths between retained old positions are preserved with their old weights. In particular
\[
               P_{vi}\supseteq\bigcup_{j\in B,\ j\ne i} (P_{ji}+f_j).
\]

In a table calculation, split the path using the center into old parts at its one or two spokes, just as in [the proof of (1)](PROOF.md). Unused positions may occur internally. Nontrivial old parts use a single old matching with the required avoidances. A direct singleton contributes $b_i$, and blocks the old position if it was not moved. Its old position is free after a move. One spoke adds $f_i$, and two add $f_i+f_j-g$. Take the union of the resulting sets over all choices. This derivation uses the promises only in the forward direction. If a promise was omitted, the resulting table still consists of valid promises. A nontrivial old path obtained after splitting never has identical ends. In particular a pair of different spokes always meets two different old positions.

Zero hits leave the data unchanged. One hit can move to the new vertex at no gain and no increase of the cap, preserving the table with the same labels by (1). Thus only multi-hit additions require a finite check.

## 2. Finishing tests

1. A pair with five weights at caps at most five suffices by persistence of a full pair.
2. A pair with four weights at caps at most three suffices by [rank propagation](UNIFORM.md), Lemma 1, with the last two thresholds three and five. For an incomplete table one can take the four paths in the actual prefix. No simultaneous disjointness of these paths is needed.
3. Suppose three marks $i,j,z$ have caps at most $5,4,4$, respectively, and each of the three pair sets lacks one value, called $m_{ij},m_{iz},m_{jz}$. It suffices that
   \[
        m_{iz}+m_{jz}-a_z\in P_{ij}^{z}\ \cup\ \{m_{ij}\}.
   \]
   This is exactly the [three-mark rule](TAIL.md#a-strengthening-for-three-marked-positions) with baseline $d=2$. Its proof uses only the promises above. It is also valid when the sets displayed are lower bounds, since any extra weight in one of the three unrestricted sets already gives a full pair.

The next test is a separate finite lemma. It is useful when only three different path weights are known.

## 3. Three translated sets

**Lemma.** Let $X,Y,Z$ have caps at most three. Suppose for some three-element set $S$, the three sets $P_{XY},P_{XZ},P_{YZ}$ contain translates of $S$, and the translate on $XY$ is available avoiding $Z$. Then the configuration suffices to finish.

Normalize the common shape to $S=\{2,3,4\}$. The complements of the three translates have the form $\{h_{ij},h_{ij}+t\}$ with the same nonzero $t$. Multiply the labels by $t^{-1}$ and solve for the constant and three endpoint potentials making the three first missing values zero. The simultaneous translation is possible by the triangle normalization in [PROOF.md](PROOF.md). Extra weights are harmless.

Use caps $3,3,3$. Start a table on three positions with all three unrestricted sets equal to $S$, with $P_{XY}^{Z}=S$, and with no claims for $P_{XZ}^{Y}$ or $P_{YZ}^{X}$. Give $X,Y$ the actual host labels in this normalization and give $Z$ label zero. This last choice is allowed even if its actual label differs. The only possible mismatch is at $Z$, and the $X$-$Y$ promises already hold avoiding it. Enumerate all 25 possibilities for the labels of $X,Y$.

Each new pair in this calculation retains a translate of $S$. This holds for two old positions by preservation, and from the center to any old position by going through a different hit. Suppose two old positions remain at cap three. The new center has cap three as well. The old pair keeps its translate avoiding the center, and the other two pairs have translates. Hence this is another instance of the lemma. Restart at the initial tables, forgetting other positions. This restart uses no claim about the topology of a graph representing the table.

Use only the first three finishing tests in Section 2, this restart and the ordinary star rule. There is no memoization, no attempt to forget further marks, and no use of the main calculation. The traversal below closes. Each continuation either finishes, returns to an initial table, or is one of the explicit continuations checked. Induction on the number of additions to the host justifies the restart. A table cannot persist at the last prefix, since it still has a mark of degree at most five. This proves the lemma.

**Consequence.** A pair at caps at most two with three different path weights suffices. Carry the pair forward until both positions are hit. The center then has cap at most three, and both old ends have cap at most three. Their three weights persist avoiding the center. The two other pairs have translates from the two spokes. Apply the lemma. If no double hit occurs, the pair persists to the end and gives a contradiction.

Thus, in addition to Section 2, the main calculation discards any state with a pair of rank at least three at caps at most two, or with a triple satisfying the lemma.

## 4. The main finite calculation

Start from each of the 28 normalized triangles with nondecreasing $r_0,r_1,r_2$ in $\{0,1,2,3,4\}$ and $r_0+r_1+r_2\ne0$. All caps are two, the vertex labels are $-r_i$, and the edge labels are $r_i+r_j$. Whenever two old positions retain cap two through a multi-hit addition, the center supplies a third. The ordinary triangle restart in [PROOF.md](PROOF.md) is available because this main calculation maintains a 2-connected model. A zero cycle is excluded at every star by the test in Section 1. Subdivision of the new spokes keeps the graph 2-connected.

Two optional simplifications reduce the size of the calculation.

### Finishing from a triple of higher caps

Forget all but three positions, at most one of cap five. Raise caps to $4,4,4$ or $5,4,4$ as appropriate. Normalize each label at a retained position to zero with the potential $2a_i$. For each of the three positions record the two masks of weights between the other two, with and without avoidance of the specified position. This is the entire nonempty linkage table for three marks. The bit numbered $r$ in a mask represents residue $r$.

Use the three tests of Section 2 and the star rule to try to finish from these data alone. The auxiliary run has no triangle restart, no four-position projection and no recursive call to another such trial. Since caps are at least four, a cap-two or cap-three restart is never relevant. If the run might extinguish all marks or needs more than 200 visits or depth at least five, discard the attempt and continue with the full state. Only complete traversals can end a branch this way.

The programs try this shortcut on triples for which the largest of the three pair cardinalities is four and the sum of the cardinalities is at least nine. The test is optional. They store the answer using three ten-bit words and one bit for the higher cap. Each word is $32$ times the unrestricted mask plus the avoiding mask. With one cap five its word comes first and the other two are sorted. With all caps four all three words are sorted. These reorderings are permutations of the three positions.

### Retaining four marks

When the smallest cap is at most three and at least four marks remain, try retaining four marks including at least two of the smallest cap. Normalize their labels to zero. The record consists of the four caps, 24 path masks and three matching masks as in [PROOF.md](PROOF.md). Minimize lexicographically over reorderings putting the caps in increasing order and over all four nonzero scalar multipliers. Both programs use the full tuple for equality.

Try subsets in decreasing order of
\[
           \sum_{i<j}|P_{ij}| -80\sum_i d_i
\]
on the chosen indices, breaking ties by decreasing subset bit mask in the current order. This scoring rule merely determines which simplification to try first.

When a previously stored record occurs, accept the transition to that record. For a new record, provisionally insert it and check all multi-hit steps from it. If that check fails, **roll back every record inserted since beginning this attempt** before trying another subset. The candidate may be marked to skip on future attempts. A skipped record can never close a branch by itself. If all attempts to shrink a larger list fail, keep the full list and check all its multi-hit steps. If the list already has only four positions, failure must propagate to the containing attempt or fail the root run. There is no step treating rejection of all subsets as success.

This procedure leaves a finite collection of records closed under the checked continuations. Indeed, references to provisional records point to ancestors of the current attempt, or to already explored records. A rollback removes the entire suffix of newly inserted records. An earlier completed record cannot depend on a later insertion. An earlier in-progress record discards the failed attempted transition and must find a replacement. Hence no transition used after successful traversal depends on an erased record.

The 2-connected model belonging to a particular host prefix can be kept even if the corresponding table is stored without the graph. Every star modifies that model and its exact linkage table by the same rules. A permutation or potential matching one stored record with another changes the labels in the model and in the host simultaneously. Thus a repeated record preserves all information used by a successor step. The ordinary triangle restart needs only that some 2-connected model is still present. The subsidiary tables with incomplete information never enter this collection of four-terminal records.

## 5. Replaying the calculation

The two implementations enumerate the same possibilities in different ways.

* [sharp5_graph.cpp](verification/sharp5_graph.cpp) keeps the entire model graph in the main calculation and enumerates simple paths by DFS. To find the weight sums of two disjoint paths it forbids the other endpoints on the first path and forbids all vertices of the first on the second. In the two three-terminal subcalculations it represents a nontrivial initial path as a segment between original positions, with its prescribed full weight. Such a segment may be used only once. If its weight is unavailable avoiding the third position, the third position must still be free and is consumed. The segment may use that position internally. This enumerates the guaranteed paths even when the initial table is incomplete.
* [sharp5_linkages.cpp](verification/sharp5_linkages.cpp) never constructs the network. It computes a linkage query by removing the last added center and recursing on one predecessor matching, as described in Section 1. At a four-mark projection it calculates the entire table for those marks and starts again from these masks, dropping the earlier graph history. It normalizes the labels before the scalar multiplication. The graph implementation does this in the opposite order.

A direct or one-extra-spoke route may already give enough distinct weights to finish, without computing the entire successor. For example, from a retained hit $i$, go to the center, then through a different hit $z$ to an old endpoint $j$. For $b_i=a_i$ this gives $P_{zj}^{i}+b_i+f_i+f_z-g$. For $b_i\ne a_i$ the old position of $i$ is free and the same expression with $P_{zj}$ is available. These shortcuts supply lower bounds and do not assume disjointness of unrelated individual paths.

For the proof by induction along the host order, each step preserves a checked configuration, restarts in a checked initial state, or gives a finishing test. Every finishing test itself forces a zero cycle or carries a mark of degree at most five to the final prefix. The preliminary configurations and every surviving ordinary record give such a mark as well. This contradicts minimum degree six.

## 6. Results

The [replay driver](verification/reproduce.py) builds both programs, verifies that their exported tables agree byte for byte, and checks the recorded digest. Use `python3 -B verification/reproduce.py sharp5` from this directory. The [receipt](verification/receipts/sharp5.txt) contains the source digests and complete counts.

| Calculation | Visits | Hit subsets examined | Center assignments passing the zero-cycle check | Restarts | Largest depth | Largest width |
|---|---:|---:|---:|---:|---:|---:|
| Section 3, all 25 label assignments | 152,113 | 260,866 | 1,098,376 | 11,116 | 6 | 7 |
| Main check including trial work | 3,339,308 | 20,651,829 | 50,060,234 | 4,358 | 10 | 10 |

Both implementations store **17,404** four-position records, use 51,706 repeats, reject 28 attempted four-position projections and continue with the full list ten times. They check 20,452 higher-cap triples of which 8,486 succeed. The sorted export of the four-position records and the answers to all the triple trials has 37,856 identical lines. Its SHA-256 digest is `eb0bfa6687b3aae28c73cc76e2f8e0a75b7a1867921cdef601784e1fbfe7488a`.

The graph traversal checks the three-translate rule before scanning the near-full triples. The linkage traversal interleaves those tests. The numbers attributed to the two rules differ by 5,441 in opposite directions, and their sum and the other counts agree. The observed depths and widths are properties of the calculations, with no restriction on the size of the host graph.
