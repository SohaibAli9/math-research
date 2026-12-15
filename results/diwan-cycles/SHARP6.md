# Certificates for the degree-seven problem modulo six

**Theorem (computer-assisted).** Every finite simple undirected graph with minimum degree at least seven, with arbitrary integer labels on the vertices and edges, contains a simple cycle whose total weight is divisible by six.

Work in $A=\mathbb Z/6\mathbb Z$ and suppose a zero-free host of minimum degree seven exists. Follow the reverse minimum-degree order from [PROOF.md](PROOF.md). We give a finite certificate argument. Its search procedure is [six.cpp](verification/six.cpp). The separate checker [check6.cpp](verification/check6.cpp) accepts a list of sufficient conditions only after verifying all its entries and the starting configurations.

## 1. Tables of disjoint-path sums

Use the conventions and transfer rule of [PROOF.md](PROOF.md) and [Section 1 of the order-five proof](SHARP5.md). Here a position is a marked vertex. Each position $i$ has a degree cap $d_i\le6$ in the actual prefix, and a table label $a_i$. The minimum cap occurs at least twice. For every matching $D$ of positions and avoidance set $Z$ of other positions, the table supplies a set $L(D,Z)$ of possible total weights of disjoint paths. The table may be incomplete. In the actual host prefix $H$ its promise is
\[
  L(D,Z\setminus F)\subseteq L_H(D,Z),\qquad F=\{i:a_i\ne b_i\}
\]
where $b_i$ are the current host labels at these positions. Empty matchings have total weight zero. Use $P_{ij}$ for the unrestricted single-path set, $P_{ij}^z$ for the single-path set avoiding $z$, and $J_{ij\mid pq}$ for the sum set on the two indicated disjoint pairs. The rank of a pair is $|P_{ij}|$.

When the new center meets the set $B$ of at least two old positions, use $e_i=d_i+[i\in B]$ and $h=\min_i e_i$. Require $|B|\le h$. The center has label $g$ and gains $f_i$ equal to its incident edge labels plus $g$. Normalize any one gain to zero. A necessary condition is
\[
            g-f_i-f_j\notin P_{ij} \quad(i,j\in B,\ i\ne j).
\]
Otherwise a simple old path closes to a zero cycle. Every realization of the new star must pass this test. If $h=7$, a passing choice would fail this part of the proof. Else add the center with cap $h$ and keep each old $i$ with $e_i\le6$, setting its new cap to $e_i$. For every retained hit enumerate the actual label $b_i$ over all six residues. When it differs from $a_i$, insert a new position of label $b_i$ on the spoke, joined back to the old position with edge label $-b_i$. Join the new position to the center by the edge of weight $f_i-g$. With no move, or if the hit is forgotten, join the old position to the center directly.

Single hits and zero hits keep the table by the usual transfer argument. On a multi-hit addition take the unions of the promised weight sets obtained by splitting paths at the center, with disjoint old paths requested as one matching. A direct singleton at a retained hit contributes its current label. An old index used for such a singleton must be avoided in the predecessor unless the position has moved. The updated table again gives valid promises. In particular every old pair of retained positions keeps its old weights avoiding the center, and
\[
                P_{vi}\supseteq\bigcup_{j\in B,\ j\ne i} (P_{ji}+f_j).
\]

A single star may use some old positions internally. A second old piece in the same path or in another member of the system has to be disjoint from the first. It would be invalid simply to add the two unrestricted path sets. This is the reason for the matching entries of the certificates.

### Reducing tables and changing coordinates

One can discard marks, increase caps up to six, or discard entries of the weight sets. All retained promises still hold. The minimum-cap tie is preserved in all applications. Permuting indices is allowed. Simultaneously in the model and the host use
\[
  a'_x=u a_x+c+2t_x,\qquad e'_{xy}=u e_{xy}-c-t_x-t_y,\qquad u\in\{1,5\}.
\]
A linkage with $q$ paths changes its total $w$ to $uw+qc+\sum_{i\in V(D)}t_i$. The mismatch set is unchanged. Normalizing a label to its parity uses $t_x=-\lfloor a_x/2\rfloor$ with $u=1,c=0$ and the ordinary representative of $a_x$. Both parities are retained. The other choice of potential giving this same parity differs by three.

Only the main calculation, started at a triangle of degree caps two, uses the ordinary 2-connected model for triangle restarts. When this calculation keeps a weaker table on four marks, one can still carry the 2-connected model with the **stronger** actual table, in the chosen coordinates. Its labels at the retained positions agree with the weaker table. The model update is monotone in the linkage sets when labels agree. If an extra path in the stronger table would close a zero cycle, this star does not occur in the zero-free host by the transfer relation. Hence the stronger model can be carried throughout. The auxiliary calculations require only the promises.

## 2. Successive local lemmas

A full pair at caps at most six suffices. For pairs of rank five use the [three-mark lemma](TAIL.md#a-strengthening-for-three-marked-positions) with baseline $d=3$. Explicitly, let $i,j,z$ have caps at most $6,5,5$ respectively and suppose every pair lacks one value $m$. It suffices that
\[
                       m_{iz}+m_{jz}-a_z\in \{m_{ij}\}\cup P_{ij}^z .
\]
This test uses no enumeration from the uniform argument. Its proof uses just the promised paths.

For $r=3,4$ let $T_r$ be the following assertion. Given three positions $X,Y,Z$ of caps at most $r$, suppose $P_{XY}^{Z}$, $P_{XZ}$ and $P_{YZ}$ each contain a translate of the same $r$-element subset $S\subset A$. Then these promises suffice to finish. First verify $T_4$, then $T_3$, then the main calculation. There is also a separate optional strengthening for a subgroup.

Whenever $T_r$ is available, a pair of rank at least $r$ at caps at most $r-1$ suffices. Carry both ends forward until their first common hit, moving on single hits. The two old ends and the center then have caps at most $r$. The old pair keeps the chosen $r$ weights avoiding the center. The other two pairs have translates of them by the spoke gains. Persistence without a common hit already contradicts the final minimum degree. The same proof for $r=5$ uses the rank-five three-mark lemma, since the old pair has every weight except one available avoiding the center. A larger pair in that argument is full.

Thus a pair of rank greater than its larger cap suffices, as does a full pair. In verifying $T_r$ every cap is at least $r$, so the pair test there uses only **higher** ranks.

### Starting and restarting a translated triple

Simultaneously translate the three chosen sets to the same representative using the triangle potentials from [PROOF.md](PROOF.md). Up to translation and multiplication by a unit the following lists are exhaustive. The checker uses masks whose bit $i$ represents residue $i$.

| Rank | Representative sets | Masks |
|---:|---|---|
| 4 | $\{2,3,4,5\},\{1,3,4,5\},\{1,2,4,5\}$ | 60, 58, 54 |
| 3 | $\{1,2,3\},\{1,2,4\},\{1,3,5\}$ | 14, 22, 42 |

For four elements, the complement is a pair at cyclic distance one, two or three. For three elements, the cyclic gaps sum to six. Up to permutation the possible gaps are $(1,1,4),(1,2,3),(2,2,2)$. Rotation and reversal realize every permutation of three gaps. The same unit is used on all three sets.

Give all positions cap $r$. Use $S$ in all three unrestricted entries and in $P_{XY}^{Z}$. Leave the other avoidance entries empty. The labels of $X,Y$ are the actual normalized host labels. Give $Z$ the label zero even if it differs from its actual label. This is valid since the $X$-$Y$ promises already hold avoiding it. The checker runs every ordered pair of labels on $X,Y$ for each of the three shapes.

When a step would leave two old positions still at cap $r$, the center has cap $r$ too. The pair of old positions keeps its translate avoiding the center, and each other pair inherits a translate through a hit. For extra assurance, [check6.cpp](verification/check6.cpp) directly tests that the old pair has rank $r$ and that the two paths to one selected hit admit translates of that pair's set. This certifies the restart at $T_r$ after an addition to the host. There is no inference that the whole initial table is the exact path table of a triangle.

### Optional subgroup case

If the three unrestricted pairs at caps three each contain a coset of $H=\{0,2,4\}$, one can finish even without any initial avoidance promise. Translate all three to $H$ simultaneously. Now use even potentials separately at the three marks to normalize their actual labels to zero or one. Indeed adding twice an even potential permits all even changes of a label, and the translations preserve $H$. There is no mismatch. Test every parity vector with the three pair sets $H$ and all the avoidance entries empty. The first restart with two old positions still of cap three gives the usual translated triple with avoidance. This additional calculation uses mode zero.

### Reaching the starting rows of the main calculation

Start with the three low positions on a cycle as in [PROOF.md](PROOF.md). Normalize the three direct path weights to zero. The labels of the resulting triangular model are $-r_i$, its edges have labels $r_i+r_j$, and $r_0+r_1+r_2\ne0$. At least one $r_i$ is nonzero. Put that index last and multiply by a unit so $r_2\in\{1,2,3\}$.

It is enough to check just $(0,0,r_2)$. To see this, keep both path weights $0,r_2$ between the first two positions. On the other two pairs keep only the direct path of weight zero. In the weaker model put labels zero at the first two positions and keep label $-r_2$ at the last. Any new mismatch among the first two is harmless because its opposite pair is promised only the direct weight zero, already available avoiding that position. At the last position the label has not changed, so the old transfer promise still applies. These are precisely the entries of the normalized, zero-free triangular model $(0,0,r_2)$. It is 2-connected in its own right. The same reduction is available at each ordinary triangle restart.

This explains why the three lists beginning with two zero labels cover arbitrary vertex and edge weights, including mixed parities.

## 3. A test from four leaves in the remainder of the host

Take four current positions, all with degree caps at most six. If the graph can be completed to minimum degree seven, some tree joins these four leaves with all its internal vertices outside the current prefix.

Indeed start four singleton components with their own vertices designated as tips. Whenever a new vertex meets any tips, join it to those tips and replace them by the new vertex as tip of the resulting component. Until all components have joined, at least one tip is untouched at each such step. The newcomer's degree is at most that of the untouched tip, hence at most six. All tips retain this bound until the last merger. If that merger never occurs there is a tip of degree at most six in the final graph. Only one incident tree edge is used at each original vertex. A trailing path beyond the last branching point can be removed.

For a pair $i,j$ write $R_{ij}=A\setminus P_{ij}$. The negative of the weight of the outside tree path from $i$ to $j$, **excluding its two ends**, must be in $R_{ij}$, since any old promised path closes to a simple cycle with it. For each of the three partitions $b=ij\mid pq$ of the four marks into pairs define
\[
                        S_b=R_{ij}+R_{pq}.
\]
Each $S_b$ contains the sum of the two indicated negative outside weights.

If the tree has a single branch vertex, all three sums are equal. Each leaf arm contributes once and the branch label contributes twice. Thus a common value in all three sets is necessary in this case. If there are two branch vertices, let $b$ be the partition into the two pairs on opposite sides of the connecting segment, and let $c,e$ be the other two partitions. The two cross sums are equal by counting leaf arms and the connecting segment. The two tree paths corresponding to $b$ are disjoint. With a disjoint old path system for either other pairing they form a single simple cycle. Consequently both conditions below are necessary for this split.
\[
                 S_c\cap S_e\ne\varnothing,\qquad
                 S_b\setminus(J_c\cup J_e)\ne\varnothing .
\]
The quartet test succeeds if there is no common value in all three sets and no partition satisfying both conditions. This test is valid for incomplete tables as well. In particular it never assumes that opposite pairs in a star are disjoint.

## 4. What a certificate certifies

The certificate contains two kinds of records. Its header specifies the initial calculation, and whether it uses the optional subgroup result.

* A four-position record gives four caps, four labels, the four path masks for each of the six pairs, and the three joint masks. The path masks for a pair are ordered by the subset of the other two indices they avoid. Each joint mask is indexed by the partner of position zero. These 35 entries are the complete nonempty-matching data on four positions.
* A three-position record gives a level, a flag for one higher cap, and for each position its label and the two path masks on the opposite pair, unrestricted and avoiding this position. The two levels have lower cap four and five respectively. The higher cap, when present, exceeds that by one and is placed first. The level and flag are encoded as twice the level plus the flag, with levels numbered one and two. The records contain only assertions of success.

One may pass to a checked record on a subset of positions after increasing caps and applying a valid change of coordinates. It suffices that the record asks for a subset of every available linkage set and that the terminal labels agree. The four-position comparison checks equality on the unrestricted pairs and inclusion on the other masks. The lookup index contains the four caps, four parity labels and six unrestricted masks. It is an index only. The remaining sets are compared individually. The three-position comparisons use equality.

Verify higher-level triple records first. Their caps are at least five. A lower-level triple can use a verified higher-level triple. No triple can use another of the same level, or use a four-position record. The triple tests have no further restarts except the separately proved finishing lemmas. Every four-position record is expanded at least once unless an earlier direct finishing test applies. A transition to another four-position record is allowed only after a host addition. A repeated record therefore presents no circularity. Induct on the number of additions remaining in the host. A restart after a host addition reduces this number as well.

The checker also expands every required initial table independently of the records. The order of mathematical dependencies is rank four, rank three, the optional subgroup case if used, and finally the main case. A certificate for just one mode verifies that implication under the earlier lemmas. The full replay must check the prerequisites.

### The two programs

The generator searches for a closed collection of records. It computes a linkage by removing the newest center, as in the order-five proof. It can temporarily try retaining only four positions, cancel the attempt if an extinction or limit is reached, and try a different subset or keep the larger list. Small triple trials are also optional. **The validity of the proof does not depend on the success of this search strategy, its trial limits, or its rollback implementation.** Only the final positive records are passed to the separate checker.

The checker uses an explicit graph of the new stars attached to the initial three or four positions of the current record. To enumerate a simple path system it tries ordinary edges and optional segments across the initial positions. An initial segment occupies its two ends and its full weight is charged once. With one such segment, all other initial positions used elsewhere in the system or forbidden by the request must be avoided. With two such segments all four initial positions are endpoints and their prescribed joint mask supplies the total. There cannot be three such disjoint nontrivial segments. A singleton at an initial position contributes its own label. This is equivalent to taking one initial linkage on the portions of the system within the starting table. It allows arbitrary unmarked vertices on old paths without claiming that separately promised paths are disjoint.

For a single path the checker marks all visited vertices, and for a pair of paths it also reserves the second pair's ends on the first path and blocks the first path's vertices on the second. Its gain enumeration normalizes the **last** hit, while the generator normalizes the first. These choices differ by a potential at the center. The checker uses no predecessor linkage recurrence and performs no speculative table insertions. It stops unsuccessfully on an uncovered star, unsupported restart or exhausted capacity.

## 5. Verified results

Run `python3 -B verification/reproduce.py sharp6` from this directory. The generator and checker run separately on the three necessary modes. Add `--extended` to include the subgroup lemma and a second main certificate that uses it. The [receipt](verification/receipts/sharp6.txt) records both variants, the source and table SHA-256 digests, and a negative control.

| Mode | Four-position records | Three-position records | Checker visits | Center assignments checked | Maximum continuation depth |
|---|---:|---:|---:|---:|---:|
| Rank four | 1,535 | 0 | 72,189 | 110,752 | 0 |
| Rank three | 2,564 | 25,252 | 1,255,055 | 4,517,490 | 3 |
| Main | 634,284 | 164,578 | 59,693,123 | 180,772,288 | 5 |
| Optional subgroup lemma | 694 | 5,517 | 680,219 | 696,913 | 3 |
| Main using subgroup lemma | 633,434 | 164,433 | 59,631,091 | 180,476,941 | 5 |

Every entry and starting condition passed. The main certificate without the subgroup shortcut suffices. The depth in the table counts additions before an independently checked record can be used again. It imposes no bound on the number of additions to the host. The longest continuation in either main replay had eight marks and eleven vertices including the initial positions.

Thus at every prefix either a zero cycle is forced, a finishing lemma applies, or a supported state persists with a mark of degree at most six. Each finishing lemma also forces a zero cycle or carries such a mark to the end. The final minimum degree of seven rules out the latter, proving the theorem.

**Sharpness.** Join a five-vertex clique of label one to any tree on $n-5\ge2$ vertices of label zero, with all edge labels zero. Every cycle uses between one and five vertices of the clique. The graph has minimum degree six and $10+5(n-5)+(n-6)=6n-21$ edges. Conversely, deletion of vertices of degree at most six down to six remaining vertices accounts for at most $6(n-6)+15=6n-21$ edges. Hence $6n-20$ edges force a zero cycle, and this threshold is sharp for every $n\ge7$.
