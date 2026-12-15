# A final gain of two path weights

**Theorem (computer-assisted).** For every finite abelian group $A$ of order $k\ge5$, minimum degree $2k-3$ suffices for a zero cycle with arbitrary vertex and edge labels.

We prove the following local statement. In the reverse minimum-degree order from [PROOF.md](PROOF.md), suppose two vertices of a prefix have degrees at most $d$ and have $k-2$ paths of distinct weights between them. Here $k\ge4$. If the final graph has minimum degree at least $d+4$, a zero cycle is forced. The paths may overlap.

For $k\ge6$, run [the uniform rank argument](UNIFORM.md) until reaching $C_{k-2}$. Its caps up to this point are at most $d=2k-7$, including the caps of $D_s$ for $s<k-2$. The initial symbolic check can produce $C_4$ directly, which is why this deduction takes $k\ge6$. Either a zero cycle is already found or $C_{k-2}$ must be reached, since the current caps otherwise remain strictly below the final minimum. Apply the local statement with $d+4=2k-3$. A pair in a model gives an actual pair by relation (1) of the terminal argument. The separate short calculation at the end handles $k=5$.

## Difference of order two

The following special case is analytic.

**Lemma.** Let $A$ be a finite abelian group of order $k\ge4$. In the reverse minimum-degree order from [PROOF.md](PROOF.md), suppose two vertices of a prefix have degrees at most $d$ and the set of full path weights between them contains all of $A$ except possibly two residues whose difference has order two. If the final graph has minimum degree at least $d+4$, a zero cycle is forced.

Use relative caps throughout this proof. A cap $i$ means an upper bound $d+i$ on the actual prefix degree. A full pair at caps at most three suffices. Also a pair with at least $k-1$ weights and caps at most one suffices, by the rank propagation in [UNIFORM.md](UNIFORM.md), Lemma 1, using thresholds $d+1,d+3$ for the last two ranks. That argument only needs the second threshold to exceed the first by two.

### Normalization

A single hit on the initial pair moves the corresponding end, shifting all path weights by the same amount. The two missing values retain their difference. We may suppose a common hit occurs, or the two caps of zero already contradict the final minimum degree. Make the new center label and the two new edge labels zero by a constant shift and endpoint potentials. The missing set for old paths must now contain zero, or a zero cycle results. If there are fewer than two missing values the preceding rank argument applies. Thus the missing set is $J=\{0,t\}$, with $2t=0$ and $t\ne0$. Write $S=A\setminus J$.

The two old ends and the center have relative caps one. Every pair among them has path weights containing $S$. Between an old end and the center this follows by going through the other end first, or equivalently extending the old paths from one end to the center. The center has label in $J$.

Use these three marks and the model of [PROOF.md](PROOF.md). We may take the entire current prefix as the model, with the displayed normalization. The argument for extending a model only needs relation (1) and the absence of zero cycles. It does not need 2-connectivity when no triangle reset is used. Alternatively one can keep just the union of the indicated old paths and the two new edges. Call a terminal distinguished when its **model** label lies in $J$.

### A property of multi-hit steps

All lists below have at least three terminals with at least two of cap at most two, and all caps at most three. Assume that the path set of every marked pair contains $S$. When at least two terminals are hit, form the star of the terminal argument, normalizing one gain to zero. Retain all terminals up to cap three in this step. Write $g$ for the new label, $f_i$ for the gains.

For each pair of hits we have $g-f_i-f_j\in J$. If at least three marks are hit, subtraction shows that all gains are in the same coset of $J$, hence in $J$. If only two are hit, take a third unhit terminal $z$. From the center to $z$ we have sets $S+f_i$ and $S+f_j$. These fill the group unless $f_i-f_j\in J$, since distinct cosets of $J$ are disjoint. Thus in either case all gains and $g$ are in $J$, or we have finished. The center and every retained pair still have path sets containing $S$.

Suppose a distinguished mark $i$ of cap at most two was hit, and its actual label $b_i$ is outside $J$. It has moved to an intermediate vertex in the extended model. Choose a retained old mark $j\ne i$ and a hit $z$ distinct from both $i$ and $j$. For exactly two hits choose $j$ unhit. For three or more hits, some other old mark of cap at most two is retained. The pair $i,j$ now has the old set $S$ and also the set
\[
                        S+b_i+f_i+f_z-g.
\]
Indeed go directly from the moved mark to the center, then through $z$ and along the old paths to $j$. Any visit to the old position of $i$ is permitted because the new endpoint is separate. The displayed shift lies outside $J$, so the two sets fill $A$. Consequently a distinguished mark of cap at most two remains distinguished on being hit, or we have finished.

A single hit can always be handled by the single-hit rule of the terminal argument, keeping the model and its labels unchanged. At each use below, the smallest assigned cap occurs at least twice.

### Finishing configuration

Suppose two distinguished marks $x,y$ of caps at most two have a path of weight $c\in J$, in addition to the set $S$. Retain a third mark with cap at most three. Raise the caps to $2,2,3$.

If both $x,y$ are hit, the center has cap at most three. Its paths to $x$ have weights $b_x+f_x$ and $c+f_y$, and its paths to $y$ have weights $b_y+f_y$ and $c+f_x$. The pair $x,y$ has weights $c$ and $b_x+b_y+f_x+f_y-g$. All six values are in $J$. If any pair has two different displayed values, it has all weights. Otherwise the three equalities imply $c+f_x+f_y-g=0$, a zero cycle.

In any other multi-hit step just one of $x,y$ is hit, say $x$, together with the third mark. The untouched $y$ and the new center now have caps at most two and are distinguished. The path of weight $c$ extends to a path of weight $c+f_x\in J$. Keep the updated $x$ as the third mark. Thus this configuration suffices.

### Reaching the finishing configuration

Start with the three marks of cap one from the normalization. If the first multi-hit includes the distinguished center, the new center and the hit center are distinguished, have caps at most two, and their direct path has weight in $J$. Keep any other old mark.

Otherwise there are now two distinguished centers of cap one and two other marks of cap two. If either distinguished center is included in the next multi-hit, the new center has cap at most two. It and that hit center give the finishing configuration as before. If neither is hit, the new center has cap at most one, so keep just the three distinguished centers of cap one. Their next multi-hit gives the finishing configuration. At every stage persistence to the end would contradict the assumed minimum degree. This proves the lemma.

## Other differences

Here $t\ne0$ and $2t\ne0$. Let $T=\{0,t\}$ and $S=A\setminus T$. This section proves the remaining part of the local statement by a finite calculation. The mathematical reduction is given first.

### Starting triangle with a choice of labels on one edge

Once again use relative caps and wait for a double hit of the original pair. Normalize the center and the two new edge labels to zero. If any of the three pairs has at least $k-1$ weights, use the rank argument at cap one. Otherwise, calling the old endpoints $X,Y$ and the new center $Z$, let the labels of $X,Y$ be $U,V$. The original family of paths must now have weights $S$ for some nonzero $t$, since zero would close a zero cycle. We have
\[
                        U,V,U+V\in S .
\]
Indeed each pair has the weights $S$ from the original paths, extended along a zero-labeled spoke if necessary, and one additional path with the indicated value. An omitted pair whose difference has order two is covered above.

Use a triangle $XYZ$ with the two edges through $Z$ of weight zero and with a **choice** of label $s-U-V$, $s\in S$, on $XY$. Its terminal labels are $U,V,0$. The underlying graph is simple. A path system or cycle uses that edge at most once and can choose any one of these labels if it uses the edge. There is no two-edge cycle. Every cycle of this model has weight in $S$. An arbitrary path using this edge has a family of weights $S+w$ for one fixed offset $w$.

The proof of relation (1) in [PROOF.md](PROOF.md) is unchanged for a model allowing a set of labels on a single edge. Select one realization of the requested system first. If two alternative paths are used for their distinct weights, each need only occur separately. In the initial triangle, a path using $XY$ lifts through one of the original paths, and no system can request two disjoint nontrivial paths on three marks. Thus relation (1) holds. The model stays 2-connected under all multi-hit steps.

### A strengthening for three marked positions

The following rule removes many otherwise long branches. It does not depend on the presence of the edge with a choice of labels.

Suppose three marks $i,j,z$ have caps at most $3,2,2$ respectively. Suppose every pair has all weights except one, denoted $m_{ij},m_{iz},m_{jz}$. Normalize the three omitted values simultaneously to zero by the label change from the triangle initialization in [PROOF.md](PROOF.md). The normalized label of $z$ is
\[
                   a_z^*=a_z-m_{iz}-m_{jz}+m_{ij}.
\]
Suppose either $a_z^*=0$ or some $i$-$j$ path avoiding $z$ has normalized weight $-a_z^*$. In particular the latter holds if these paths already realize every nonzero value. Then this configuration suffices to finish.

For a proof keep only these three marks. The zero-hit and one-hit cases preserve the model as before. If just $i,j$ are hit, normalize $f_i=0$. Avoiding a zero cycle gives $g=f_j$. The paths from the center to $z$ via $i$ and $j$ have sets missing zero and $f_j$ respectively. Unless they give a full pair, $f_j=g=0$. Retain $j$, the center, and $z$, with caps at most $3,2,2$. Every pair still realizes all nonzero values. The normalized label of $z$ is unchanged. If the avoidance condition held, extend its witnessing path by the spoke to $i$ to get the same weight from the center to $j$ avoiding $z$. Therefore the same rule applies again.

When $z$ and one other mark are hit, call the latter $i$ so the remaining mark $j$ has updated cap at most three. This is possible also when all three are hit. Normalize $f_i=0$. Avoidance of zero forces $g=f_z$. The two ways of going from the center through $i$ or $z$ to $j$ force $f_z=g=0$ unless there is a full pair. If the actual label $b_z$ is zero, the direct path from the center to $z$ and the paths through $i$ give every weight. If $b_z\ne0$, go from the updated $z$ via the center and $i$ to $j$ using an old $i$-$j$ path of weight $-b_z$. When $b_z=a_z^*$ the avoidance condition supplies this path. When $b_z\ne a_z^*$ the new position of $z$ is separate, so the old path can use the old position. The resulting path has weight zero and the old pair $z,j$ already has all nonzero values. All uses of a full pair here have caps at most three, which proves the rule.

### Restart with three marks of cap one

We need an elementary fact about ordinary 2-connected graphs.

**Rooted cycle fact.** Given three distinct marked vertices and a specified edge $e$ in a 2-connected graph, there is a cycle through $e$ and three pairwise disjoint paths from the marks to three distinct positions on that cycle. Each path meets the cycle only at its end, and trivial paths are allowed.

To prove this, use induction on the order of the graph. Start with a cycle $C$ through $e$. If three such paths to $C$ exist we are done. Otherwise, by the vertex form of Menger's theorem there is a set of at most two vertices meeting all paths from the three marks to $C$, including trivial paths. The set has size two by 2-connectivity, say $\{a,b\}$. In the graph with these two vertices removed, no component contains both a mark and a vertex of $C$. There is at least one component containing a mark and at least one containing a vertex of $C$. There are disjoint paths from $a,b$ to distinct points of $C$, possibly trivial, by 2-connectivity and Menger's theorem. Shorten them at their first contacts with $C$. Their interiors avoid the components containing marks. With an arc of $C$ containing $e$, they give an $a$-$b$ path through $e$ away from those components.

If the marks outside $\{a,b\}$ are in just one component $K$, the graph on $K\cup\{a,b\}$ with edge $ab$ added if needed is 2-connected. After any one deletion, excursions outside this set in connecting paths can be shortened across $ab$ or omitted. It is smaller than the original graph. Apply induction with specified edge $ab$ and replace it by the $a$-$b$ path just found. The trivial base on three vertices is immediate.

Otherwise choose a component $K$ containing just one mark $x$. Two internally disjoint paths from $x$ to $\{a,b\}$ with distinct ends exist by the two-fan form of Menger's theorem. They give an $a$-$b$ path through $x$ with interior in $K$. With the outside path through $e$ this forms the required cycle. The other two marks can be linked disjointly to $a,b$ by the same set form of Menger's theorem. The interiors of these links stay in the other components containing marks. Together with the trivial path at $x$ this proves the fact.

Apply the fact to three marks of relative cap one and the edge with a choice of labels. Compress the arcs and legs as for the ordinary triangle reset. One arc now has $k-2$ alternative weights and the other two have fixed weights. Normalize the vertex opposite that arc and the two fixed edges to zero. The $k-2$ alternative cycle weights exclude zero, so their two missing values are $0,t$ or $0,-t$. Negate all labels in the second case. If any marked pair admits an extra weight, the $k-1$ rank rule at cap one finishes. Otherwise this is the starting triangle again, for some labels $U,V$. The additive order of $t$ is unchanged by negation. This proves that a step leaving two old marks of cap one and a new mark of cap one may be counted as a restart.

### Why there are only finitely many labels to try

The following is the crucial finite reduction. Use integer coefficients of $t$ for all new labels and gains, except that an unchanged original endpoint retains its unspecified label $U$ or $V$. When processing a path through $XY$, both $U$ and $V$ cancel against the corresponding terms on that edge. Thus, writing $o$ for the additive order of $t$,

* a path through the special edge supplies $A\setminus\{qt,(q+1)t\}$ for an explicitly computed $q$ modulo $o$,
* an ordinary path avoiding $X,Y$ contributes one explicitly computed multiple of $t$,
* an ordinary path using either original endpoint is ignored in the calculation of lower bounds.

The two original labels are never replaced by zero in the mathematical model. They can be left out of the computation of the first two kinds of paths for exactly the reasons above. For each pair let $R_{ij}$ be the complement of the union of the counted weights. It is an upper bound on the actual set of omitted values. It has at most two entries: a simple path using the specified edge exists between every two distinct positions in a 2-connected graph. One can see this by adding a temporary edge between the positions and taking a common cycle with the specified edge, allowing a parallel temporary edge. The verifier also requires such a path at every pair it uses.

Suppose the step hits a set $B$ of at least two terminals. Use the same notation $g,f_i,b_i$ as in [PROOF.md](PROOF.md). Any extension surviving the zero-cycle check must have
\[
                     g-f_i-f_j\in R_{ij}\qquad(i,j\in B,\ i\ne j).
\]
Choose the first hit $i$, set $f_i=0$, and choose $r_j=g-f_j$ from $R_{ij}$ for each other hit $j$. For three or more hits, two of the other hits $j,\ell$ determine the candidates
\[
                       g\in r_j+r_\ell-R_{j\ell}.
\]
For just two hits, choose an untouched terminal $y$. The center and $y$ must omit some value or we have finished. The two routes through $i,j$ imply
\[
                       f_j\in R_{iy}-R_{jy},\qquad g=f_j+r_j.
\]
At every expanded state there is a third terminal, checked explicitly. All gains and the center label are therefore multiples of $t$.

For a retained hit $i$ allow it to stay at its old position with its model label. Otherwise it moves to an intermediate vertex. Choose a retained old $j\ne i$ and a hit $z$ distinct from $i,j$. The old pair $i,j$ still realizes $A\setminus R_{ij}$, and the route directly through the new center and $z$ supplies
\[
            (A\setminus R_{zj})+b_i+f_i+f_z-g .
\]
An old $z$-$j$ path may use the old position of $i$, since its new position is separate. To avoid a full pair we need
\[
                 b_i\in R_{ij}-R_{zj}+g-f_i-f_z .
\]
Intersect these restrictions over all eligible $j,z$. The calculation fails explicitly if there is no such choice of $j,z$. This bounds every moved label by a finite list of multiples of $t$. If $i$ is still at an original endpoint, allow either an unchanged unspecified label or a move to any label in the list. In particular no restriction has been placed on $U,V$.

This proves inductively the coefficient description used in the three path rules. If a candidate with a retained unspecified label makes an uncounted path close a zero cycle, it was harmless to test the candidate anyway. Each realizable continuation of a zero-free host is included.

### Finite traversal

[tail.cpp](verification/tail.cpp) enumerates every hit subset and all the candidates above. It uses no state memoization. It keeps all marks of updated relative cap at most three and gives the new center the smallest updated cap. In addition to zero cycles it tests the following sufficient conditions.

* A full pair at caps at most three or a pair with $k-1$ values at caps at most one finishes.
* A pair with one cap at most two, the other at most three, can use the $D_{k-1}$ rule with a third mark of cap at most two. The checker uses one path through the special edge, together with a path giving at least one additional value. It tests that a component outside their union contains the third mark and touches both ends. This is the same connected-set test as in [UNIFORM.md](UNIFORM.md). If the new center is itself the third mark this test can be made before constructing the extension.
* The three-mark rule above is tested whenever the recorded sets each omit just one value. A larger actual set already gives a full pair. The checker uses the label condition only at known labels and checks avoidance by removing the third position.

The integer run uses no reduction of coefficients. Its largest absolute coefficient, checked during the run, is five. The decisions involving group labels use equality, addition and subtraction. For order $o>10$ all equality decisions encountered on this traversal are unchanged modulo $o$, since the difference between any two compared coefficients has absolute value at most ten. Induction on the execution gives the same branches. The code separately checks every order from three through ten. There is no assumption that $t$ generates $A$. In particular two excluded values always mean two in the whole group.

| Order of $t$ | Expanded states | Center choices surviving preliminary tests | Explicit model extensions | Restarts | Maximum depth |
|---|---:|---:|---:|---:|---:|
| 3 | 2,549 | 210,936 | 178,158 | 4,154 | 5 |
| 4 through 10, each | 2,963 | 268,238 | 199,982 | 4,220 | 6 |
| Integer calculation | 2,963 | 268,238 | 199,982 | 4,220 | 6 |

Every expansion either reaches another checked state, a restart, or a favorable configuration. Extinction, missing candidates for which the reduction gives no bound, and exhausted storage are errors. Persistence of any configuration to the final host contradicts the minimum degree. This completes the local statement and proves the theorem for $k\ge6$.

### Independent symbolic calculation

[tail_symbolic.cpp](verification/tail_symbolic.cpp) checks the case $2t\ne0$ without the coefficient bound or the restriction of the new gains and labels to multiples of $t$. It uses the integer equation operations of [abelian.hpp](verification/abelian.hpp), described in [UNIFORM.md](UNIFORM.md). The variables $t,U,V$ are present from the start, with $t,2t$ nonzero and $U,V,U+V$ outside $\{0,t\}$. In particular this program includes the ordinary paths through the original endpoints.

A path set is the union of a list $N$ of ordinary values and translates $S+e$ indexed by a list $E$. Fix $p\in E$. A value can be missing only if it is $p$ or $p+t$. A particular candidate $w$ is missing exactly when
\[
       \bigwedge_{e\in E} (w=e\ \lor\ w=e+t)
       \quad\text{and}\quad
       \bigwedge_{n\in N} w\ne n .
\]
To avoid the full-pair rule take the disjunction of these conditions for the two candidates. To avoid a rank-$k-1$ trigger both candidates must be missing. Each formula is a finite combination of linear equalities and inequalities. The program branches on their truth values, reducing integer rows as in the uniform check. A forbidden zero cycle through an old path with the special edge is handled by requiring its closing value to be one of the two omitted values. This calculation uses the three-mark rule with the sufficient condition that all nonzero normalized values are available avoiding the third position, or its normalized label is zero.

The symbolic run closes 81,062 states. It has different case counts because it branches on ordinary paths through the original endpoints and on formal relations, instead of keeping a lower bound from just the coefficient paths. The two calculations have the same mathematical conclusion.

## Order five

Every abelian group of order five is cyclic. Return to the ordinary models of [PROOF.md](PROOF.md), with **absolute** degree caps. The goal is now minimum degree seven. Use the same triangle initialization and reset. Before forgetting any marks, apply the following tests.

| Caps of both terminals at most | Sufficient number of different path weights | Reason |
|---:|---:|---|
| 3 | 3 | The local two-missing-residue statement with $d=3$. |
| 4 | 4 | Rank propagation with thresholds $4,6$ for the last two ranks. |
| 6 | 5 | The full-pair rule. |

Also apply the three-mark rule proved above. All tested caps at this point are at most five, so its cap requirements hold with $d=3$. For the single opposite-value test in that rule, the unnormalized weight required on a path from $i$ to $j$ avoiding $z$ is $m_{iz}+m_{jz}-a_z$. Equality of this expression with $m_{ij}$ is the alternative that the normalized label is zero.

Then forget any positions of cap five. If no positions remain, the check fails. Otherwise the earlier minimum-degree argument applies unchanged. No four-terminal memoization is used. The C++ program [five.cpp](verification/five.cpp) runs the finite check. A version compiled with `-DBASIC` omits the shortcut that uses paths through a single extra arm. Both runs close with 17,380 visits, 2,157,784 admissible center assignments before the terminal-label loop, 7,284 three-mark closures and 40,984 restarts. The largest expanded depth is five. The separate [Python traversal](verification/five.py) enumerates path supports independently.

The surviving marks all have degree at most four, or an earlier favorable configuration gives a mark of degree at most six. Neither can persist to the end. This proves the claimed degree seven for $k=5$, completing the bound $2k-3$ for all $k\ge5$. A [separate argument](SHARP5.md) attains the conjectured minimum degree of six at order five.

## A more flexible initial triple

The same local argument gives the following useful consequence. Suppose three marks of degrees at most $d+1$ have pair weight sets containing translates of the same $S\subset A$ of cardinality $k-2$, one pair realizing its translate while avoiding the remaining mark. Then minimum degree $d+4$ suffices. The two missing values may have any difference. For order five, [SHARP5.md](SHARP5.md) checks this consequence separately using the three-position tables.

Here is why the coefficient calculation also proves the consequence at general order. Simultaneously translate the three chosen sets to $A\setminus\{0,t\}$ using the triangle potentials, taking the pair with the avoidance to be $X,Y$. Set the model labels of $X,Y$ to the actual normalized host labels and that of $Z$ to zero. Use the same triangle with the special edge, but now demand relation (1) only on systems whose union either avoids both original vertices $X,Y$ or contains the special edge. The empty system is allowed. At initialization the only possible mismatch is at $Z$, and the $X$-$Y$ paths are promised avoiding $Z$. There is no request for an $X$-$Z$ path avoiding $Y$ or the analogous converse. This is exactly the weakened table.

The reduced promises are closed under the star proof. When the added center, spokes and intermediate vertices are removed from a counted system, an occurrence of the original edge belongs to a nontrivial old segment. If neither pole occurred, neither occurs in the old segments. In particular removing a direct singleton cannot erase an occurrence of the special edge. The same matching and avoidance proof therefore applies. One need only exclude zero cycles using counted old paths. The ordinary paths through an original pole without the special edge are precisely the ones already ignored by the coefficient calculation.

For the order-two case, use just these three-position promises initially, with $Z$ distinguished. The proof for that case only uses the old unrestricted pair sets, single hits, and paths through the new center extending a single old path. For a moved position that old path may use the previous position of the same mark. All the indicated transfers hold with the reduced promises.

For the remaining orders, every pair has a simple path through the special edge in the underlying auxiliary graph, independently of the labels. Hence it has a translated copy of $S$. The connected-set test in the coefficient calculation still suffices. The path through the special edge and the extra path supply at least $k-1$ weights avoiding the third position. Within the connected set take a route to either end from the third position. Such a route avoids the union of both paths except for its end, in particular both original poles except possibly at that end. Extending the alternatives gives at least $k-1$ counted weights on both other pairs. Thus the three-mark rule applies, or one pair is full. A newly added third position with direct spokes has the same property.

Finally, two old positions still of cap one keep a translated copy of $S$ avoiding the new center of cap one. Both other pairs have translates. This is the current three-position hypothesis again, so the restart does not even require the rooted cycle fact here. All other tests and bounds on the labels used only counted paths. This proves the claimed extension.
