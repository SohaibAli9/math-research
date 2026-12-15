# Two ranks beyond a path set with restricted translations

This note gives an analytic improvement for one class of path sets. Write $A$ for a finite abelian group, $S\subset A$ for a set of size $s\ge2$ with $s+2\le |A|$, and
\[
  H=\{a:S+a=S\},\qquad L=\{a: |(S+a)\setminus S|\le1\}.
\]
In this section assume $L=H$. This holds in particular if $S$ has a nontrivial period, since a difference of two translates is then a union of $H$-cosets. It also holds for many sets with no nonzero period. Translate $S$ as needed, without changing either $H$ or $L$.

**Lemma.** In a prefix of the reverse minimum-degree order suppose two vertices have degrees at most $d$ and their path weights contain $S$. A later prefix has a pair of vertices of degrees at most $d+3$ joined by paths with at least $s+2$ distinct weights, or the graph has a zero cycle, or its final minimum degree is at most $d+3$.

Use the terminal and star rules of [PROOF.md](PROOF.md). Relative cap $j$ in this note means an upper bound $d+1+j$ on the actual prefix degree. Suppose for contradiction that there is no zero cycle, no pair of rank $s+2$ within cap two, and final minimum degree at least $d+4$.

A single hit moves the corresponding end of the given pair. We must eventually meet a double hit, since the two degree caps would otherwise persist. Normalize the center label and two edge labels to zero. Write $S$ for the translated path set in these labels. Then $0\notin S$. The two old positions and the center have relative caps zero. Every pair realizes $S$, either directly from the original paths or by extending them along a spoke. Use the actual prefix as an initial model. The star update and the single-hit rule do not need 2-connectivity when no triangle restart is used.

A mark whose model label lies outside $S$ will be called distinguished. The initial center is distinguished.

## What a multi-hit addition can change

Throughout the argument all marks have caps at most two, at least two of them have caps at most one, the smallest cap is attained twice, there are at least three marks, and every pair realizes $S$. In processing a star retain all old marks of updated cap at most two and give the new center the smallest updated cap. In particular at least two old marks are retained.

Let $f_i$ be the gains, one normalized to zero, and $g$ the new center label. For hits $i,j$ and any retained old mark $y$ other than $i,j$, the center-to-$y$ paths include $S+f_i$ and $S+f_j$. Consequently $f_i-f_j\in L=H$. If no such $y$ exists, the retained old marks are exactly $i,j$, and a third mark $z$ must have been hit. Compare $i$ and $z$ using $j$, then $j$ and $z$ using $i$. Thus all gains belong to $H$. Avoidance of zero gives $g-f_i-f_j\notin S$, hence $g\notin S$. The new center is distinguished, and all retained pairs including the center still realize $S$.

If a distinguished hit $i$ of cap at most one moves to an intermediate position of label $b_i$, choose a retained old $j\ne i$ and a hit $z$ distinct from both $i$ and $j$. For exactly two hits choose $j$ unhit. With at least three hits a suitable $z$ always exists. The new $i$-$j$ paths include both $S$ and $S+b_i+f_i+f_z-g$. In the second set the old position of $i$ is free since its terminal has moved. Thus $b_i-g\in H$, so $b_i\notin S$. An unmoved distinguished hit has the same conclusion by its label. This proves persistence of the distinguished property on these hits.

## A sufficient configuration

Suppose distinguished $x,y$ have caps at most one and an additional path of weight $c\notin S$. Suppose a third mark $z$ has cap at most two and that
\[
                         P_{zy}^{x}\supseteq S.
\]
Use just these marks and raise their caps to $1,1,2$.

If just one of $x,y$ is hit in a multi-hit step, retain the untouched one and the new center as the distinguished pair of caps at most one. The additional path extends by a gain in $H$ and thus has weight outside $S$. Use the updated hit of the old pair as the third mark. The old paths of weight set $S$ between the two old positions avoid the center, giving the required avoidance after renaming the new center $x$.

Now suppose both are hit. The center and $x$ have two weights outside $S$, namely $b_x+f_x$ and $c+f_y$. These must coincide. Likewise $b_y+f_y=c+f_x$. Also $b_x+f_x+f_y-g\in H$, as follows. If $z$ is unhit, compare paths between the updated $x$ and $z$, going via the center and $y$ and using $P_{yz}^{x}\supseteq S$. The two available translates of $S$ differ by the indicated amount. If $z$ is hit, compare paths between the updated $x$ and $y$, going via the center and $z$ instead. This gives $b_x+f_x+f_z-g\in H$, which suffices since $f_z-f_y\in H$. Even if $z$ is forgotten its spoke is still available.

The path from $x$ through the center to $y$ has weight
\[
                   b_x+b_y+f_x+f_y-g\in b_y+H,
\]
outside $S$. Thus it must have weight $c$. The preceding equalities give $b_x+b_y=2c$, whence $c+f_x+f_y-g=0$. This closes a zero cycle using the old path of weight $c$. The sufficient configuration is proved.

## Reaching it

Starting from three marks of cap zero, if the distinguished center is hit in the next multi-hit step, use that hit and the new center as the pair. Both caps are at most one. The direct path has weight outside $S$, and an old path family between that hit and another retained mark avoids the new center. Otherwise there are two distinguished centers of cap zero and two other marks of cap one. If either distinguished center is hit next, use the same argument. Otherwise the next center has cap zero, so retain just the three distinguished centers of cap zero. Their next multi-hit step suffices.

Single hits throughout preserve the data by the transfer rule, and all lists described have the smallest cap at least twice. Persistence to the end would contradict the final minimum degree. This completes the proof.

The hypothesis excludes the case of a translation replacing just one member of $S$ while leaving the others in the set. That is the remaining difficulty in extending this argument to all path sets.
