# Three missing path weights

This note gives the next step after [the two-missing-weight argument](TAIL.md). All groups here are finite abelian groups. All path weights include their ends.

**Local assertion (computer-assisted, odd order).** Let $|A|=k\ge7$ be odd. If two vertices of a prefix in the reverse minimum-degree order have degrees at most $d$ and at least $k-3$ different weights of paths between them, minimum degree $d+5$ in the final graph suffices for a zero cycle.

**Implication.** For odd $k\ge7$, apply the [uniform calculation](UNIFORM.md) with its thresholds $t_s=2s-3$ until reaching rank $k-3$. Every preceding threshold, including those for the intervening three-position configurations, is at most $2k-9$. The initial symbolic calculation may reach rank four directly. If no required rank is reached and no zero cycle occurs, some mark persists to the final graph with degree at most $2k-9$. Thus the local assertion implies sufficiency at minimum degree
\[
                          2k-9+5=2k-4.
\]
The remaining sections prove the assertion for the classes of groups covered by the final relation check.

## 1. Starting with three translates

Suppose no zero cycle occurs. A single hit on the initial pair moves the corresponding end with no increase of the cap and translates its path weights. A common hit must occur eventually. After it, there are three marks of degrees at most $d+1$ with a translated copy of the old $k-3$ values on each pair. The old pair has these values avoiding the center.

In fact assume only that three marks $X,Y,Z$ at degrees at most $d+1$ have sets $P_{XY}^{Z},P_{XZ},P_{YZ}$ each containing a translate of the same $S\subset A$ with three omissions. Here the superscript requires avoiding the specified mark. By the simultaneous path translations in [PROOF.md](PROOF.md), normalize all three copies of $S$ to
\[
                    S=A\setminus J,\qquad J=\{0,t,u\}.
\]
The three holes can be ordered arbitrarily. This freedom will let us use a permutation in the relation calculation. No division in $A$ occurs.

Throughout this note, **numbered caps** $3,4,5,6$ mean actual upper bounds $d+1,d+2,d+3,d+4$ respectively. Work with the table promises of [SHARP5.md](SHARP5.md#1-inductive-data). The two lowest caps must tie. In each step use the smallest updated cap on the new center and discard old marks raised above six. A cap of seven on the new center would extinguish all marks. Crucially, every subset of at least two marks is considered. We impose **no bound on the number of hits in terms of the numbered cap**.

Initially the three unrestricted entries are $S$ and $P_{XY}^{Z}=S$. The other two avoidance entries are empty. Give $Z$ label zero, which is permitted because its opposite pair is already promised avoiding it. Give $X,Y$ their actual labels. We mark these last two entries as unspecified. The computation can omit a path system using an unspecified label as a singleton. This never introduces a false promise. A nontrivial old segment through either of those ends is still charged at its prescribed full weight.

A single hit moves the corresponding position and preserves the same promises by the usual transfer. A multi-hit has gains $f_i$ equal to the center label $g$ plus the incident edge labels. Normalize the first gain to zero. To avoid a zero cycle it is necessary that
\[
                      g-f_i-f_j\in R_{ij},\qquad R_{ij}=A\setminus P_{ij},
\]
on every pair of hits. The set $R_{ij}$ is an upper bound on the actual omissions. A retained hit with a changed label moves to an intermediate position as in the earlier proofs. The transfer argument works for a table of promises even if many other possible paths are absent from the table.

## 2. Finishing rules and restarts

Every unrestricted pair continues to contain a translate of $S$. For a retained old pair this follows by preservation. For a pair from the center to an old position, go through any other hit. Consequently each $R_{ij}$ has at most three elements. If at least two old positions stay at numbered cap three, the center has cap three too. The old pair keeps its translate avoiding the center. This restarts the translated-triple assertion after one host addition. The independent checker tests the needed copies directly before accepting such a restart.

The further tests below all have earlier proofs independent of this assertion.

| Pair with numbered caps at most | Sufficient rank | Reason |
|---:|---:|---|
| 3 | $k-2$ | [Two missing weights](TAIL.md) with starting degree $d+1$. |
| 4 | $k-1$ | [Rank propagation](UNIFORM.md) with last thresholds $d+2,d+4$. |
| 6 | $k$ | A full pair persists or closes to a zero cycle. |

For a triple with all caps at most four, three translates of the same set of size $k-2$ suffice if the translate on one pair avoids the remaining mark. This is the [more flexible initial triple](TAIL.md#a-more-flexible-initial-triple) with baseline $d+1$. The two-point complements are translates precisely when their differences coincide up to sign.

The [near-full three-mark rule](TAIL.md#a-strengthening-for-three-marked-positions) applies at numbered caps $6,5,5$ in its indicated order. With one hole $m$ on each pair, the sufficient test for the helper $z$ is
\[
               m_{iz}+m_{jz}-a_z\in P_{ij}^{z}\cup\{m_{ij}\}.
\]
For an unspecified helper label use this rule only when the paths avoiding the helper already give all but one value. Finally the [four-leaf test](SHARP6.md#3-a-test-from-four-leaves-in-the-remainder-of-the-host) applies without change because all the actual degrees of the selected marks are strictly below the final minimum.

## 3. When the three holes form a subgroup

Assume $J=H$ is a subgroup of order three. This case has a short separate proof. Call a position distinguished if its **table label** belongs to $H$. Initially $Z$ is distinguished. We shall keep the following additional information separately from the table of $H$-valued paths.

> Every pair has all weights of $A\setminus H$, with paths avoiding all other marked positions whose **actual** labels are outside $H$.

This promise needs care initially. If an initial pole $X$ or $Y$ has actual label outside $H$, its opposite pair need not have this avoidance. For the initial stage instead use the weaker version that requests avoidance only for **distinguished** positions whose actual labels are outside $H$. The initial $X,Y$ have their actual labels, and the paths on $XY$ avoid $Z$. Thus the weaker version holds. Only this weaker version is needed until every retained position is distinguished.

### Preserving the information

Suppose there are at least three marks, all of numbered cap at most six, of which at least two have cap at most five. In a multi-hit addition, the conditions on each pair of hits give $g-f_i-f_j\in H$. With three or more hits this places every gain, and then $g$, in $H$. With two hits use a third untouched mark. The two routes to it via the hits supply translates of $A\setminus H$ from the center. Unless the difference of the gains belongs to $H$, they fill $A$. Thus again every gain and $g$ belong to $H$, or the proof finishes. The center is distinguished.

A retained distinguished hit $i$ cannot have actual label $b_i$ outside $H$. Indeed choose another retained old mark $j$ and a hit $z$ distinct from both. With two hits choose $j$ untouched. With at least three hits another old cap at most five guarantees a choice of $j$. When $b_i\notin H$ the old $z$-$j$ paths of weights $A\setminus H$ avoid the actual position $i$. Going directly from $i$ through the center to $z$ and then along these paths supplies
\[
                        (A\setminus H)+b_i+f_i+f_z-g
\]
on the updated pair $i,j$. Together with its old set this fills $A$. This proves the claim. When every cap is six, a multi-hit star either has a full pair, has an untouched mark and loses every hit, or hits all marks and has $g,f_i\in H$ by the three-hit argument. No retained hit of cap six requires the claim.

On the retained pairs the outside-$H$ information persists. Extend old paths to the center by any other hit. The needed avoidances are of untouched positions, since a retained distinguished hit has actual label in $H$. A single hit poses no problem either. Normalize its gain to zero and move its mark to the new vertex. Other paths automatically avoid the new vertex, and existing avoidances still hold. These facts also show that all label changes within $H$ preserve the additional promise.

### Obtaining two low distinguished positions

Start with the three caps equal to three. If the first multi-hit addition includes $Z$, retain $Z$ and the new center, with caps at most four. The direct path has weight in $H$. Retain any other old mark as a helper. Otherwise two distinguished centers of cap three and two other marks of cap four are available. If either distinguished center is included in the next multi-hit, it and the new center yield the same pair. If neither is hit, retain only the three distinguished centers of cap three. Their next multi-hit yields the pair. Throughout, the smallest assigned cap occurs at least twice.

Now use the distinguished pair and one helper, with caps raised to $4,4,5$. Until both ends are hit together, the pair can be kept. If one end and the helper are hit, replace that end by the new center of cap at most four and keep the updated old end as helper. The path within $H$ extends at an $H$-valued gain. Single hits carry the same pair forward by the general rule.

On the first common hit, keep just the two updated ends and the new center, all of caps at most five. All three are distinguished and have actual labels in $H$. One old path between the ends has weight in $H$. Compress that path to an edge by subtracting its two endpoint labels, even if its internal labels were not in $H$. Together with the two new spokes it gives a triangle labeled in $H$ with nonzero cycle weight. Its linkage promises hold since the old path avoids the new center, and either new edge avoids the other old end. There are no mismatches at these three positions.

### Finishing inside the subgroup

Subtract three from each numbered cap in the following auxiliary run. The triangle starts at the effective caps $2,2,2$, and allowed effective caps are two and three. The model is now an ordinary $H$-labeled 2-connected graph, carrying the usual transfer relation for its path systems. Keep the outside-$H$ information as a separate promise on actual pairs. Every table label is in $H$. In particular the outside-$H$ information now gives the requested avoidance for every other position with actual label outside $H$.

A full $H$-pair together with that promise is a full $A$-pair. Otherwise the subgroup restriction on multi-hit stars above applies. Every retained hit needing a label can use a label in $H$ or a full pair is forced. The auxiliary run always has a third position before a multi-hit step. The ordinary triangle restart within $H$ does not change which actual labels are outside $H$, since all its potentials are in $H$. One-hit extensions preserve the separate promise even if the new actual label is outside $H$.

The small [subgroup checker](verification/subgroup3.py) takes $H=\mathbb Z/3\mathbb Z$ and checks every subset of at least two hits, without an upper bound on the number of hits. It fails on loss of the third position before a full pair, or on possible extinction. There are 234 expanded states, 2,372 hit subsets, 5,186 admitted center assignments and 220 restarts. The largest expanded depth is three. This closes the subgroup case. Its use of the unrestricted hit subsets is important because effective caps do not bound the number of new edges.

## 4. Finite choices for arbitrary abelian groups

Let $U=\langle t,u\rangle$. The group $U$ can be much smaller than $A$. For all computations below represent a promised set either as a finite list of elements of $U$, or as the complement **in $A$** of a list of at most three elements of $U$. A cofinite list here means this second representation, even though $A$ itself is finite. Under a translation add the constant to every listed element, in either representation. Union of two complements intersects their lists of holes. Adding a finite list to a complement deletes the indicated holes. One old matching, followed by a fixed adjustment, gives one contribution to a new linkage set. There is no product of two independently chosen old matchings.

Initially every unrestricted pair has exactly the three listed holes. An unrestricted pair continues to be represented by a complement with at most three listed holes, by preservation or by going through another hit to reach the center. All other sets are lower bounds as in Section 1.

### Gains

Take the first hit $i$, and put $f_i=0$. Each other hit $j$ requires $r_j=g-f_j\in R_{ij}$. With a third hit $\ell$ we have
\[
             g\in R_{ij}+R_{i\ell}-R_{j\ell}.
\]
With just two hits, use any unhit mark $y$. Otherwise the checker fails. Unless the center and $y$ form a full pair, the two routes through $i$ and $j$ must have a common missing value, giving
\[
             g\in R_{ij}+R_{iy}-R_{jy}.
\]
Thus $g$ and all $f_j$ come from finite lists in $U$. The checker enumerates the list for $g$, then takes $f_j=g-r_j$ for every other hit, checking the zero-cycle exclusions on all pairs.

### Labels of moved positions

An unchanged position keeps its old label, including an unspecified one. For a retained hit $i$ with changed label $b_i$, choose another retained old mark $j$ and a hit $z$ distinct from both $i$ and $j$. The checker requires such a choice. The old $z$-$j$ paths in the table lift in the host avoiding $i$ since it was a mismatch. The path starting at the updated $i$, going directly through the center to $z$ and then taking one such path, contributes
\[
                    (A\setminus R_{zj})+b_i+f_i+f_z-g
\]
on the pair $i,j$. Comparing with its old set shows that, unless that pair is full,
\[
                    b_i\in R_{ij}-R_{zj}+g-f_i-f_z .
\]
This covers all moved labels by finite lists in $U$. An unchanged unspecified label may be outside $U$. It can still be kept as an unspecified symbol, since we never use its singleton contribution. A later one-hit step leaves the same table even if the actual label changes. This proves the claimed finite arithmetic reduction.

## 5. Certificates and substitution

Write $e_1=(1,0),e_2=(0,1)$ for the generators of $\mathbb Z^2$. A prototype is a lattice
\[
         L=\langle (a,0),(b,c)\rangle\ \subseteq\ \mathbb Z^2
\]
where a zero generator can be omitted. Work with formal coefficients modulo $L$. The intended map sends $e_1,e_2$ to $t,u$. Its kernel need only **contain** $L$. If $c>0$, reduce the second coordinate to $[0,c)$ by subtracting a multiple of $(b,c)$. If $a>0$, then reduce the first to $[0,a)$. This is a unique representative, including when one generator is missing.

The [search program](verification/three_missing.cpp) proposes four-position records and auxiliary triple records as in the other certificate proofs. The [separate checker](verification/check_missing.cpp) reads the lattice and the proposed positive records. It verifies all of them and the initial table. The numerical labels and weight lists use pairs of integer coefficients in the prototype. The symbol for an unspecified label is separate from all legal coefficients. The search can retain a subset of explicitly enumerated finite entries. The checker verifies any use of such a record by inclusion.

On four positions keep the caps, labels, all single-path sets with avoidance, and all three joint sets. On a triple record the minimum cap is four or five, with at most one position one higher. The verification order is higher-cap triples, then lower-cap triples, then all four-position records, then the starting triple. A triple can use a checked triple at a strictly higher level. It cannot project to four marks. For the main calculation only after a host addition can one pass to a four-position record. These rules ensure the same induction on the remaining host additions as in [SHARP6.md](SHARP6.md#4-what-a-certificate-certifies).

As in the order-six checker, explicit new stars are enumerated over the positions of the current starting record. A path system uses at most two nontrivial segments from it. The checker takes the corresponding single entry with avoidances, or the prescribed joint entry. A visited unspecified initial position must be an endpoint of such a segment. Otherwise its contribution would be an unspecified singleton and the system is omitted. The stronger alternative of using the old position internally after a terminal moves is still available through the appropriate old linkage entries. The checker computes fresh values of every tested pair directly. It does not infer a disjoint sum from separate single-path queries.

### Which specializations of the prototype are covered

A run exports a list $D_L$ of nonzero coefficient differences. It verifies the local assertion for every homomorphism $\phi:\mathbb Z^2\to A$ such that
\[
               L\subseteq\ker\phi,\qquad D_L\cap\ker\phi=\varnothing .
\]
The following are the operative rules in [check_missing.cpp](verification/check_missing.cpp).

1. Formal equalities remain true after substitution. A finite list maps to its list of images. A complement of a list maps, by convention, to $A$ minus the list of images. This convention is a statement of the path promise, not the set-theoretic image of the complement in a free group.
2. Deleting a hole because it agrees formally with an available weight is safe. When intersecting lists of holes, a dropped hole must differ from every entry of the other list. Those nonzero differences are recorded. The same applies whenever the checker certifies that a proposed value is available because it lies outside a list of holes. The comparison routine also records the unequal alternatives needed when deciding whether a hit changes its known label.
3. A list of candidates chosen from hole sums or differences continues to cover all required candidates. Some may coincide under substitution, which only creates duplicate choices. For rank bounds, fewer distinct images among the holes can only improve the guarantee. The two-hole translation rule uses formal equality up to sign. If two holes merge at a low pair the stronger rank test applies. Restarts check actual formal translates of the original set of holes, whose three images are required to be distinct.
4. For a record comparison, inclusion of finite lists and reverse inclusion of lists of holes use positive equalities. Inclusion of a finite promise in a complement records the required inequalities. A lookup or ordering of syntactic keys merely chooses a record. Extra identifications of keys in the group do not prevent using this same record.
5. The quartet test separately records inequalities excluding a common opposite-pair sum, and those excluding a particular cross equality when the split is ruled out that way. Otherwise it checks that each candidate within-pair sum is promised on a crossed old matching.

Together these facts give induction under substitution on every checked continuation. Integer coordinates, the number of positions and the depth are checked against storage bounds. Reaching a bound cannot produce a positive certificate verification.

## 6. Exhausting the relation cases

Let $K$ be the unknown kernel of the map from the coefficient lattice to $A$. At a node $B$ of the case calculation, assume $K\supseteq B$. The root is the zero lattice. The six reorderings of the holes give six unimodular changes of coordinates, since the new differences are $s_1-s_0,s_2-s_0$ for a permutation of $0,e_1,e_2$. Their inverses give the same six possibilities. A proof for one relabeling covers the corresponding relabeling of every further specialization.

In these coordinates choose a checked prototype $L\subseteq B$ for which $D_L$ is disjoint from $B$. The preceding certificate applies unless $K$ also contains a member $v$ of $D_L$. For every such possibility the calculation requires the child lattice
\[
                            B+\mathbb Z v .
\]
This is a strict enlargement. Lattices containing $e_1,e_2$ or $e_1-e_2$ individually are impossible because the three holes are distinct. In an odd-order group one can also exclude a lattice containing twice any of these three vectors. Reordering the holes may identify some children. The special lattice $\langle(3,0),(1,1)\rangle$ is covered by Section 3, since $3t=0$ and $t+u=0$ force $J$ to be a subgroup of order three.

The arithmetic in [cover.py](verification/cover.py) uses integers of arbitrary precision. To add $(x,y)$ to a lattice $(a,b,c)$, let $h=\gcd(c,y)$. If $h=0$ the new horizontal generator has first coordinate $\gcd(a,x)$. Otherwise choose $p,q$ with $pc+qy=h$. The new second generator can be taken as $(pb+qx,h)$. The horizontal subgroup is generated by $(a,0)$ and $((cx-by)/h,0)$, so take the greatest common divisor of those first coordinates. Reduce the remaining horizontal component modulo that greatest common divisor when nonzero. These operations generate the same lattice by Bézout's identity.

No child can lead back to its own node, even after reordering. Either the rank rises or, at equal rank, the content of a rank-one generator or the index of a rank-two lattice strictly decreases by divisibility. The checker verifies this on each edge. At the end every valid child must have been checked. The extra enumeration of small finite kernels is a control only.

For odd order the [cover](verification/cover.py) uses twelve nodes including the subgroup case. Its conclusion about all odd groups is an implication from the exhausted relation cases. No extrapolation from large numerical primes is needed.

## 7. Check results

Run `python3 -B verification/reproduce.py three-odd` together with the uniform and two-missing-weight checks for the odd-order result. The [odd-order receipt](verification/receipts/three-odd.txt) includes the eleven positive table digests, the separate subgroup check, the differences used by the independent verifier, and the complete case tree. As a control, the arithmetic checker tested all 441 valid kernels of odd index at most forty.

The free prototype uses $L=\{0\}$, with no prior relation between $t,u$. Its independent replay checks 138 four-position and 3,174 triple records. The additional prototypes include torsion and arithmetic progressions. A proof for just the free prototype would not imply the theorem.

Each verified transition keeps a position of actual degree at most $d+4$, or invokes an already proved sufficient configuration. Consequently a zero-free host of final minimum degree $d+5$ cannot realize the starting triple in any of the covered cases. By Section 1 this proves the local assertion for the covered groups. In particular the minimum degree $2k-4$ suffices for every odd-order abelian group of order $k\ge7$.
