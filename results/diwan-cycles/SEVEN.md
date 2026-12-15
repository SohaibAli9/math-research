# Closure calculation for modulus seven

This note describes the reduction used for modulus seven. It follows [the order-six certificate argument](SHARP6.md), including the exact transfer of disjoint-path sums, the four-leaf test and the independent verification of a proposed list of sufficient tables. The degree target is eight.

## The hierarchy of sufficient configurations

All labels are in $\mathbb Z/7\mathbb Z$. The caps are ordinary upper bounds on degrees of the marked vertices in the current host prefix, and lie between two and seven. The most recent vertex of a prefix is a minimum-degree vertex there. If it hits a subset $B$ of the marks, its degree is bounded by the smallest updated cap $h$. Thus $|B|\le h$. Hits of zero or one position preserve the data as usual. For larger sets, the checker considers every possible gain and center label after one gain is fixed to zero, then every possible label at the retained hits subject only to the zero-cycle and finishing tests.

A full pair at caps at most seven persists or closes to a zero cycle. Three positions with caps at most $7,6,6$ use the [near-full three-mark lemma](TAIL.md#a-strengthening-for-three-marked-positions) whenever each pair misses one residue $m$ and the label $a_z$ of the designated lower-cap helper satisfies
\[
           m_{iz}+m_{jz}-a_z\in P_{ij}^z\cup\{m_{ij}\}.
\]
This covers a pair of rank six with caps at most five after waiting for its first common hit, as in the order-six proof.

For $r=5,4,3$, use the assertion $T_r$ that three positions of caps at most $r$ suffice if the three pairs admit translates of the same $r$-element set and one pair realizes its translate avoiding the remaining position. Prove these assertions in decreasing order. As soon as $T_r$ is proved, a pair with $r$ path weights at caps at most $r-1$ suffices by waiting for a common hit. Thus a pair whose rank exceeds its larger cap suffices, as does a pair of rank seven. In each auxiliary run the rank test uses only results from strictly higher ranks.

Use the same normal form for a translated triple as in [SHARP6.md](SHARP6.md#starting-and-restarting-a-translated-triple). Normalize the three copies to $S$, the helper label to zero by the avoidance promise, and give the other two positions arbitrary labels. Promise $S$ on their pair avoiding the helper, with the two other avoidance entries empty. The following are representatives under all translations and multiplications by nonzero residues.

| Rank | Sets | Masks |
|---|---|---|
| 5 | $\{1,2,3,4,5\}$ | 62 |
| 4 | $\{1,2,3,4\}$ and $\{1,2,3,5\}$ | 30 and 46 |
| 3 | $\{1,2,3\}$ and $\{1,2,4\}$ | 14 and 22 |

The checker tries all 49 ordered pairs of labels per representative. A reset on two remaining old positions of cap $r$ uses their old path set avoiding the new center of cap $r$ and extensions via a hit to obtain the other two translates. The checker verifies the needed translated sets directly. Every such reset follows a host addition.

The main calculation starts from the ordinary cycle of three marks of caps two. In the normalized triangle at least one of the $r_i$ is nonzero. Put that index last and multiply by its inverse. Keep only the zero direct path on the other two pairs and put zero labels on the first two positions. This gives the triangle $(0,0,1)$, with the transfer inclusion proved in [the order-six argument](SHARP6.md#reaching-the-starting-rows-of-the-main-calculation). At a restart the actual auxiliary graph can still be kept 2-connected with the stronger entries, even if a certified continuation has discarded some path promises.

## Certificate tests

[seven.cpp](verification/seven.cpp) searches for four-position records and sufficient triples at lower caps four, five and six, with at most one cap one higher. The program can skip or limit subsidiary trials. [check7.cpp](verification/check7.cpp) takes only positive records and checks each by enumerating disjoint paths on explicitly added stars over an initial table of up to four positions. Neither a rejected projection nor a cutoff constitutes a proof. The checker refuses an unverified continuation.

The normalization $t_i=3a_i$ sets the label $a_i+2t_i$ to zero in this group. Multiplication by any unit and permutations preserving cap order give the remaining choices of coordinates. The full entry comparison after an index lookup uses all four single-path masks per pair and the three joint masks. The lower-cap triple checks can refer only to verified higher-cap triples. Four-position entries can be reused only after a host addition. The number of additions remaining in the host justifies induction on the resulting finite lists.
