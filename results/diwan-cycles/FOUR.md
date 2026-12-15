# Short certificates at order four

**Theorem (computer-assisted).** For both the cyclic group of order four and the Klein four group, minimum degree five suffices for a zero cycle with arbitrary vertex and edge labels. Sharpness for the cyclic group is shown in [PROOF.md](PROOF.md).

Use the reverse minimum-degree order and transfer relation (1) of [PROOF.md](PROOF.md), with the indicated group and caps at most four. The proof of the transfer rule, including the ordinary triangle restart for three positions of cap two, uses only addition and inverses. A group automorphism can replace unit multiplication. There is no assumption that a vertex can be divided by two.

## Local rules

A pair of rank four at caps at most four finishes by persistence. A pair of rank three at caps at most two also suffices, by the rank propagation of [UNIFORM.md](UNIFORM.md), Lemma 1, with thresholds two and four. Equivalently, on the first double hit use the rank-three paths avoiding the new center and their extensions along the two spokes in the following rule.

For three positions $i,j,z$ of caps at most $4,3,3$, respectively, suppose each pair misses one value $m$. Finish if
\[
             m_{iz}+m_{jz}-a_z\in P_{ij}^z\cup\{m_{ij}\}.
\]
This is the [three-mark lemma](TAIL.md#a-strengthening-for-three-marked-positions) with baseline one. It applies to both groups. Its proof is independent of the longer calculations in the two referenced notes.

The ordinary normalized triangle has labels $-r_i$, direct path weights zero, and the alternative path through position $i$ has weight $r_i$. At least one $r_i$ is nonzero. Put this entry last and retain only this alternative and the three direct paths. Replace the first two vertex labels by zero. A mismatch on either of those positions is now harmless because the opposite pair keeps only its direct path, which already avoids that position. At the last position the label has not changed. Relation (1) therefore holds for the new triangle $(0,0,r_2)$, as detailed in [SHARP6.md](SHARP6.md#reaching-the-starting-rows-of-the-main-calculation).

In the cyclic group use the automorphisms $1,-1$ to reduce $r_2$ to one or two. In the Klein group write the elements as two-bit vectors numbered zero to three. Every permutation of the three nonzero elements is a group automorphism, since two distinct nonzero elements sum to the third. It suffices to check $r_2=1$.

## Finite closure

Start with those initial triangles. For each multi-hit addition use the star rule from [PROOF.md](PROOF.md), including the cardinality bound, all gains with the first normalized to zero, every center label, and all four actual labels for every retained hit. A mismatch inserts an intermediate vertex with the canceling edge. A star that is incompatible with a zero-free host can be discarded. If at least two old positions retain cap two, the new center supplies a third and the ordinary restart applies. Test the sufficient configurations above.

The certificate is a list of four-position tables. Each has four caps, four labels, the four avoidance masks for each of the six pairs, and the three disjoint-pair sum masks. A transition to a listed record is allowed after an addition by retaining four positions and permuting them to agree on all 35 entries. If no such match is used, continue from the full state. The minimum-cap tie must persist. There are no trial decisions in this verification. Every listed record and each initial triangle must pass the check, with failure on extinction or exceeding a storage or depth limit. The list is thus a closed family under host additions, with restarts and the stated finishing rules allowed. Induction on the number of additions remaining shows that no zero-free host can reach minimum degree five.

The generator [four.cpp](verification/four.cpp) computes linkages recursively across the latest center, and can try different choices of four positions. At a projection it expands the stored order of the four positions. The separate checker [check4.cpp](verification/check4.cpp) starts at each record individually and enumerates paths and disjoint paths in the explicitly added stars, as in [the certificate argument](SHARP6.md#the-two-programs). It uses the initial table for zero, one or two disjoint segments through the initial positions. The checker adds two binary digits with a carry in the cyclic case and without a carry in the Klein case.

| Group | Stored records | Checker visits | Center assignments checked | Restarts | Longest continuation |
|---|---:|---:|---:|---:|---:|
| Cyclic | 8,623 | 197,979 | 526,704 | 12,252 | 5 |
| Klein | 5,632 | 134,275 | 263,906 | 5,526 | 0 |

Both certificates passed. Zero continuation depth means every expansion reaches a finishing test, restart or listed record before another new state needs expansion. The main cyclic result also has the [earlier independent calculation](PROOF.md) without the three-mark shortcut. Run `python3 -B verification/reproduce.py four` to regenerate the two tables and verify them from scratch. See the [receipt](verification/receipts/four.txt).
