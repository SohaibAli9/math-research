# Two levels and three levels including the mean

**Theorem.** For every \(n\ge2\), every tournament score sequence on \(n\) alternatives with exactly two distinct scores has a unit profile. One ballot ranks every higher-scoring candidate above every lower-scoring candidate. The multiplicities of the two scores are arbitrary. The proof covers both parities, including score gaps that do not divide the number of candidates.

All ranks in the proof are zero-based, with larger ranks preferred. Label the candidates \(0,\ldots,n-1\) in order of **decreasing** target score \(D_i\). The ballot \(C_i=n-1-i\) is fixed. Two rank permutations \(a,b\) have disjoint inversion sets if there is no \(i<j\) with both \(a_i>a_j\) and \(b_i>b_j\). Equivalently, adding \(C\) to \(a,b\) gives a unit profile.

## Dividing deviations

Suppose \(a,b\) are permutations with disjoint inversion sets. Let \(w\) be a positive integer dividing all \(a_i+b_i-(n-1)\). Then there are permutations \(A,B\), still with disjoint inversion sets, satisfying
\[
             A_i+B_i-(n-1)=\frac{a_i+b_i-(n-1)}w.
\]

Indeed, put \(c_i=n-1-b_i\), and let \(P(x)\) be the zero-based position of \(x\) when the integers \(0,\ldots,n-1\) are ordered by residue modulo \(w\), then by increasing value within each residue. Use
\[
              A_i=P(a_i),\qquad B_i=n-1-P(c_i).
\]
The two arguments \(a_i,c_i\) have the same residue, so their difference in the new positions is their old difference divided by \(w\). Between two candidates with different residues the two new ballots disagree. Between candidates in one residue they preserve the respective old comparisons. This proves both properties, even if the residue classes have unequal sizes.

In particular it suffices to find two disjoint-inversion permutations with
\[
                        a_i+b_i=2i+2D_i-(n-1).                 \tag{1}
\]
Dividing by \(w=2\) in the lemma gives \(A_i+B_i=i+D_i\). With \(C\), the rank total is then \(n-1+D_i\), exactly as required by the pairwise identity in [PROOF.md](PROOF.md).

## A recursive rank split

**Lemma.** Let \(l,k,p,q\) be positive integers satisfying
\[
                    lp=kq,\qquad p\le k,\qquad q\le l.
\]
There are two permutations \(a,b\) of the integers from 0 to \(l+k-1\) with disjoint inversion sets such that \(a\) preserves the two consecutive groups of lengths \(l,k\), and
\[
 a_i+b_i-2i=
 \begin{cases}
     p & 0\le i<l,\\
    -q & l\le i<l+k.
 \end{cases}                                                     \tag{2}
\]

**Proof.** Induct on \(l+k\). If \(p=k\) then \(q=l\). Use \(a_i=i\) and \(b_i=(i+k)\bmod(l+k)\). When \(p<q\), exchange \((l,k)\) and \((p,q)\) with \((k,l)\) and \((q,p)\), respectively. A solution for that case gives one for this case by replacing each rank permutation \(v_i\) by \(l+k-1-v_{l+k-1-i}\). This reverses and negates the shift list, preserves the group condition in the reflected order and preserves disjointness. We may therefore take \(q\le p<k\).

Put \(u=l-q\) and \(v=k-p\). Then \(pu=qv\), and \(0<u\le v\), \(0<q\le p\). By induction there are permutations \(x,y\) of \(0,\ldots,k-1\) for the smaller parameters
\[
                            (p,v,u,q).
\]
In particular \(x_j<p\) exactly when \(j<p\). Define the large permutations as follows.
\[
 \begin{aligned}
   a_i&=i,       & b_i&=p+i                       && (0\le i<l),\\
   a_{l+j}&=l+y_j, & b_{l+j}&=x_j+l\,\mathbf1_{x_j\ge p} && (0\le j<k).
 \end{aligned}
\]
The first \(l\) values of \(b\) fill \([p,p+l)\). Its remaining values come from the increasing injection skipping this interval. Both rows are permutations. The first preserves the two groups. Thus no comparison between groups, or within the first group, is inverted in both. Within the last group this follows from disjointness for \(x,y\), since the injection preserves order.

The shift on the first group is \(p\). On the second it is
\[
       x_j+y_j-2j-l+l\,\mathbf1_{j\ge p}.
\]
For \(j<p\) this equals \(u-l=-q\). For \(j\ge p\) it equals \(-q-l+l=-q\). This proves the lemma.

## Application

Let the higher score \(d_H\) occur \(l\) times and the lower \(d_L\) occur \(k\) times. Set
\[
              p=2d_H-(n-1),\qquad q=(n-1)-2d_L.
\]
These integers are positive since the mean lies strictly between the two levels. The total score identity gives \(lp=kq\). Landau at the end of the lower group says \(kd_L\ge\binom{k}{2}\), hence \(q\le l\) and \(p\le k\). The recursive split now gives exactly (1). The division lemma and the fixed ballot \(C\) finish the proof. A one-level list also works, by taking \(a_i=b_i=i\) in (1).

The implementation in `verification/two_levels.py` uses an explicit stack. The main recursion decreases the number of candidates, and a reflection is followed immediately by a decrease. No search is used. The tests enumerate rank splits without a parity restriction and separately enumerate all two-level score sequences in the tested range by the multiplicity and score of the lower group. Every resulting profile is checked by computing every majority and requiring the labelled scores in order.

## Scope of the reduction

For an arbitrary sorted score list, solving (1) with disjoint inversions would suffice. The row \(2D_i-(n-1)\) of required shifts is nonincreasing, has sum zero and satisfies \(\sum_{i<t}(2D_i-(n-1))\le t(n-t)\) by the upper-end Landau bounds. The recursion above handles exactly two constant groups. It uses the uniform shift of the first group and the smaller solution's preservation of a specified cut. For several changes of level, the existence of solutions to (1) with the required order properties remains to be justified.

## Joining lists of margins

There is no need to specify which label gets a particular value of \(D\) in (1). In particular we may work with the multiset of **margins**
\[
                       m_i=2D_i-(n-1).
\]
Here the margin is the outdegree minus the indegree of a vertex in the tournament. It is separate from the vote margin of one on each comparison.

If the margins split into balanced groups, and each group admits two disjoint-inversion permutations with shifts \(a_i+b_i-2i\) given by that group's margins in some order, concatenate the permutations in the same block order, adding the block offset to both local ranks. The shifts are unchanged with the new indices. There are no inversions between blocks. Division by two now applies at the global size. This gives a sufficient criterion for any number of levels. For example, each group may be a zero or have two opposite values \(p,-q\) in balanced proportions with group size at least \(p+q\). Indeed if the counts are \(l,k\), balance gives \(p/k=q/l=(p+q)/(l+k)\), so the lemma applies.

## Every three-level list with the mean present

**Theorem.** Every tournament score sequence with three distinct scores, one of them the mean, has a unit profile. This includes arbitrary multiplicities and arbitrary gaps subject to the tournament conditions.

**Proof.** Write the multiset of nonzero margins as \(l\) copies of \(p>0\) and \(k\) copies of \(-q<0\). Then \(lp=kq\). The upper and lower Landau bounds give \(l+p\le n\) and \(k+q\le n\). First solve the two-permutation problem at the auxiliary size
\[
                         m=\max(l+k,l+p,k+q).
\]
No parity condition is needed at this intermediate stage. If \(m=l+k\), the two-level lemma applies. Otherwise \(p>k\) and \(q>l\) by balance. By reflection it suffices to handle \(m=k+q\). The remaining number of zero margins at this size is \(q-l\).

At the cut before the final \(k\) negatives, the upper bound \(qk\) is attained. Remove their \(k\) units of contribution to each earlier margin. The first \(q\) positions then require
\[
                    (p-k)^l, \quad (-k)^{q-l}.
\]
These shifts balance, \(p-k\le q-l\) by the choice of maximum, and \(k\le l\) follows from \(k+q\ge l+p\) and \(lp=kq\) with \(p>k\). Hence the two-level lemma gives permutations \(x,y\) there. Use
\[
      a=(x,q,q+1,\ldots,m-1),\qquad
      b=(k+y,0,1,\ldots,k-1).
\]
The shifts increase by \(k\) on the first part and equal \(-q\) on the second. There is no common inversion across the join. Reflect when the other end attained the maximum.

Finally append \(n-m\) fixed ranks to both permutations. Every added shift is zero and every previous shift is unchanged. Now divide at the **original** size \(n\) as in (1). This recovers the prescribed score multiset. The fixed ranks appended at the end explain why this argument need not preserve a decreasing-score order on a ballot. The function `construct` in `verification/middle.py` implements this proof.

### A second construction on a subfamily

Let the order be \(n=2h+1\) and the three scores be \(h-q,h,h+p\) with \(p,q>0\). Put \(g=p+q\) and let \(s\) be the number of scores unequal to \(h\).

**Theorem.** A unit profile exists if \(g\le h\) **or** \(s=g\). A further sufficient test applies in the sparse case below.

The two outer multiplicities are \(sp/g\) at the low score and \(sq/g\) at the high score. When \(s=g\), Landau gives \(n-g\ge\max(p,q)\), so the block swap in [STAIRCASE.md](STAIRCASE.md) applies, including the short-rotation case. When \(s\ge2g\), the nonzero margins are \(2p,-2q\), and the previous joining criterion applies.

It remains to consider \(s<2g\). Write \(d=\gcd(p,q)\), \(m=g/d\), and \(r=s/m\), an integer by the multiplicities. A rotation by \(p\) on \(g\) ranks is a permutation with \(d\) cycles, one on each residue class modulo \(d\). Within each cycle exactly \(q/d\) elements move up by \(p\), and \(p/d\) elements move down by \(q\). Keep only the first \(j\) cycles in residue order, fixing all other indices. This permutation fits on the first \(g-d+j\) ranks since every later position is fixed.

In the regular profile of [PROOF.md](PROOF.md), any disjoint intervals of lengths at most \(h+1\) on one ballot may be permuted independently. If \(g\le h\), distribute \(r<2d\) cycles into at most two intervals of length at most \(g\). They fit since \(2g\le n\). This gives exactly the desired changes from regularity. More generally, if \(c=h+1-g+d>0\) and \(g>h\), a sufficient fit condition is
\[
                            \lceil r/c\rceil(g-d)+r\le n.
\]
Use that many intervals with up to \(c\le d\) cycles in each. The function `alternative` in `verification/middle.py` also implements these criteria. The preceding theorem handles their remaining cases.

## The stronger finite experiment

The program `verification/margins.cpp` also checks (1) with a prescribed order of the margins. More generally it enumerates all nonincreasing integral \(m_i\) with sum zero and
\[
                    \sum_{i<t}m_i\le t(n-t)\quad(1\le t<n).
\]
With step two the entries additionally have parity \(n-1\bmod2\). This is exactly the original score-list domain in reverse order after taking margins. With step one, the intermediate rank-splitting problem makes sense independently of the original three-voter question.

For a tight cut at \(t\), subtract \(n-t\) from the first \(t\) margins and add \(t\) to the rest. The two shorter words satisfy the corresponding bounds by subtraction. Use one permutation keeping block order and the other exchanging the blocks. The shifts then regain precisely the deducted offsets and there is no common inversion. Reversing the word and negating it uses the reflection of both rank permutations. The search therefore keeps one member of each reflected pair with strict proper cuts. At a search step it tests free rows and columns on each prescribed sum and forbids any choice that would invert a previously assigned comparison in both permutations. At the root one can exchange the two rows. Every completed assignment is checked for its sums, permutations and common inversions. At step two the code also divides ranks and checks all resulting majority comparisons.

The intermediate assertion holds for step one through order 13, and with step two through order 17. These computations use no larger-order inference. They are separate from the longer search for the opposite fixed ballot using binary X-rays.

## A common multiplicity at any number of levels

**Theorem.** Let the scores have the correct total and let the nonzero margins be the multiset of \(c\) copies of one nonempty list \(t\). Put \(p=\max t\), \(q=-\min t\), and let \(d\) be the gcd of the absolute values in \(t\). If
\[
                           c\ge p+q-d,
\]
there is a unit profile. The number of central scores is arbitrary. In particular one may take \(c\) to be the gcd of all the noncentral multiplicities. More generally, the maximum partial sum of any nonnegative walk ordering of \(t\) can replace \(p+q-d\).

**Proof.** The list \(t\) has sum zero. Order its steps to stay between 0 and \(p+q-d\). Take a positive step below \(q\) and a negative one at or above \(q\), until one sign runs out. Each height is a multiple of \(d\). In the remaining monotone part the walk ends at zero. Write \(s=|t|\) and \(H_i=\sum_{j=1}^i t_j\) with \(H_0=H_s=0\).

Make consecutive blocks of sizes \(u_1,v_1,\ldots,u_s,v_s\), where
\[
                      u_i=c-H_{s+1-i},\qquad v_i=H_i.
\]
Starting with two increasing permutations, exchange each pair of neighbouring blocks on alternating rows, preserving the order inside each block. Each row makes disjoint adjacent exchanges. Empty blocks stay in the indexing and exchanges with them do nothing. No pair of candidates reverses on both rows. A member of any block has shift equal to the next size minus the preceding size, using zero outside the list.

Thus block \(u_i\) produces \(u_i\) copies of \(t_i\). For \(i<s\), block \(v_i\) produces \(v_i\) copies of \(u_{i+1}-u_i=t_{s+1-i}\). The last block \(v_s\) is empty. The total multiplicity contributed for position \(i\) of the original walk is \(u_i+v_{s+1-i}=c\). This handles repeated step values as well. Append the central margins as fixed points, then use the division lemma globally. This construction chooses its own order on the fixed ballot.

The script `verification/repetitions.py` constructs and checks the pair of permutations before dividing, then checks every pair of candidates on the resulting ballots. The proof makes no assumption that the list of different scores is short.
