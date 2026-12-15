# Three linear ballots with no unanimity

## Scope and notation

This note addresses Karpov and Karabekyan, [Conjecture 1, Section 10](https://arxiv.org/pdf/2612.15764v1#page=17). The paper uses one-based ranks, with the highest rank preferred. Here positions and labels in the proofs run from 0 to \(m-1\). A ballot written as a list runs from best to worst. The scripts use candidate names 1 through \(m\).

Let \(d_0\le\cdots\le d_{m-1}\) be nonnegative integers. Write
\[
 e_i=d_i-i,\qquad H(k)=\sum_{i<k} e_i.
\]
Landau's conditions are \(H(k)\ge0\) for all \(k\) and \(H(m)=0\). In particular \(e_0\ge0\), \(e_{m-1}\le0\) and \(e_{i+1}\ge e_i-1\). The upper bound \(d_{m-1}\le m-1\) follows from the last two prefix conditions. We allow a singleton as a trivial building block.

The strongest one-sided result in this package is proved in [QUARTETS.md](QUARTETS.md). It covers positive deviations at most four, or negative deviations at least minus four, at arbitrary order. The smaller bounds below give elementary cases and a simpler independent check up to three.

The [staircase family](STAIRCASE.md) and [bounded prefix slack](SLACK.md) give X-ray witnesses for additional families at arbitrary order. A separate [rank-splitting argument](TWO-LEVELS.md) covers all two-level score lists and a class of three-level lists.

## Direct identities and conventions

Let \(a_v(i)\) be the number of alternatives placed below \(i\) in ballot \(v\), so the paper's rank is \(1+a_v(i)\). A profile is a unit profile exactly when the vectors \((a_1(i),a_2(i),a_3(i))\) form an antichain in coordinatewise order. Each coordinate is a permutation, hence distinct candidates never agree in a coordinate. Strict domination is therefore the same as a unanimous comparison.

For a unit profile let \(D_i\) count the opponents defeated by \(i\). Summing support over all its opponents counts two votes per win and one per loss. Thus
\[
 \sum_v a_v(i)=2D_i+(m-1-D_i)=m-1+D_i.
\]
This is equation (3) of the paper after adding three to the left and right sides. If the first ballot is relabelled to read \(0,1,\ldots,m-1\), and \(r_v(i)\) counts candidates **before** \(i\) on ballot \(v\), then
\[
 D_i=2(m-1)-i-r_2(i)-r_3(i).
\]
For \(i<j\), call the pair inverted in a ballot if \(j\) precedes \(i\). The last two inversion sets must cover every pair. In their symmetric difference \(i\) wins, and in their intersection \(j\) wins. In particular, relabelling a ballot to the identity does not prescribe how scores occur on that ballot.

If the identity ballot also lists the scores in nondecreasing order, the remaining ranks must satisfy \(a_2(i)+a_3(i)=i+d_i\). Conversely, these strictly increasing sums guarantee that voters 2 and 3 cannot both prefer \(i\) to \(j\) when \(i<j\). A permutation matrix using these distinct antidiagonals yields a unit profile, by assigning the row and column of the selected cell to the corresponding candidate. This is the zero-based version of Proposition 2 of the paper. It explains the stronger binary X-ray test.

## A sufficient family with one bound on the deviations

**Theorem.** A unit profile with the specified scores exists if
\[
 \max_i e_i\le 2 \qquad\text{or}\qquad \min_i e_i\ge -2 .
\]
The other extreme is unrestricted. In this construction the first voter ranks larger scores first. The number of pairs where a lower index beats a higher one is exactly \(\sum_i\max(e_i,0)\), the smallest possible for these labelled scores.

**Proof.** Start with a first ballot \(W\) ranking larger indices above smaller ones. By reversing all ballots and replacing every label \(i\) by \(m-1-i\), one obtains the dual sequence \(d^*_i=m-1-d_{m-1-i}\), with deviations \(-e_{m-1-i}\). This preserves the first ballot and the unit condition. It suffices to handle \(\max e_i\le 2\).

A positive position \(i\) is a source with supply \(e_i\) equal to one or two. A negative position \(j\) is a sink with demand \(-e_j\). We will select pairs \((i,j)\) with \(i<j\), making \(i\) beat \(j\) against the order of \(W\). All other pairs will follow \(W\). Each source must be used exactly as often as its supply and each sink as often as its demand. No pair may be repeated.

Ignore the zero deviations, and take each maximal consecutive run of negative signs in this shortened list as a phase. The demands in a phase contain every integer from 1 to their maximum. Indeed, the first negative after a nonnegative entry is \(-1\), and a move toward more negative values is by at most one. Every phase is preceded by a fresh run of positive signs ending in a supply of one, including when zeros separate the runs. This follows from the same step bound. No supply in that fresh run has yet been spent.

**Packing a phase.** List its sink demands in nonincreasing order and group successive entries in pairs. Each pair is \((b,b)\) or \((b+1,b)\). Give it \(b\) double rows, each incident to both sinks. An unequal pair has one remaining incidence at its larger sink. If there is a last unpaired sink its demand is one, so it too has one remaining incidence. Pair these remaining incidences arbitrarily, making a double row at each such pair and at most one single row overall. Every double row has two distinct sinks. There is an ordering of the sinks in which every double row has consecutive endpoints. Indeed, the initial pairs are two-vertex paths and a lone sink is a singleton. Each path exposes at most one endpoint to the second pairing. Orient the two paths in a matched pair so their exposed ends meet, and concatenate them. A path participates in at most one such join. Parallel rows between the same two sinks represent different sources and cause no difficulty.

If the phase has total demand \(T\), the packing uses \(\lfloor T/2\rfloor\) double rows and \(T\bmod 2\) single rows. Let \(a,b\) be the counts of available earlier sources of supply one and two. The prefix inequality at the end of the phase gives \(a+2b\ge T\), and the fresh positive run gives \(a\ge1\). Use \(\min(b,\lfloor T/2\rfloor)\) double sources. Split each other double row into two single rows, one at each endpoint. The required number of single sources is at most \(a\), by the two inequalities just given. Assign distinct available sources to the rows of each size. Each assigned source is spent in full. At the end all supply is used because the total deviation is zero.

**Turning the pairs into votes.** Concatenate the sink orders of the phases. Each source now has an interval of one or two consecutive sinks as its neighborhood. Sort the rows by left endpoint and then right endpoint. Both endpoints are nondecreasing, since a row starting strictly earlier ends at most one position after its start. For ties of both endpoints fix any order.

* Ballot \(U\) lists the sinks in the chosen order and inserts each source immediately before its left endpoint. At a shared insertion point use the row order.
* Ballot \(V\) lists the sinks in reverse order and inserts each source immediately before its right endpoint. At a shared insertion point use the reverse row order.
* Put all zero positions at the front of \(U\) and at the back of \(V\) in opposite orders.

The last two ballots disagree on every pair of sources and on every pair of sinks. They also disagree on every pair involving a zero position. For a row with interval \([L,R]\), they rank the source above a sink in position \(t\) precisely when \(t\ge L\) in \(U\) and \(t\le R\) in \(V\), respectively. Thus they agree exactly on selected source-sink pairs and always in the direction opposite to \(W\). Every margin has absolute value one. Starting from the \(i\) wins of candidate \(i\) in \(W\), the change is \(e_i\), as required.

Any tournament with these labelled degrees needs at least \(e_i\) wins over larger indices at each positive position, since only \(i\) smaller indices exist. This proves minimality and completes the proof.

The argument needs the sorted input and the one-sided bound. The code in `verification/paths.py` implements precisely this construction. Sorting dominates the time to generate the ballots, since the total positive supply is at most \(2m\). Direct verification takes quadratic time.

## Joining profiles at a minimum of the slack

**Lifting theorem.** Suppose \(m\ge 2\). Choose \(k\) minimizing \(H(k)\) over \(1\le k<m\) and put \(h=H(k)\). After duality if needed, \(k\le m-k\). If the two smaller lists below have unit profiles with one ballot listing their scores in nondecreasing order from the top, then the original list has a unit profile. In particular, validity of the binary X-ray conjecture through order \(N\) implies validity of Conjecture 1 through order \(N+1\).

**Proof.** Write \(b=m-k\). We have \(0\le h\le H(1)=d_0\le (m-1)/2\) by the mean, so \(h\le b\). Define
\[
 A=(d_0-h,d_1,\ldots,d_{k-1}),\qquad
 B_j=d_{k+j}-k+\mathbf{1}_{j\ge b-h}\quad(0\le j<b).
\]
Both lists are nondecreasing. In \(A\) the nonempty prefix slacks are \(H(i)-h\), which are nonnegative and end at zero. In \(B\) the slack of its first \(j\) entries is
\[
 H(k+j)-h+\max(0,j-b+h).
\]
For \(j<b\) this is nonnegative by minimality, and for \(j=b\) it is zero. In particular the first entries are nonnegative, including when a block is a singleton. Both lists satisfy Landau's conditions.

Choose the distinguished ballot in each smaller profile as ballot 1. In ballot 2 put the entire first block above the second, and in ballot 3 do the reverse. Respect all internal orders. In ballot 1 put the first \(b-h\) members of the second block above the first member of the first block, then place the remaining \(h\) members of the second block, then the rest of the first block. The two concatenated ballots split on all cross pairs, so every cross contest has margin one and ballot 1 decides it. Only the first member of the first block beats any opponent in the second, gaining exactly \(h\) wins. In the second block the last \(h\) gain \(k-1\) wins and all others gain \(k\). These additions restore the target exactly. The case \(h=0\) includes the usual direct sum at a tight cut.

The resulting first ballot need not list the scores in nondecreasing order. The proof does not give a closed induction on the weaker conjecture. The two concatenated ballots do give opposite orders of the two blocks. The executable construction is `verification/lift.py`.

**More general join.** One can replace this star of cross wins by any list of nonincreasing row lengths \(b\ge p_0\ge\cdots\ge p_{k-1}\ge0\) summing to \(H(k)\). Use \(A_i=d_i-p_i\) and \(B_j=d_{k+j}-k+\#\{i:p_i\ge b-j\}\). The same proof works whenever these lists have the required smaller profiles. Insert vertex \(i\) of the first block with exactly \(p_i\) opponents of the second below it. The order of the row lengths makes this a shuffle of the two distinguished ballots.

## Two levels of equal multiplicity

The stronger [two-level theorem](TWO-LEVELS.md) covers every multiplicity by a different method. We record a direct interval construction for this special case.

**Theorem.** For every \(r\ge1\), every Landau sequence of length \(2r\) with two distinct scores each occurring \(r\) times has a unit profile with the first ballot listing higher scores first.

**Proof.** The scores are \(a\) and \(2r-1-a\), with \((r-1)/2\le a\le r-1\) by the prefix bound at \(r\) and strict ordering. Write \(t=r-1-a\), so \(0\le t\le a\). The deviation word is
\[
 a,a-1,\ldots,1,0,-1,\ldots,-t,\quad
 t,t-1,\ldots,1,0,-1,\ldots,-a.
\]
Here an arm of length zero is empty. Give the first positive run a list of sinks of demands 1 through \(a\), using the first negative run and then the demands \(t+1\) through \(a\) of the last run. Give the second positive run the demands 1 through \(t\) of the last run. Thus each source precedes all sinks in its assigned list. For a list of length \(u\) join each source of supply \(p\) to the last \(p\) sinks. The sink of demand \(j\) has exactly \(j\) sources. Concatenate the two lists. The row intervals now have nondecreasing left and right endpoints in source order. The ballot construction above applies verbatim, since only the monotonicity of the endpoints is needed in the voting step. This also handles \(r=1\) with empty lists.

## Two extra alternatives from the stronger finite result

**Theorem.** If the binary X-ray assertion holds at every order through \(N\ge2\), then Conjecture 1 holds at every order through \(N+2\).

**Proof.** The previous lift handles \(m\le N+1\). Let \(m=N+2\), put \(a=d_0\) and \(b=m-1-d_{m-1}\), and note that both are at most \((m-1)/2\). If either is zero, a loser or winner can be adjoined to the \((m-1)\)-vertex solution by putting the singleton block on one side in two ballots and on the other side in the third. The smaller list is a Landau list by the tight cut. Hence assume \(a,b\ge 1\). Choose
\[
 h=H(k)=\min_{2\le i\le m-2} H(i).
\]

We will sometimes use a two-person block with any prescribed order in ballot 1. Its internal winner is free to be either member. Put that winner first in ballot 2 and reverse ballot 1 in ballot 3. Thus rows for two people can always be sorted by their required cross wins, independent of their internal winner. In the other block ballot 1 lists scores from smallest to largest, as supplied by the X-ray assertion.

**Case 1.** Suppose \(h\ge a+b\). Form a two-person block from the first and last candidates, with the last beating the first internally. Its cross wins are \(a\) and \(m-2-b\), respectively. Both lie between zero and \(r=m-2\). Sort these two rows in nonincreasing order of their lengths and use the shuffle described above. For the other \(r\) candidates the required internal scores are
\[
 B_j=d_{j+1}-2+\mathbf{1}_{j\ge r-a}+\mathbf{1}_{j\ge b},
 \qquad 0\le j<r.
\]
They are sorted. At length \(1\le s\le r\) their prefix slack is
\[
 H(s+1)-a-\min(s,b)+\max(0,s-r+a).
\]
For \(s<r\) this is at least \(h-a-b\ge0\), and at \(s=r\) it is zero since \(H(m-1)=b\). Thus the other block has the required profile by hypothesis.

**Case 2.** Suppose \(h<a+b\). In particular \(h\le a+b-1\le ab\). Use the first \(k\) candidates as the first block and the remaining \(m-k\) as the second.

First handle \(k=2<b\). Give the first two candidates internal scores 0 and 1, so that their cross wins are \(a\) and \(d_1-1\). Their sum is \(h\), and both lengths are in \([0,m-2]\) because \(a\ge1\) and \(d_1\le d_{m-1}\le m-2\). Use the two-person rule. The sum of the largest \(s\) column lengths is at most \(h\), and for \(s=1\) is at most \(2\le b\). By the prefix calculation below these bounds suffice for the second block. The case \(m-k=2<a\) is its dual.

In all other cases put \(w=\min(a,m-k)\) and \(v=\min(b,k)\). We claim \(h\le wv\). If neither minimum truncates its first argument this is the bound \(h\le ab\). At most one truncation can occur because \(a+b\le m-1\). If \(k<b\), then \(k\ge3\) and by minimality \(H(k-1)\ge H(k)\), whence \(d_{k-1}\le k-1\). It follows that
\[
 h\le H(2)=a+d_1-1\le a+k-2\le ak=wv .
\]
The other truncation follows by duality.

Place \(h\) cells in a rectangle of width \(w\) and height \(v\) by filling successive left-justified rows, then append empty rows to length \(k\). The row lengths \(p_i\) are nonincreasing, and so are the column lengths \(q_j=\#\{i:p_i>j\}\) for \(0\le j<m-k\). Both sums are \(h\). The maximum row length is at most \(a\) and the maximum column length at most \(b\).

For clarity, the internal candidates of the two blocks now have lists
\[
 A_i=d_i-p_i,\qquad B_j=d_{k+j}-k+q_{m-k-1-j}.
\]
Each is sorted. The first list has prefix slack \(H(t)-\sum_{i<t}p_i\) at length \(t\). This is nonnegative by the first-row bound at \(t=1\), and by the defining minimum for \(2\le t\le k\), with equality at \(k\). The second list has slack
\[
 H(m-s)-\sum_{j<s}q_j
\]
at prefix length \(m-k-s\), by summing its definition and using \(H(k)=h\). This is nonnegative by the first-column bound at \(s=1\) and by minimality for \(2\le s\le m-k\), with zero at \(s=0\). This calculation for the second list also covers the exceptional two-person case, whose first list is realized directly. Both blocks have size at most \(N\). The shuffle therefore constructs the required unit profile. This completes the proof.

The construction uses the stronger hypothesis solely on smaller blocks, and establishes the unrestricted ballot assertion at the two additional sizes. The routine `lift_two` checks the subproblem size bound and the labelled scores of the resulting ballots.

## Balancing every deviation magnitude separately

**Theorem.** For every integer \(q\ge1\), suppose that among the entries of each prefix of the deviation word the number of copies of \(+q\) is at least the number of copies of \(-q\), with equality at the end. Then a unit profile exists with the first ballot listing higher scores first and with the minimum number of wins over larger indices. There is no bound on either extreme deviation.

This includes every score sequence symmetric under duality for which all positive deviations occur before all negative deviations. In particular it includes self-dual lists having no gap between consecutive distinct scores, since then the deviations are nonincreasing.

**Proof.** Write the positive deviations in chronological order as \(p_0,\ldots,p_{r-1}\). If there are none the transitive profile suffices. Between successive positive positions the magnitude can fall by at most one. This follows directly at adjacent positive positions. If there is a nonpositive entry in between, the former positive run ends at one. Also \(p_{r-1}=1\). Thus \(p_i\le r-i\), and the half-open intervals
\[
 I_i=[i,i+p_i)
\]
on columns \(0,\ldots,r-1\) have both endpoints nondecreasing. Row \(i\) is the corresponding source. Write \(c_j\) for the number of intervals containing column \(j\).

For any \(q\ge1\), column \(j\) belongs to at least \(q\) intervals precisely when \(j\ge q-1\) and \(p_{j-q+1}\ge q\). This holds because the rows containing column \(j\) form a consecutive segment ending at row \(j\). Consequently the multisets of column heights and row lengths coincide. The same identity holds for any initial set of rows ending immediately before a negative deviation, ignoring any zeros, with the corresponding initial columns. Indeed the last positive magnitude before such a cut is one, so no row in the initial set reaches past the cut, and later rows start beyond its columns.

When a sink of demand \(q\) occurs, assign it to any unused column of height \(q\) among the columns of the sources already seen. Such a column exists by the prefix identity and the hypothesis. Every assigned incidence comes from an earlier source. At the end every column is used. The interval ballot construction in the first theorem gives the result. The implementation is `balanced_levels` in `verification/paths.py`.

**Limit of a possible extension.** Permuting the target scores before computing the deviations cannot always arrange even the final equalities for this method. Consider five copies of 3 and ten copies of 9. The total is 105, and Landau's inequalities hold by checking the ends of the two constant runs, since the slack is concave on each run. All target scores are congruent to 3 modulo 6. Thus a deviation at position \(i\) is congruent to \(3-i\) modulo 6, regardless of the ordering. In positions 0 through 14 the residue 1 occurs three times and the residue 5 occurs twice. Therefore deviation residues 2 and 4 have unequal counts, contradicting symmetry under negation. This obstruction only concerns the method. The sequence has an explicit unit profile from the stronger exact search.

## A sharp obstruction to a stronger construction

The first voter in this section ranks the alternatives in **decreasing** score order. Labels are in increasing score order, with a fixed choice among ties, so that voter 1 lists \(m-1,\ldots,0\). Call a victory by \(i\) over \(j>i\) an upset, including within a tie. Relabelling the tied candidates according to voter 1 loses no generality. This convention is different from the first ballot in the binary X-ray assertion.

**Proposition.** The 16-term sequence
\[
 D=(5,6,7,7,7,7,7,7,7,7,8,9,9,9,9,9)
\]
has an ordinary tournament realization with 25 upsets. Among unit profiles with voter 1 as above the minimum is 26. All lists of smaller positive size have a unit realization in this order attaining the elementary lower bound. The last statement and the exclusion of 25 use finite enumeration.

**Necessity of a diagram.** With \(w_i\) upset wins and \(l_i\) upset losses we have \(e_i=w_i-l_i\). If the elementary bound \(\sum_i\max(e_i,0)\) is attained, then \(w_i=\max(e_i,0)\) and \(l_i=\max(-e_i,0)\) individually. Hence upsets go only from positive to negative positions. In a unit profile voters 2 and 3 must agree precisely on the upsets, opposing voter 1 on each. In particular they list the sources in opposite orders, and the sinks in opposite orders.

List both rows (sources) and columns (sinks) in voter 2's order. Each source is above a suffix of the sinks in voter 2 and above a prefix in voter 3. Their intersection is the interval of its upset wins. As the source moves down the row list the suffix shrinks and the prefix grows. Thus both endpoints of these nonempty row intervals are nondecreasing. All columns are used. This necessity holds even if some zero deviations separate the sources and sinks.

For \(D\) all sources come first. The row lengths, up to permutation, are \((5,5,5,4,3,2,1)\). The required column heights up to permutation are \((1,2,2,2,3,4,5,6)\). Their common total is 25. An ordinary realization takes all games in voter 1's order except the pairs in `PLAIN` in `verification/obstruction.py`. The checker counts its wins directly.

**Exhaustion.** Work in eight columns numbered from zero. Start with previous half-open interval \([L,R)=[0,0)\). At each step choose any distinct remaining length \(p\) and remove one copy. If the next row is \([s,s+p)\), its possible starts satisfy
\[
 \max(L,R-p)\le s\le \min(R,8-p).
\]
The lower bound is exactly monotonicity of the two endpoints. The upper bound imposes the board boundary and excludes gaps that no future row could fill. At the end keep just those diagrams ending at 8. This recursion in `verification/obstruction.py` leaves 2,216 diagrams and 50 distinct sorted column lists. None matches the required one. For example, among the lists with maximum 6 and exactly one entry equal to 1, the only possibilities are
\[
 (1,2,2,3,3,3,5,6),\quad(1,2,2,3,3,4,4,6),\quad
 (1,2,3,3,3,3,4,6),\quad(1,2,2,2,3,3,6,6).
\]

**Upper bound.** The following ballots use candidate names 1 through 16 in the public checker format.

```text
16 15 14 13 12 11 10  9  8  7  6  5  4  3  2  1
 8  7  6 12  9  3  2 11  1 13  4 14  5 15 10 16
 5  4  1 10  2  3 16 15 14 13 11  6  9  7 12  8
```

The checker verifies every comparison, the labelled degrees and exactly 26 upsets. For orders 1 through 15, `verification/minimum.py` constructs and checks one interval certificate per sequence. Equal consecutive signs permit caching orders by the multiset of magnitudes within each run. Each certificate is translated back to its original labels and checked on those labels, so the positive results require no assumption of search completeness.

**Consequence.** The additive excess for this stronger problem is unbounded. Take \(r\) consecutive copies of \(D\), adding \(16j\) to the entries of copy \(j\) for \(0\le j<r\). Every between-copy cut is tight. The lower set already accounts for all its wins internally, so no cross upset is possible. Restriction therefore gives lower bounds \(25r\) and \(26r\), respectively. Concatenating the witnesses, with two ballots ranking higher copies first and the other ballot ordering the copies oppositely, realizes both bounds in their respective settings. This does not obstruct the original conjecture.

## Intervals of length three in one phase

**Theorem (using a finite certificate).** Suppose every positive deviation precedes every negative deviation, ignoring zeros. If \(\max e_i\le3\) or \(\min e_i\ge-3\), a unit profile exists with voter 1 ranking larger scores first and with the minimum number of upsets. Neither the order nor the magnitude on the other side is bounded. For instance, this covers every list with consecutive distinct score values and this one-sided bound.

By duality and the length-two theorem we may assume the positive maximum is 3. There are \(r,s,t\ge1\) sources of sizes 1, 2, 3 respectively. All sizes occur because a positive run must descend to zero by steps of size at most one. The sink demands \(Q\), arranged in decreasing order, contain every integer from 1 through their maximum. Their sum is \(r+2s+3t\). All source-sink incidences have the correct chronological direction by hypothesis. We need an ordering of \(Q\) and intervals with the given lengths producing those column heights, with left and right endpoints both nondecreasing. Independent diagrams may be placed consecutively. We give the reduction in detail because the finite certificate alone would not justify an unbounded assertion.

### Removing demands using short rows

Start with two nonnegative budgets \(a=r-1\) and \(b=2s-1\). Scan the decreasing demands from left to right with the following priorities.

1. If the next demand \(x\le a\), remove this column and spend \(x\) from \(a\).
2. Otherwise, if two demands remain and the next two sum to at most \(b\), remove the pair and spend its sum from \(b\).
3. Otherwise retain the next three demands as a group, or the remaining one or two as a tail if fewer than three remain. Continue after the retained group.

Single removed columns use only single rows. Every removed pair has equal heights or heights differing by one. Pack all such pairs by the double-row construction from the first theorem, joining exposed endpoints in pairs. This uses the integer part of half the paired demand in doubles, and one reserved single if the paired demand is odd. At **any stopping point**, the remaining counts of singles and doubles are consequently
\[
 R=a+(b\bmod 2),\qquad S=\lfloor b/2\rfloor+1.
\]
Their total weight is \(L=R+2S=a+b+2\). The triples have all been reserved. In particular at least one full group must be retained. Without one, the retained demands would be at most a tail of total 3, whereas they must sum to at least \(2+3t\).

### Bounding the last full group

Let \((x,y,z)\) be the last retained full group, with \(x\ge y\ge z\) and differences at most one. Write \(a_0,b_0\) for the budgets just before it, so \(a_0<x\) and \(b_0<x+y\). In what follows \(R,S,L\) use the **final** budgets unless indicated otherwise. If the retained tail has weight \(T\), the removed demands after the last group have weight at least \(\binom z2-T\), since 1 through \(z-1\) must occur. Hence
\[
 2\le L\le 2x+y-\binom z2+T\le 3z+8-\binom z2 .
\]
Here \(T\le3\), \(y\le z+1\) and \(x\le z+2\). In particular \(z\le8\), since the right side is negative from 9 onwards.

The finite function `suffixes` in `verification/triples.py` enumerates all continuations of a putative last group with these bounds. At a last value \(w\), the list may end if \(w=1\), or continue with \(w\) or \(w-1\) when positive. A single removal is forced if affordable. Otherwise the list may end in a single 1 or a second demand is chosen by the same step rule. An affordable pair is removed. An unaffordable pair must be the final two entries ending at 1, since another retained triple is forbidden. Each recursion spends a positive budget. The driver `terminal_tests` tries all \(1\le z\le8\), both possible steps to each of \(y,x\), and all admissible \(a_0,b_0\). The 6,719 terminal states give only
\[
 0\le R\le3,\qquad 1\le S\le6-R .
\]
Thus \(L\le12\).

### Normalization and the exceptional case

Subtract the minimum minus one from all three entries of each retained full group. In increasing order the normalized groups are
\[
 Z=(1,1,1),\quad L_1=(1,1,2),\quad L_2=(1,2,2),\quad J=(1,2,3).
\]
Leave the tail unchanged. Write \(W\) for the total normalized weight. Each subtraction removes a multiple of three, so \(W-L\) is a multiple of three. When a full group is kept consecutive in a diagram, a subtracted layer can be restored by a single length-three interval across that group. We explicitly check that all such intervals can be inserted together without violating endpoint monotonicity.

If \(W<L\), the last group alone has normalized weight \(x+y-2z+3\). Subtraction from the previous upper bound gives
\[
 L-W\le x+2z-3-\binom z2\le 3z-1-\binom z2\le5.
\]
If there were any earlier full group its weight of at least three would decrease the bound to two. Consequently there is exactly one full group and \(L-W=3\). Undo all removals starting at that group. The whole remaining problem is one of the enumerated suffixes, with \(a_0+(b_0\bmod2)\) singles, \(\lfloor b_0/2\rfloor+1\) doubles and the remaining weight divided by three in triples. For every such state with an integral positive number of triples the program builds and checks a diagram directly, in 33 cases. Earlier removals are packed separately, recomputing the parity for this shorter prefix.

### Finishing the normalized case

Suppose \(W\ge L\). The following five collections of groups each admit an independent diagram using only triples, with the layer restoration property:
\[
 (Z),\quad(J,J),\quad(L_1,L_2),\quad
 (L_1,L_1,L_1),\quad(L_2,L_2,L_2).
\]
The verifier constructs these five certificates. If none of these collections is present, at most one \(J\), at most two of a single type among \(L_1,L_2\), and a tail remain, of weight at most \(6+10+3=19\). Whenever the weight is at least 27, remove such a collection. Its weight is at most 15, so the remaining weight stays at least 12 and therefore at least \(L\). Congruence modulo three is preserved.

The final list weighs at most 26, so it has at most eight full groups. For every multiset of zero to eight normalized groups and each possible tail (empty, 1, 1 and 1, or 1 and 2), `template_tests` tries every short-row pair within the terminal bounds, retaining exactly the weights between \(L\) and 26 congruent to \(L\) modulo three. It constructs diagrams for all 3,511 cases. The count includes two cases having no full group, harmless extra tests.

The search processes columns, carrying counts of previously started rows still needing one or two columns. It stores a concrete witness at each successful step. Independently of this search logic, `check` compares the actual row lengths and column heights with the inputs, tests interval bounds and verifies endpoint monotonicity after adding one extra length-three interval at every full group. Repetition and deletion of these extra intervals preserve the ordering. Restoring all layers gives the original demands and necessarily the correct number of triples by total weight. Concatenate with the diagrams for the removed columns. This finishes the reduction and proves the theorem.

## The one-sided bound three with arbitrarily many phases

**Theorem (using finite certificates).** If \(\max e_i\le3\) or \(\min e_i\ge-3\), then a unit profile exists with the first ballot listing larger scores first. There is no condition on how many times the deviations change sign. The construction below need not minimize upsets.

**Proof.** By duality assume the positive maximum is at most 3. Use the same phases of negative deviations as in the length-two theorem. All available sources precede all sinks of the current phase. Each phase has a fresh supply of one, and there is a zero position immediately before its first negative, because a downward step has size at most one. Call this position \(z\). We will use at most one such helper per phase.

### Two refinements of the diagram construction

An *exposed* singleton is a length-one interval at the first or last column. A length-two interval at either end is exposed if there is no singleton at the outermost column of that end. This is precisely the condition needed here to extend that double by one new column on the outside without making the endpoints nonmonotone.

The length-three single-phase construction above with all of \(r,s,t\) positive can always expose a singleton. A single column removed in the scan has one. If the total of the removed pairs is odd, the unmatched unequal pair has one, at its larger endpoint. Otherwise, when no singles were used by the removals, the remaining diagram has a singleton. The finite certificates impose an exposed singleton on every final template or exceptional diagram having at least one: \(\texttt{exposed}\) and \(\texttt{terminal_tests}\) in `verification/triples.py`. Added layers keep the singleton exposed. Put the component exposing it at the outside and reflect the entire diagram if necessary. With only singles and doubles, the same property holds whenever a singleton is used. The leftmost double can be split first if a split is needed. A lone unmatched incidence instead gives a singleton at a component end.

A supply of three may be represented by one double interval and a singleton at one of its two columns. Use the actual source \(u\) on the double and the helper \(z\) on the singleton. In addition, have \(u\) beat \(z\). To implement this, first treat both as ordinary rows in the two interval ballots. If the left endpoints agree, put \(z\) last among identical singleton rows and \(u\) first among identical double rows in the sorted row order. They are consecutive in \(U\), with \(z\) first. Interchange them there. If the right endpoints agree, put \(u\) last among its identical rows and \(z\) first among its identical rows, and interchange them in \(V\) instead. They are consecutive there by monotonicity of the endpoints. In both cases the last two voters now agree on \(u\) above \(z\). The first voter prefers \(z\), since \(u<z\), and all other pair comparisons are undisturbed. The source gains three wins, and \(z\) gains one win and loses one. Separate such modifications in disjoint groups of columns do not interfere. All remaining zeros are isolated as before.

### The two additional local cases

For a decreasing list of positive demands containing every level through its maximum, we also need the following choices, with at most one helper. In each, the total row weight equals the total demand.

* Any number of triples and any number of singles, with an exposed ordinary singleton whenever there is one.
* Any number of triples and one exposed ordinary double.

Here “ordinary” excludes the two rows that represent a triple via the helper. In the first case, remove a column using singles whenever its height is at most the remaining single budget. Otherwise retain the next three, or the final tail of length one or two. In the second case retain all groups. If there is a retained tail in the first case, the remaining single budget is less than its first height and hence at most one. If the final retained group is a full triple \((x,y,z)\), its single budget on arrival is at most \(x-1\). All later demands are removed, costing at least \(\binom z2\), so the remaining single budget is at most \(z+1-\binom z2\le2\). If nothing is retained there are no remaining singles.

Normalize full groups as before and remove the five kinds of packets until no more apply. The remaining groups are at most two of either \(L_1\) or \(L_2\), at most one \(J\), and a tail. Normalization and removal preserve weight modulo three. Since the reserved short rows have total weight 0, 1 or 2, the residual weight is automatically sufficient. The function `special_tests` in `verification/phases.py` tries all these remainders for zero, one or two singles, and separately for one double. It checks all 54 combinations of the correct residue. For each, the witness either uses the prescribed rows directly or represents exactly one triple by the nested pair above. It verifies the nested locations, ordinary end row, and compatibility with adding a layer to every full group. Restoring those layers and appending the removed components proves both local cases. If the only ordinary singles were used for removed columns, put one such column at the end.

### Passing one incidence between phases

Besides whole sources, keep at most one pending unit of supply. It belongs to a row of length one or two at the right edge of an earlier diagram. That row still needs one more column to reach its actual length two or three. A later phase using an ordinary singleton can absorb this unit. Reflect its diagram so that the singleton is at its left edge, place the new diagram just after the open one, delete the singleton and extend the waiting row by one column in its place. Every column height is unchanged. The new endpoints are nondecreasing. In particular a waiting double was exposed, so no singleton began at its old outermost column. Phases that did not absorb the pending unit are separate diagrams and may be placed elsewhere. Every incidence of the extended row is still at a sink later than its source.

Let \(r,s,t\) be available counts of sizes 1, 2 and 3, including the pending unit in \(r\) if present. Always \(r\ge1\), and \(r\ge2\) if a unit is pending, by the fresh run of positive deviations. Let \(D\) denote the current total demand. Landau's prefix inequality after the phase gives \(D\le r+2s+3t\). When an ordinary singleton is used, use the pending unit first if there is one.

1. If \(D\le r+2s\), use \(\min(s,\lfloor D/2\rfloor)\) doubles and fill the rest with singles by the length-two construction. If no single is used, any waiting unit stays pending.
2. Otherwise set \(j=\lceil(D-r-2s)/3\rceil\), so \(1\le j\le t\), and set \(F=D-3j\). Then \(r+2s-2\le F\le r+2s\).
   * If \(F=-1\), then \(r=1,s=0\). Use \(j-1\) triples and the exposed double of the second additional case. Start a triple on that double, leaving one pending unit.
   * If \(F=0\), use only \(j\) triples. Keep any waiting unit pending.
   * If \(F>0\), set \(y=\min(s,\lfloor(F-1)/2\rfloor)\) and \(x=F-2y\). Use \(j\) triples, \(y\) doubles and \(x\ge1\) ordinary singles, with one of those singles exposed. If \(x\le r\) all are available. If \(x>r\), then necessarily \(r=1\), \(F=2s\), \(x=2\) and \(y=s-1\). Use the spare double source on the exposed singleton, leaving one pending unit.

Both operations that start a pending unit require \(r=1\), so no earlier unit can still be waiting. Reflect as necessary to start a waiting row at the right edge. All branches decrease the supply weight by exactly \(D\), counting unfinished rows by their remaining weight. Total equality leaves no source or pending incidence at the end. Use the two interval ballots, then perform the helper interchanges. All selected source-to-sink pairs and all source-to-helper pairs oppose the first ballot. Every other pair is split between the interval ballots. This proves the claimed scores and absence of unanimity.

The executable constructor is `verification/phases.py`. The finite checks in both `triples.py` and `phases.py` are part of this proof. The separate tests on complete profiles are regression checks.

## Short permutations of a regular ballot

This construction bounds deviations from the **mean score**, a different condition from bounding \(d_i-i\).

**Lemma.** On \(2h+1\) candidates start from zero-based ranks
\[
 A_i=i,\quad B_i=(i+h)\bmod(2h+1),\quad C_i=3h-i-B_i.
\]
These are permutations: the third lists the even ranks in descending order and then the odd ranks in descending order. They give a regular unit profile, as all row sums equal \(3h\), excluding strict domination. If \(i<j\) and \(j-i\le h\), ballots \(B,C\) disagree. Within either run of \(B\) this is immediate. Across the break, \(B_i>B_j\) and \(C_j-C_i=2h+1-2(j-i)>0\). Thus one may reorder the first ballot within any disjoint consecutive intervals of length at most \(h+1\). Each changed comparison is still split, and on an interval with local rank permutation \(p\) the new scores are \(h+p(i)-i\), using the local rank \(i\).

For \(2h\) candidates delete candidate \(h\) from this construction. It beat every candidate of smaller index and lost to every candidate of larger index by the short-distance property. The first \(h\) remaining positions, counted from the bottom, therefore have scores \(h\) and the last \(h\) have scores \(h-1\). Within either half the other two ballots disagree everywhere, so the first ballot can be permuted independently there.

**Consequences.** All of the following families have unit profiles. The code is `verification/rotations.py`.

* At odd order \(2h+1\), suppose every score is at most \(h+1\), or every score is at least \(h-1\). In the first case each negative shift \(-p\) from the mean is balanced by \(p\) copies of \(+1\), since the shifts sum to zero. Use the local permutation \((1,2,\ldots,p,0)\) on a block of length \(p+1\le h+1\), and singleton blocks for zeros. Reverse all ballots for the dual case.
* At even order \(2h\), suppose every score is at most \(h\), or every score is at least \(h-1\). In the first case at least \(h\) scores are \(h\), since the total deficit from \(h\) is \(h\). Leave the first half unchanged and use the preceding unit-step construction in the other half around \(h-1\). Duality gives the second case.
* At odd order suppose every score lies in \([h-2,h+2]\). For orders below 9 use the finite check. Otherwise cancel opposed shifts of size two in pairs of pairs using the four-position permutation \((2,3,0,1)\). If one opposed pair remains, use it with a zero via \((2,1,0)\), or with a pair of opposed unit shifts via \((2,0,3,1)\). If neither is available, there must be extra shifts of magnitude two in one direction, balanced by twice as many units in the other direction. Indeed a list consisting of only opposed pairs would have even length. Use \((2,0,4,1,3)\) for shifts \((2,-1,2,-2,-1)\), or reflect its positions and ranks for the opposite signs. The remaining shifts are covered by the unit-step construction or its reflection, with every block of length at most five.
* At odd order \(m=2h+1\), suppose the two distinct scores are \(h-p\) and \(h+q\), with \(p,q>0\), and \(p+q\) divides \(m\). The lower multiplicity is \(u=mq/(p+q)\). The prefix inequality at \(u\) gives \(2(h-p)\ge u-1\), hence \(p+q\le m/2\). In each block of length \(p+q\), rotation by \(q\) gives exactly \(p\) shifts of \(+q\) and \(q\) shifts of \(-p\).

**Growing intervals.** These elementary cases extend in a different direction. For integer \(B\ge1\), every target of length \(n\), total \(\binom n2\) and maximum distance \(B\) or less from the mean is attainable if \(n\ge700 B^4\), by [the two-ballot block exchanges](NEAR-MEAN.md). A [weighted construction](PACKETS.md) using the homogeneous arithmetic progression theorem gives \(n\ge C B^{7/2}\) for an absolute constant \(C\). Neither result needs Landau's prefix inequalities as additional hypotheses.

## Finite X-ray proof and reductions

For any partial sorted list whose first \(i\) entries sum to \(s\), the next entry must be at least the preceding entry and at least \(\binom{i+1}2-s\). For a list without a proper tight cut the latter bound increases by one at every proper prefix. The next entry is at most \(m-1\) and at most
\[
 \left\lfloor\frac{\binom m2-s}{m-i}\right\rfloor,
\]
since no subsequent entry is smaller. Iterating every integer between these bounds admits every feasible sorted list exactly once. At the final entry the two total-sum bounds coincide. These are the loops in `verification/exhaust.cpp`.

For each retained list set \(c_i=i+d_i\). Maintain the sets of unused row and column ranks and the unplaced labels \(i\). Try each free pair \((r,c_i-r)\) with both coordinates unused. A successful leaf assigns two permutations of the ranks, which supply ballots 2 and 3. Ballot 1 uses rank \(m-1-i\). Selecting the diagonal with the fewest options is only a search heuristic. Each positive witness is checked by computing the set of opponents placed below each candidate in each of the three ballots. The triple intersection is empty and the union consists of every other candidate. Membership in at least two of these three sets counts exactly the majority wins. The program checks the labelled count for each candidate and stops on any unresolved list.

The finite result also uses the following implications, which preserve the distinguished ballot.

* At a tight cut of length \(k\), the prefix and the suffix with \(k\) subtracted from every entry are smaller score sequences. Subtract the equality at \(k\) from the later prefix inequalities to see this. Concatenate their profiles with ballot 1 listing the prefix first and the other two listing the suffix first. Every cross pair is split and the suffix gets \(k\) extra wins. The full first ballot lists smaller scores first. Equivalently, concatenate the two permutation matrices on the diagonal.
* Reversing all ballots and relabelling \(i\) as \(m-1-i\) realizes \(d^*\) with the same distinguished order. This involution reverses the sequence of slacks. It preserves the property of having no proper tight cut.

Thus an increasing-order run through all orders, checking one member of each dual pair without a proper tight cut, proves the finite statement. Self-dual lists are checked individually. The counts from the run are in `verification/reduced.txt`. A separate dynamic program in `verification/receipts.py` counts all lists, lists without a proper tight cut, and self-dual lists without a proper tight cut. For self-duality only the first half is free, ending at most at the mean. The rest is forced and satisfies the reflected prefix constraints. These counts check coverage independently of the search. The fingerprints in the run log are for comparing runs. The proof uses the checked profiles and reductions.

## Classification at order 16 and a strict-cut family

At size 16 the lower-bound failures under the decreasing-score ballot restriction are exactly **six** lists. Up to duality their deviation words are
\[
 (5,5,5,4,3,2,1,0,-1,-2,\underbrace{-2,\ldots,-2}_{j},-3,-4,-5,-6,
 \underbrace{-2,\ldots,-2}_{2-j}),\qquad j=0,1,2.
\]
The same interval exclusion applies to all three because the row and column multisets are the same. In the 26-upset witness for \(D\), the only upset between two sinks is from position 9 to position 15 in zero-based notation. Move the two extra demand-two candidates to their new positions on the last two ballots and keep the first ballot in decreasing label order. Demand two at position 9 still precedes demand six and all sources still precede all sinks. Thus the same 26 agreements work. The ordinary 25-upset tournament relabels as well. Duality handles the other three. The run of `verification/minimum.py --through 16` verifies minimum-upset certificates for each of the other 1,799,653 lists at order 16. Inserting any number of extra zeros at the existing zero in \(D\) also preserves the two optima, by ignoring the added zeros in the two interval arguments and ranking them in opposite orders on the last two ballots. These padded examples have all proper prefix inequalities strict.

**Theorem.** Even for score lists with all proper prefix inequalities strict, the additive cost of requiring a unit profile with voter 1 in decreasing score order is unbounded. More precisely, for every \(r\ge1\) and \(p\ge0\), there is a list of size \(19r+2+p\) with ordinary minimum \(39r+1\) and restricted minimum \(40r+1\).

**Proof.** Use the positive tuples
\[
 P=(8,7,6,5,4,3,3,2,1),\qquad Q=(1,2,3,4,5,6,6,6,6).
\]
Each sums to 39. Let \(E\) consist of \(P\), one zero, and the termwise negatives of \(Q\), in that order. Form the deviation word
\[
  (1)\,E^r\,(0)^p\,(-1),
\]
where powers mean concatenation. Adding the zero-based indices gives the target scores. The word drops by at most one at each step. The proper slacks are positive, with slack exactly one immediately before and immediately after every copy of \(E\). Total slack is zero. In tournament language strictness also forces strong connectivity: otherwise the union of the bottom strongly connected components loses every external match and gives a tight cut.

**Witnesses.** In `verification/robust.py`, \(\texttt{PLAIN}\) and \(\texttt{VOTES}\) give the 39-upset ordinary tournament and the 40-upset unit profile on the block \(E\). Use the transitive order between blocks with just the very first candidate beating the very last against that order. For the unit witness, treat the two outside candidates as adjacent singletons in the last two ballots. Put them first in ballot 2 and last in ballot 3, in both cases ranking the first candidate above the last. List the interior blocks, including the padding singletons, in opposite block orders on these two ballots, using their given internal ballots. The prescribed first ballot then decides every cross comparison except the one upset. This gives both upper bounds. The ordinary count meets the elementary lower bound.

**Two diagram exclusions.** The recursion for interval diagrams above applies to arbitrary row lengths and board width. The following finite checks use the same half-open endpoint bounds with 8 replaced by the indicated column count.

| Row lengths | Column heights | Diagrams | Distinct height lists | Matches |
| --- | --- | ---: | ---: | ---: |
| \(P\) | \(Q\) | 2,304 | 85 | 0 |
| \(P\) plus one 1 | \(Q\) plus one 1 | 28,440 | 277 | 0 |

An independent search in `verification/robust.py` opens columns with their prescribed heights when each row starts. Columns still in use must continue, and new columns have prescribed ending rows at least as late as those already present. Branching over remaining row lengths and choices of new column heights gives the same exclusions.

**Lower bound.** For any cut after the first \(k\) candidates, exactly \(H(k)\) upsets cross it: the internal games account for \(\binom{k}{2}\) of the prefix sum. Thus each designated block is crossed at its two boundaries by exactly one upset per boundary. Call a vertex clean if it does not both win and lose upsets. If every vertex of a block were clean, the only possible internal upsets would go from its positive positions to its negative ones, with its zero isolated.

If one edge crosses both boundaries, it skips the block entirely. The block must then have an interval diagram with margins \(P,Q\), excluded above. Otherwise one edge comes from outside to a sink in the block and another goes from a source in the block to the outside. Restrict attention to the block and these two outside endpoints. No further upset between an outside endpoint and the block, or between the two outside endpoints, is possible by the boundary counts. The added earlier vertex is a source with one win and the later vertex a sink with one loss in this restriction. All upsets therefore form an interval diagram with the second pair of margins, also excluded. The argument uses only the restriction of the ballots and does not assume the outside endpoints are clean in the full profile.

Each block must consequently contain a vertex with at least one upset win and one upset loss. The total excess above the ordinary lower bound is exactly \(\sum_i\min(w_i,l_i)\), since \(e_i=w_i-l_i\). The disjoint blocks contribute at least \(r\) to this sum, giving the asserted lower bound.

## Putting any designated candidate last

The following construction helps extend the finite range. A split of an increasing list at \(k\) is *opposed* if two of its ballots order the first \(k\) as a block above, respectively below, the rest. The order inside the blocks is free.

**Small table.** All splits of every sorted Landau list through size twelve are opposed in some unit profile. The function `opposed` in `verification/marked.py` exhibits such profiles for all 228,225 nontrivial splits and verifies the labelled scores and both block orders directly. This small table uses an exact witness check. The heuristic order of trying diagrams and the search limit for individual fixed orders do not enter the proof. Only successful, verified profiles count.

**Lemma.** Assume the binary X-ray assertion holds through order \(N\), and the opposed-split property through order \(b\). In every score sequence of order \(m+1\) with \(m\le N\) and \(m<3(b+1)\), any designated candidate can be placed last in one ballot of a unit profile. It can also be placed first in some profile, by duality.

**Proof.** Denote the designated candidate by \(y\) and sort the prescribed scores of its opponents as \(s_0,\ldots,s_{m-1}\), without yet deducting wins over \(y\). Define
\[
 G(i)=\sum_{j<i}s_j-\binom i2,\qquad t=G(m)=m-d_y.
\]
Here \(G(i)\ge0\), as the sum of any \(i\) scores is at least the minimum prefix sum of that length. Also \(G(i)\ge t-(m-i)\). Indeed, in a realizing tournament on the full vertex set, any \(m-i\) opponents together have at most \(\binom{m-i}2+(m-i)(i+1)\) wins. Subtract this from the opponents' prescribed total. This uses only the ordinary Landau theorem.

Choose which opponents beat \(y\) by their cumulative counts
\[
 l(0)=0,\qquad l(i)=\min\bigl(l(i-1)+1,\min_{i\le j\le m}G(j)\bigr).
\]
The suffix minima are nondecreasing. Thus each increment is zero or one and \(l(i)\le G(i)\). Induction gives \(l(i)\ge t-(m-i)\), hence \(l(m)=t\). Let opponent \(i-1\) beat \(y\) if the increment to \(l(i)\) is one.

Cut at every equality \(l(i)=G(i)\), including both ends. In each piece the opponents beating \(y\) form an initial segment. Indeed, at the first zero increment the suffix minimum is reached as a budget and remains binding until an equality position. More explicitly, if that minimum is attained at \(j\ge i\), then \(l(i)=\cdots=l(j)=G(j)\). No increase can resume before the next cut.

On a piece occupying positions \([u,v)\), subtract \(u\) from each prescribed score and subtract one more from its initial segment of winners against \(y\). The result is sorted, and its prefix slack of length \(w\) is \(G(u+w)-l(u+w)\). This is nonnegative and vanishes at the end. Thus every piece is a smaller Landau list.

Construct three ballots on the opponents. Call them \(U,V,W\). In \(U\), put the pieces in decreasing order of their original positions, so later pieces beat earlier ones when the other two ballots split. Choose the two largest pieces (or the only piece) as exceptions \(E,F\). Every other piece has size at most \(b\), since otherwise three pieces have total size at least \(3(b+1)\). In each ordinary piece arrange \(V\) with its winners over \(y\) first, and \(W\) with the opposite split, using the small table. View these two portions as separate blocks for interleaving. Within \(E\) use the X-ray assertion so \(V\) ranks the winners first. In \(F\) do this with \(W\). Each is possible since the winners form a prefix of the internal sorted list. Use the remaining ballot inside each piece for \(U\).

In \(V\), list the winning portions of the ordinary pieces, then all of \(E\), then the losing portions of the ordinary pieces, then all of \(F\). In \(W\), use the exact reverse order of these blocks, keeping the chosen internal orders. This preserves the three internal profiles, and different pieces split on \(V,W\), as required. Omit \(F\) if it does not exist.

Finally place \(y\) last in \(U\), just after the winning prefix of \(E\) in \(V\), and just after the winning prefix of \(F\) in \(W\), at the very top of \(W\) if \(F\) is absent. Each intended winner lies above \(y\) in exactly one of \(V,W\), and every other opponent lies below it in both. This realizes all scores and the marked last place. The code checks this also for non-sorted input labels.

**Opposite places for the same candidate.** Under the same assumptions, if \(m<2(b+1)\), one can simultaneously put the designated candidate last on one ballot and first on another. Take only the largest piece as exceptional. Every other piece has size at most \(b\). In the construction above \(F\) is then absent, so the third ballot starts with the designated candidate. This gives both places in a single profile. The function `marked_ends` relabels the ballots so that the first two put the designated candidate first and last, respectively.

## Finite extension using the two ends of the list

Assume the binary X-ray assertion through \(N\), and Conjecture 1 at all smaller sizes than \(n=N+r\). The procedures accept \(r=3,4,5,6\). In the main splits both blocks have size at most \(N\). The earlier split below uses the marking lemma on a block of size \(N+1\). The procedures only discard a class of lists after finding a sufficient construction for the whole class. A failed search for a particular construction never rules out a list.

A proper tight prefix reduces the problem to two smaller lists as before. If \(d_0=1\) and \(d_{n-1}=n-2\), and all proper slacks are positive, delete the two end candidates and subtract one from each remaining score. Prefix slack of length \(i\) in the result is \(H(i+1)-1\), nonnegative and zero at its end. Have the first candidate beat the last, the last beat the middle block, and that block beat the first. Use the three cyclic shifts of this three-block order, with the smaller profile inside the block. This realizes the list.

In all other cases assume strict proper inequalities and put
\[
 d^*_i=n-1-d_{n-1-i},\quad A=d[0:r-1],\quad B=d^*[0:r-1],
 \qquad h=H(k)=\min_{r\le u\le n-r} H(u).
\]
Here the slice omits its upper endpoint. The slack of the dual list is \(H^*(i)=H(n-i)\). Use \(H_A,H_B\) for the corresponding slacks on the short initial segments, including zero at length zero.

### Removing a mixture of low and high scores

Take \(x\) low and \(y\) high candidates with \(x,y\ge1\) and \(x+y=r\). Enumerate labelled internal score words \(w\) for those \(r\) candidates in their original order. Through size five every permutation of every Landau list can be realized in top-to-bottom order on the first ballot. At size six this fails. The routine **orders** keeps a score list only when it has constructed and verified witnesses for **all** its orderings. At six it retains 1,492 labelled words. Unretained lists never justify a reduction.

Let \(M=n-r\). The required cross wins of low candidates and cross losses of high candidates, the latter indexed from the top of the score list downwards, are
\[
 p_i=A_i-w_i\quad(0\le i<x),\qquad
 q_j=B_j-(r-1-w_{r-1-j})\quad(0\le j<y).
\]
Try only choices for which all these numbers lie in \([0,M]\). Sort the outer block on the first ballot by nonincreasing cross wins, using the numbers \(p_i\) and \(M-q_j\). Within it the associated ordering of \(w\) is available by the small check. Use the two opposite block orders in the other ballots, so the first ballot decides cross pairs. Give each outer candidate wins against the prescribed number of **last** middle candidates. This is possible by shuffling, since the row lengths are nonincreasing.

The middle internal scores are sorted because each original score has \(r\) subtracted and the number of outer rows beating this middle candidate added. The added numbers are nondecreasing. At length \(s\) the middle slack is precisely
\[
 H(x+s)-H_A(x)-\sum_{j<y}\min(q_j,s)
       +\sum_{i<x}\max(0,p_i-M+s).
\]
Indeed each high candidate contributes \(\max(0,s-q_j)\) losses to the prefix. The total is correct since the internal scores of the outer block sum to \(\binom r2\). Equivalently, \(H_A(x)+\sum q_j=H_B(y)+\sum p_i\). For the central cuts it suffices to have
\[
 h\ \ge\ H_A(x)+\sum q_j.
\]
At the two ends the following additional inequalities suffice, by the formula and its dual. A prefix of the dual internal list tests the complementary length of the original internal list, since the total is correct.
\[
 \begin{split}
 H_A(x+t)-H_A(x)&\ge\sum_{j<y}\min(q_j,t) \qquad (1\le t<y),\\
 H_B(y+t)-H_B(y)&\ge\sum_{i<x}\min(p_i,t) \qquad (1\le t<x).
 \end{split}
\]
The middle list then has an X-ray profile with its first ballot in the required order. The routine **height** finds the lowest sufficient threshold among the choices passing the end tests. A remaining central minimum is strictly smaller than that threshold. The default \(n^2\) is above every possible slack. The code uses bit sets over the small internal score words to accelerate these tests. A winning word is then checked by recomputing all \(p_i,q_j\), both sums and both families of end inequalities directly.

### A second choice of mixed split

The same argument permits any \(1\le x,y<r\) with \(w=x+y\ge r\), using \(M=n-w\). In this version the tests on the displayed two lines run to \(r-1-x\) and \(r-1-y\), respectively. They check all cuts outside the central range. For a chosen \(z\le h\) try row lengths with
\[
                   \sum_i p_i=z-H_B(y),\qquad \sum_j q_j=z-H_A(x).
\]
The actual outer scores are \(A_i-p_i\) for low members and \(w-1-B_j+q_j\) for high members. Sort by decreasing cross wins \(p_i,M-q_j\). The procedure **second_mix** accepts only if it constructs and checks a full profile with these internal scores in this specific ballot order, and verifies both totals, the allowable ranges, and the two families of inequalities. All other tests are only choices of what to try. The middle profile uses the X-ray assertion at order \(M\le N\).

### Splitting at a central minimum

Write \(m=n-k\). Several tests work for the whole class with fixed \(A,B,k,h\).

* **Diagram.** Take a Ferrers diagram in the \(k\) by \(m\) rectangle of area at least \(h\) whose row lengths \(p_i\) and column lengths \(q_j\), in nonincreasing order, obey
\[
 \sum_{i<t}p_i\le H_A(t),\qquad \sum_{j<t}q_j\le H_B(t)
 \qquad(1\le t<r).
\]
Delete corner cells to reach exactly \(h\) without increasing any prefix. The same calculation as in the two-extra-alternative theorem gives sorted Landau lists on both sides. For lengths at least \(r\) up to the split the relevant slacks are at least \(h\). The routine **shape** tries diagrams in both orientations and checks these inequalities directly.
* **Marked candidate.** Suppose \(h\le m\) and \(H_B(t)\ge\min(t,h)\) for \(1\le t<r\). Give all \(h\) cross wins of the left block to its highest-score member, whose original score is \(D=d_{k-1}\). The right block is feasible by the column calculation with \(h\) columns of height one. For the left, subtract \(h\) from \(D\) alone. There is no sortedness assumption on the resulting labelled list. Subsets omitting this member already meet the Landau bound. The least sum for a subset containing this member and \(j\) others is \(D-h+\binom j2+H(j)\). Thus it suffices that
\[
 D\ge h+\max_{0\le j<r}\{j-H_A(j)\}.
\]
Indeed for \(r\le j<k\), comparison with the average of entries \(j,\ldots,k-1\) gives
\[
 D\ge \frac{j+k-1}{2}+\frac{h-H(j)}{k-j}\ge j+h-H(j),
\]
using \(H(j)\ge h\). The internal total is correct. The designation lemma puts this member first in the deciding ballot, so the cross wins can be inserted as a single row. The largest piece requiring the opposed table has size at most \(\lfloor(N-1)/3\rfloor\), since the marked block has at most \(N\) members. The routine **starcap** gives an upper bound on the final entry of any block escaping this test. The dual test applies too.

### Including a transitive block among the donors

A strengthening of the single-row test permits a large cross area or a recipient block with small end slacks. It is also a way to avoid many direct searches.

Choose any subset \(I\) of the \(r-1\) known left candidates and let \(x=|I|\). Give these candidates internal transitive ranks \(w_i\), a permutation of \(0,\ldots,x-1\). They lose to every other candidate **inside the left block**. Their cross wins are therefore \(p_i=d_i-w_i\). Put \(P=\sum_{i\in I}p_i\) and assign \(q=h-P\) cross wins to the last candidate \(z\) of the left block. Everyone else on that side gets zero cross wins. Require \(0\le p_i,q\le m\). The right-hand column test is
\[
  \min(t,q)+\sum_{i\in I}\min(t,p_i)\le H_B(t)
  \qquad(1\le t<r).
\]
The remaining right constraints follow by minimality of \(h\) as before.

Delete the \(x\) chosen candidates from the left block and subtract \(x\) from all its remaining scores, then subtract \(q\) further from the score of \(z\). This gives the correct total \(\binom{k-x}{2}\), since \(P=\sum_{i\in I} d_i-\binom x2\). Let \(G(j)\) be the prefix slack for the \(j\) smallest of the opponents of \(z\) left after this operation. For \(j\le r-1-x\) it is known from the heads. For \(t=j+x\ge r\) all the deleted candidates are among the first \(t\), and
\[
 G(j)=H(t)-P\ge h-P=q\ge0.
\]
To meet all Landau inequalities it is sufficient to check
\[
 \min_{0\le j\le r-1-x}G(j)\ge0,\qquad
 D\ge x+q+\max_{0\le j\le r-1-x}(j-G(j)).
\]
Indeed the remaining subsets containing \(z\) require \(D\ge t+h-H(t)\) with \(r\le t<k\), already proved by the same average argument. All comparisons involving \(D\) are on labelled subsets and allow the subtraction to change the score order.

If \(x=0\) the original marked-candidate test applies. Otherwise construct a profile on the remaining left candidates with \(z\) first and last on its first and second ballots. This uses the opposite-places lemma on at most \(N-2\) opponents, so an opposed table through \(\lfloor(N-2)/2\rfloor\) suffices. In the first ballot replace the initial \(z\) by the members of \(I\) together with \(z\), ordered by decreasing cross wins. Replace the final \(z\) of the second ballot by exactly the reverse of these entries. Append the members of \(I\) to the third ballot in decreasing order of \(w_i\). Within the inserted set the first two ballots split, so the third decides and \(z\) beats all of \(I\). Each other remaining left candidate is above every member of \(I\) in ballots 2 and 3. Thus exactly the desired internal tournaments and margins hold. The first ballot now orders all left candidates by decreasing cross wins, allowing the usual shuffle with the right block. The test works in either orientation.

### Cutting one position earlier

Use a small block of length \(t=r-1\) at one end, a large block of length \(m=n-t=N+1\) at the other, and write \(s=H(t)\). This alternative requires \(s\le\min(t,h)\). Give exactly one cross win to each of the \(s\) highest original scores in the small block. Check an actual profile with these victories deducted, in which the first ballot puts those \(s\) members on top. The routine `one_recipient` verifies the more specific order of reversed original scores.

All \(s\) victories are against just one member of the large block. In reversed and complemented order on the large side, this member has the largest score \(D\) and must have \(s\) deducted, just as in the marked-candidate test. It is enough that
\[
 D\ge s+\max_{0\le j<r}(j-H_B(j)).
\]
For \(r\le j<m\) all the relevant slacks are at least \(h\ge s\), so the average argument applies. The lower bound on \(D\) may be checked using the mean of the large block's unspecified entries. The marking lemma puts this member first in the dual ballot, hence last in the actual deciding ballot. It needs X-rays on at most \(N\) opponents, and opposed splits through \(\lfloor N/3\rfloor\). The shuffle with row lengths \(1,\ldots,1,0,\ldots,0\) gives the result. Either end can be used as the small block.

### A check with the shorter side fully specified

There is a further test once the entire shorter prefix \(D'\) of length \(K=\min(k,m)\) is known, after dualizing if necessary. Denote the other length by \(M'=n-K\) and its known dual head by \(Y\). It suffices to find nonincreasing row lengths \(p\) summing to \(h\), each at most \(M'\), satisfying
\[
 \sum_i\min(p_i,t)\le H_Y(t)\qquad (1\le t<r),
\]
and an actual internal profile on the short side in which its first ballot has the corresponding original scores minus \(p_i\) in that order. The column inequalities and the central minimum allow an X-ray solution on the long side regardless of its unknown entries. The routine **covered** tries ordering the short side by reversed original scores and verifies any successful internal profile directly. For \(K\le5\) it also tries all assignments of internal scores, sorting the rows by cross wins. Every required reordering is among the verified small words.

### Enlarging the outer group after seeing the shorter side

This is an additional sufficient test using the option `--wider`. Work after any dualization, so that \(D\) is the fully specified shorter end of length \(K\), \(Y\) the known \(r-1\) entries of the reflected other end, and \(h=H(K)\) the central minimum. Take **all** of \(D\) together with \(y\) candidates from the top of the original score list, \(0\le y\le r-1\). Every one of these \(y\) candidates will beat all \(M=n-K-y\) remaining candidates. Require row lengths \(p_i\in[0,M]\) for the \(K\) low candidates to satisfy
\[
  \sum_i p_i=h-H_Y(y),\qquad
  \sum_i\min(p_i,t)\le H_Y(y+t)-H_Y(y)
                 \quad(1\le t\le r-1-y).
\]
The complete outer group's specified internal scores are \(K+y-1-Y_j\) on the high members and \(D_i-p_i\) on the low members. Put the high members first on its deciding ballot, followed by the others in decreasing order of \(p_i\). Unlike the initial mixed test, a single specific ordering is enough. An explicit verified profile for that word is required.

The middle internal scores, in increasing order for \(0\le j<M\), are
\[
            d_{K+j}-K+\#\{i:p_i\ge M-j\}.
\]
In fact the high outer members beat the whole middle. This list has slack at length \(s\)
\[
      H(K+s)-h+\sum_i\max(0,p_i-M+s).
\]
At \(s=M\) this vanishes by the total row length. For \(K+s\le n-r\) it is nonnegative by the central minimum, since \(K\ge r\). At the other lengths put \(t=M-s\). The slack becomes \(H_Y(y+t)-H_Y(y)-\sum_i\min(p_i,t)\), nonnegative by the head test. Hence the middle has a binary X-ray profile by the smaller-order premise. Shuffling that ballot with the verified outer order gives the full profile. Crucially, a large outer group here has an **actual certificate**. No all-order or all-orderings hypothesis on that group is used.

The code tries to distribute either the internal degrees or the cross counts as evenly as possible under the individual box constraints. This is only a way of finding candidate rows. The function **accept** recomputes the test from scratch for the proposed rows and verifies the entire outer profile. No optimality claim about the two ways of choosing rows is needed.

### Exhaustiveness of the residual enumeration

The generator in `verification/finite.py` uses the following bounds.

1. Enumerate both heads recursively in sorted order. After \(i\) entries with slack \(t\), a next score \(z\) must give \(t+z-i\ge1\) and must be at most the mean of the remaining entries, \((\binom n2-\binom i2-t)/(n-i)\). Take \(A\le B\) lexicographically by duality. Reject heads crossing in value, and reject a pair if even the least possible sum obtained by filling all unassigned entries with the last known lower score is too large, in either orientation.
2. Consider all \(r\le k\le n-r\). Since the mean of the first \(k\) scores is at most the full mean, \(h\le k(n-k)/2\). If \(k>r\) then \(d_{k-1}\le k-1\) by \(H(k-1)\ge h\), so the lower head ends below \(k\). Likewise use the other end when \(n-k>r\). By monotonicity,
\[
 h\ge H_A(r-1)+(k-r+1)A_{r-2}+\binom{r-1}2-\binom k2
\]
and the dual bound holds. Use these lower bounds, positivity and the upper bound from the mixed split. Ties among minima can only duplicate work. If \(k>r\), there is also an upper bound
\[
 h\le H_A(r-1)+\lfloor(k-r+1)/2\rfloor .
\]
Indeed, put \(z=k-r+1\). The first of the \(z\) unspecified entries must be at least \(r-1+h-H_A(r-1)\) since \(H(r)\ge h\). It cannot exceed their mean
\[
 \mu_A=(k+r-2)/2+(h-H_A(r-1))/z .
\]
Combining these inequalities and using \(z>1\) proves the bound. Apply the same test to the dual end. The mean formula still holds when \(k=r\). If its ceiling and that of the other side sum to at least \(n\), then the two sides would cross in value. Otherwise the ceiling is a lower bound for the last entry on each side. Compare that lower bound with the marked tests, then use the diagram and earlier-cut tests. A diagram covers every smaller area for the same heads and cut, by corner deletion.
3. On either side enumerate all extensions of the head to the split, again using the dual at the upper end. If the required block length is \(s\), the current length is \(i\) and the current slack is \(t\), require sortedness, the marked bound when applicable, and
\[
 i+h-t\ \le z\le\
 \left\lfloor\frac{\binom s2-\binom i2+h-t}{s-i}\right\rfloor.
\]
The lower bound enforces slack at least \(h\) at the next central cut. The upper bound is the remaining mean. Keep precisely the extensions with final slack \(h\).
4. Remove any shorter prefix justified by the direct internal-profile test or, when enabled, by the enlarged outer group. Pair all remaining prefixes with all compatible extensions from the other end. Reverse and complement the upper side and check that the concatenation is sorted at the join. The two slacks of value \(h\) ensure the full sum is correct. Every remaining list must now receive a directly checked witness.

This proves that successful verification of the residual stream suffices, inductively in \(n\). The byte stream has no header, with exactly \(n\) one-byte scores per record. The batch build of `exhaust.cpp` verifies each Landau list, constructs its ballots and checks every majority comparison. It rejects a truncated stream or a record-count mismatch. Stream counts need not count distinct lists.

### Checking residual classes without expanding small slacks

At width six, `verification/coverage.py` partitions the lower heads into consecutive disjoint ranges of 50. For each unresolved prefix \(D\) of size \(K\), it records \(D,Y,h,c\) where \(Y\) is the reflected head of size \(r-1\) and \(c\) is the marked cap on the final degree of that side. The other side has size \(s=n-K\) and final degree bounded by \(\min(c,n-1-D_{K-1})\) for sortedness. Step 3 above gives the exact remaining transitions.

The global maximum prefix slack is the larger of the two maxima on the two sides, since the slack at a complementary cut is unchanged by duality. Thus a dynamic program can count both the total and the number exceeding 36 by adding a single bit recording whether that level has been exceeded. The program `verification/residuals.py` implements this count, independently traverses the actual prefixes for each class with a positive high-slack count and checks agreement for that class. All records of maximum slack at most 36 are proved by [the finite-state theorem](SLACK.md). All others are exported and verified by the batch checker using 64-bit masks. The two SHA-256 values for the class stream, on writing and reading it, must match. Counting alone does not certify high-slack records.

## A different obstruction, with no preferred order imposed

One tempting way to settle the question would be to partition the candidates into transitive classes and put **all** comparisons between different classes in a single linear order. This means that each induced tournament is transitive and that the digraph consisting of the edges between different classes is acyclic. For two classes this is an [acyclic dicolouring](https://arxiv.org/abs/2511.20246). For more classes the requirement of one joint order on all cross edges is stronger than acyclicity for each pair of classes.

**Why this would suffice.** Use the cross order as the first ballot. List the classes as blocks in opposite orders on ballots 2 and 3. Inside each class use its transitive order in ballot 2 and the reverse of ballot 1 in ballot 3. Every comparison is split. This construction allows an arbitrary cross order and arbitrary transitive internal orders. The classical [2-partition-transitive theorem](https://www.sciencedirect.com/science/article/pii/S0095895697918062) provides two transitive classes in some realization of every score list. It does not impose acyclicity of the cross edges.

**Sharp small cases.** Every list through size 14 can be realized using two such classes, allowing an empty class. At size 15, three copies of 3 and twelve of 8 require three classes. So do five copies of 3 and ten of 9. These conclusions use finite verification. In fact all 114 two-level lists through size 20 can be obtained with at most three classes.

**Exact test.** Read the cross order from worst to best, with positions from zero. For a class of size \(s\), use \(j\) for the occurrence index within that class, \(t\) for the number of already encountered candidates outside the class, and \(r\) for the internal outdegree. Then
\[
 \text{position}=t+j,\qquad \text{score}=t+r.
\]
The internal outdegrees of a transitive class are \(0,\ldots,s-1\) in some order. For a two-level target \(a<b\), a proposed class is completely specified, up to tie choices, by \(s\) and a subset \(L\) of those internal ranks that get score \(a\). Its foreign counts are
\[
 t_r=\begin{cases}a-r&r\in L,\\b-r&r\notin L.\end{cases}
\]
Reject any count outside \([0,n-s]\). Sort the counts as \(v_0\le\cdots\le v_{s-1}\). The class has to occupy precisely the positions \(v_j+j\). Conversely, disjoint classes of this form covering the positions and using exactly the prescribed number of low scores give the desired orders. Indeed each position then has exactly its specified number of earlier foreign candidates.

Enumerate \(1\le s\le b+1\) and every \(L\) of size at most the total low multiplicity. Recursively cover the greatest remaining position with any allowed class disjoint from all earlier choices. This loses no cover. In the two size-15 examples just stated the numbers of allowed classes are 84 and 77. The numbers of disjoint partial coverings at depths 0, 1, 2 of this recursion are respectively \((1,14,5)\) and \((1,16,26)\). None is complete. There are direct witnesses with three classes. For smaller sizes, the positive search assigns still-unused internal ranks as the cross order is built and checks the resulting ballots for all 228,600 lists. All these computations are in `verification/chains.py`.

**Theorem.** For every \(u\ge3\), the strict Landau list
\[
 n=6u+3,\qquad a=u+1\ \text{three times},\qquad
 b=3u+2\ \text{a further }6u\text{ times}
\]
admits a unit profile but cannot be realized by this construction with **any** number of transitive classes.

**Proof.** The mean is \(3u+1\). The three negative shifts from the mean equal \(-2u\), balanced by \(6u\) shifts of \(+1\). The short-permutation lemma gives an explicit unit profile. The proper slacks are strict, as can also be seen from concavity within the two constant runs and slack \(3u\) at their junction.

For \(u=3,4\) the exact test above gives 200 and 412 possible classes respectively. The recursion visits \((1,25,5)\) and \((1,41,5)\) partial covers at successive depths, with no further step possible. Neither instance has a complete cover.

Now take \(u\ge5\). A class has size at most \(b+1=3u+3\). All candidates with low score occur in cross positions at most \(2u+5\). To see this, their foreign counts are at most \(a\). A high candidate preceding such a candidate in its own class must therefore have internal rank at least \(b-a=2u+1\). There are at most \(u+2\) such ranks, and at most two other low candidates, so its occurrence index is at most \(u+4\).

Consecutive high candidates in a given class have distinct foreign counts, and their positions must differ by at least two. The last two positions \(n-1,n-2\) must consequently lie in different classes. Denote these by \(A,B\), respectively. Since a class of size \(s\) ends by position \(b+s-1\), their sizes are
\[
 |A|=3u+1+i,\qquad |B|=3u+j,\qquad i,j\ge0,\quad i+j\le2 .
\]
There are only \(2-i-j\) other candidates. Any other class ends by position \(b+1=3u+3\).

The last members of \(A,B\) have internal ranks \(i,j\), respectively, by their positions and scores. Any smaller rank in the same class must receive a low score, since as a high score it would have a foreign count greater than the last one's. Thus \(i+j\) low scores are forced. A total of three is required, so at least one of \(A,B\) must also have a low score at an internal rank greater than its last member's rank.

In such a class let \(d\) denote the rank of the last member, \(v\) its position, and \(k>d\) the least additional rank with a low score. Necessarily \(k\le a\). High ranks \(d,d+1,\ldots,k-1\) are the final members in reverse occurrence order. Their foreign counts decrease by one as the rank increases and are at least \(b-k+1\ge 2u+2>a\). Thus the member of rank \(k-1\) is at position
\[
 t=v-2(k-1-d).
\]
The preceding member of this class, if any, has a foreign count at least two smaller, because rank \(k\) is low. It follows that neither \(t-1\) nor \(t-2\) belongs to this class. But
\[
 t-2\ge n-2-2a=4u-1>\max(3u+3,2u+5).
\]
Both positions must be high candidates in the other large class. This contradicts the separation of high candidates of a single class. The obstruction follows.

This shows that adding arbitrarily many transitive classes cannot make the common cross-order construction universal. The rotation giving these same scores is a positive witness for the original question.

## A limit on eliminating candidates in score order

Suppose the candidates are processed from smallest score to largest. Require each to receive the lowest remaining rank in one ballot and the highest remaining rank in another. This condition suffices to split every comparison, since the earlier candidate of each pair gets opposite preferences on those ballots. The identity for the three rank sums forces the rank on the third ballot. It is necessary to allow arbitrary changes of which ballot plays which role.

This restricted construction works through size 15 and on lists with strict proper cuts through size 18. The first failures in the respective domains include
\[
               6^{12},11^3,15\qquad\text{and}\qquad 8^{15},12,13^3,
\]
where exponents are multiplicities. The first list has a tight cut before the final 15, and the second has no proper tight cut. The existence computation in `verification/doors.cpp` uses each available role assignment, memoizing failures up to voter relabelling. It constructs and checks the ballot permutations, the opposite-end condition, and all majority results. The list enumeration and its totals are checked by the same counts as in the direct X-ray test.

For the negative result `verification/doors.py` uses a separate exact recursion. A state consists of the three sets of remaining ranks, put in canonical order by permuting voters. The size of one set determines which score is required next. For each of the six assignments of roles, the current maximum and minimum determine the remaining rank, which must be among those available in the third ballot. Delete these three ranks. Earlier candidates impose no further restrictions because they already had opposite comparisons with every later candidate. Thus this recursion explores all possibilities, including ties in the score list. It finds no solution in 682 and 1,220 distinct states respectively. Reversing the elimination order succeeds on both, as verified by the same program. These are obstructions only to a specified induction rule.
