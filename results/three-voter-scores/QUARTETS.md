# Four as a one-sided bound on the deviations

This is a computer-assisted partial result on [Karpov and Karabekyan, Conjecture 1](https://arxiv.org/pdf/2612.15764v1#page=17). The program checks a finite family of small interval diagrams. The reductions from arbitrary sizes to that family are given here. [PROOF.md](PROOF.md) gives the conventions and the separate obstruction at 16 candidates.

**Theorem.** Write \(d_0\le\cdots\le d_{m-1}\) for a Landau list, \(e_i=d_i-i\), and \(H(k)=\sum_{i<k}e_i\). If
\[
  \max_i e_i\le4\qquad\text{or}\qquad \min_i e_i\ge-4,
\]
there is a unit profile realizing the labelled outdegrees \(d_i\), with one ballot \(W\) listing the larger indices first. There is no bound on the other extreme or the number of sign changes.

If all positive deviations precede all negative deviations, the same statement holds with exactly \(\sum_i\max(e_i,0)\) wins by a smaller index over a larger one. This is the least possible number of such wins even among ordinary tournaments. In this last assertion **four is sharp**. The 16-term example in [PROOF.md](PROOF.md) has all positive deviations first and positive maximum five. Under the same ballot requirement it needs one extra upset.

By duality we can assume the positive maximum is at most four. Each positive position supplies \(e_i\) wins against the order of \(W\). Each negative position demands \(-e_i\) losses. Landau gives nonnegative prefix balances and total balance zero. Sortedness gives \(e_{i+1}\ge e_i-1\). Ignore zeros when dividing the negatives into maximal runs, called phases. Within each phase the demands contain every integer from 1 through their maximum. Their first occurrences arise in increasing order. Immediately before the first negative there is a zero, reserved for use in this phase. A fresh positive run also precedes each phase and supplies at least one unit row.

## 1. Diagrams and ballots

Order the negative candidates as columns in any convenient order. A row is a nonempty interval of columns, written \([l,l+s)\) with length \(s\). Its assigned source beats every column candidate in the interval. Require the left and right endpoints to be nondecreasing in the same row order. Ties in both may be resolved later.

Ballot \(U\) lists the columns from left to right with each row candidate inserted immediately before its first column. Use row order at a shared insertion point. Ballot \(V\) lists columns in reverse order with each row candidate immediately before its last column, using reverse row order at a shared insertion point. Unused zeros go at the front of \(U\) and back of \(V\) in opposite orders. By the interval argument in [PROOF.md](PROOF.md), \(U,V\) agree precisely on the indicated row wins. Whenever the source precedes all its column opponents in index, \(W\) opposes all these agreements. This gives a unit profile. Separate diagrams can be concatenated by placing their columns consecutively.

Two optional corrections will be allowed, each at most once in a phase.

* **One extra row using the reserved zero.** A row source \(u\) of actual supply \(p+1\), \(1\le p\le3\), may be represented by an interval of length \(p\) and an additional singleton at one of its endpoints, assigned to the reserved zero \(z\). Require that no intermediate length occurs at that shared endpoint. This matters when \(p=3\), for which a double at that same end is forbidden. If the left endpoints agree, make \(z\) the last of the tied singletons and \(u\) the first of its tied rows. They are consecutive, \(z\) above \(u\), in \(U\). At a common right end the reverse choice gives this adjacency in \(V\). For two identical singletons simply order these two consecutively. Interchange them on the indicated ballot. They now agree against \(W\) on \(u\) beating \(z\). This gives \(u\) its remaining win, and \(z\) has one win and one loss against the original order. Here \(u<z\) since all available sources are earlier than the first negative.
* **A comparison between two sinks.** For two requested heights \(a<b-1\), one may build the columns with heights \(a+1,b-1\). The two columns must be consecutive. If the column intended for \(a\) comes first, no row may end on it, so the two are consecutive in \(V\). If it comes second, no row may start on it, so the two are consecutive in \(U\). Choose the candidates at these slots to be the first occurrences of demands \(a\) and \(b\) in the phase. The former has smaller index. Interchange them on the ballot that currently puts the latter first. This makes the former beat the latter, restoring their respective losses to \(a,b\). Other occurrences of these demands can be assigned arbitrarily. This use of first occurrences is justified on the original phase after all column heights have been restored.

Each interchange affects just the specified pair. The two kinds use disjoint candidates. Each creates an agreement of \(U,V\) opposite to \(W\).

An ordinary row is one not involved in the first correction. An **exposed singleton** is an ordinary singleton at the first column. An **exposed double** is an ordinary length-two row starting there, with no singleton of any kind at the first column. One can reflect all columns and intervals to expose the corresponding row on the right, interchanging the roles of the last two ballots.

## 2. Local lemma

Let a multiset of positive demands contain every level from 1 through its maximum. Let the available numbers of rows of lengths \(1,2,3,4\) be \(r,s,t,u\ge0\), with total row weight equal to total demand.

1. With the optional corrections above, there is a diagram for these counts. If requested, one may expose an ordinary singleton when \(r>0\), or an ordinary double when \(s>0\). Only one such request is made at a time.
2. If \(r,s,t\) are all positive, a diagram without either correction exists when no exposure is requested.

The remainder of Sections 2 through 5 proves this lemma. Section 6 explains why it implies the theorem.

### Greedy scan

Set the presence indicators \((\alpha,\beta,\gamma)=(1_{r>0},1_{s>0},1_{t>0})\). Start three budgets
\[
 A=r-\alpha,\qquad B=2(s-\beta),\qquad C=3(t-\gamma).
\]
Their units are incidences. Sort the demands in decreasing order and apply the following rules repeatedly in order of priority.

1. Remove a single column if its height is at most \(A\). Deduct that height from \(A\).
2. Otherwise, when at least two columns remain and their first two heights sum to at most \(B\), remove these two and deduct their sum from \(B\).
3. Otherwise, when at least three remain and their first three heights sum to at most \(C\), remove those three and deduct their sum from \(C\).
4. Otherwise, keep the next four together as a full group. If fewer than four remain, keep the rest as a tail and stop.

Write the final budgets as \(a,b,c\). The retained weight is
\[
 L+4u,\qquad L=a+b+c+\alpha+2\beta+3\gamma.
\]
The tail in increasing order is empty or one of \(1,11,12,111,112,122,123\), using digits for successive heights. It has weight at most six. If there is no full group, the tail alone has this retained weight. All such budgets are in \([0,6]\), and the program tests every compatible choice and permitted exposure directly, including the small fragments described next.

### Normalizing the removals

A group whose minimum is \(v\) can be lowered by \(j\le v-1\) throughout, recording \(j\) extra rows of the group's width for later. The columns of the group must stay consecutive. We call it protected. Every positive template is checked with a hypothetical interval across each protected group. Thus restoring any number of copies of that interval preserves monotonicity of both endpoints. A correction at a shared endpoint must remain possible in the presence of these extra rows. A sink correction uses two columns that are both unprotected or inside the same protected group, so the height difference is unchanged and no restored row separates the two on the interchanged ballot.

Removed single columns are filled separately with singletons. Normalize every removed pair and triple to minimum one. Since neighbouring demands differ by at most one, the pair types are \(11,12\) and the triple types are \(111,112,122,123\). Set aside the following packets as often as possible. Each packet has a separately checked diagram with rows of its own group width alone, compatible with the restoration of layers.
\[
 \begin{array}{c|l}
 \text{width}&\text{packets}\\ \hline
 2 &(11),\ (12,12)\\
 3 &(111),\ (123,123),\ (112,122),\ (112,112,112),\ (122,122,122).
 \end{array}
\]
The remaining pair fragment \(E_2\) is empty for even \(b\) and one \(12\) for odd \(b\), by parity. The triple fragment \(E_3\) consists of zero, one or two of **one** of \(112,122\), and optionally one \(123\). If \(\gamma=0\) it is empty. Write \(w_j\) for the total normalized weight in \(E_j\). As the other triple weights were removed in multiples of three, \(c+w_3\) is divisible by three.

The remaining short row counts are exactly
\[
 a+\alpha,\qquad \beta+(b+w_2)/2,\qquad \gamma+(c+w_3)/3.
\]
This follows by subtracting the rows used by the independent packets and recorded layers. In particular any one requested exposure is still available. The program tries every compatible fragment of the indicated forms. The extra columns of \(E_2,E_3\) are protected.

## 3. Bounding the final full group

Suppose there is a last full group, with decreasing heights \(x\ge y\ge z\ge w\). Put \(G=(w,z,y,x)\) and write \(\tau\) for the tail weight. Immediately before this group the budgets \(A_0,B_0,C_0\) obey
\[
 A_0<x,\qquad B_0<x+y,\qquad C_0<x+y+z.
\]
No budget can be positive if its presence indicator is zero. After this group the removed weight is at least \(\binom w2-\tau\), since all levels below \(w\) must occur. Hence
\[
 L\le 3x+2y+z+3-\binom w2+\tau
 \le 6w+23-\binom w2.
\]
This is negative at \(w=16\) and decreases thereafter. Consequently \(w\le15\) and \(x\le18\). It also gives
\[
 L-\sum G-\tau\le 2x+y-w+3-\binom w2\le14.
\]
For \(x=1,2\) the last bound improves respectively to 5 and 8.

The finite state enumeration in `verification/quartets.py` tries every such \(G\) and initial budget triple. A suffix after height \(v\) can end if \(v=1\), or can start with \(v\) or \(v-1\) when positive. It uses this same step condition to generate the first two or three columns whenever a longer lookahead is necessary. It follows the greedy subtraction rules and admits an uncharged final tail only when it ends at one. Another full group is forbidden. Each recursive call spends a positive budget. The final state is \(G\), the tail, and \(a,b,c\). The code may include states that are not reached by an actual input. Under each of the eight presence choices, the audit independently regenerates the same states in reverse.

## 4. Bounding the earlier full groups

Keep \(G\) and the tail as individual, unprotected columns. Earlier full groups have minimum at least \(x\). When \(x=1\), set aside as raw columns the at most one earlier nonconstant full group of minimum one and at most two earlier all-one groups. Any additional all-one groups have independent diagrams, one length-four row apiece. Removing those additional groups leaves at least twelve raw units, whereas \(L\le9\) in this case. Let \(h\) denote all the raw heights kept so far.

Normalize all other earlier full groups to minimum \(m=\max(2,\min(3,x))\). Each of the eight possible shapes is labelled by the three bits giving the successive height increments in increasing order, read as a binary integer from 0 to 7. For example, with minimum two, shape 3 is \(2234\). Let \(P\) be the multiset of normalized groups and \(W(P)\) its total weight. Define
\[
 \delta=L-\sum h.
\]
By the preceding bound, \(\delta\le8\) if \(m=2\), and \(\delta\le14\) if \(m=3\). We have \(W(P)\equiv\delta\pmod4\) by the total identity. Also \(W(P)\ge\delta\). With no earlier normalized groups this follows from the raw weight before normalization or the all-one removal rule. Otherwise \(W(P)\ge4m\), and if \(W(P)<\delta\), congruence would require \(W(P)\le\delta-4<4m\).

For each minimum the following 39 packets have checked diagrams consisting only of length-four rows. Each word gives the shape labels of the groups in that packet.

```text
0 14 22 36 55 77 112 126 135 167 233 234 244 257 266 347 456
1111 1116 1133 1157 1166 1237 1666 2467 3333 3334 3344 3357
3444 4444 4457 4466 5667 6666 11137 13337 44467 46667
```

Remove a packet whenever it leaves normalized weight at least \(\delta\). All packet weights are multiples of four. Every multiset of five groups contains one of the packets, verified by enumeration of all multisets of that size. The complete packet-free list consists of 89 multisets including the empty one. If a final multiset still contains a packet, removing it would leave a weight below \(\delta\), hence at most \(\delta-4<4m\). It must leave the empty multiset. The only other possibilities are therefore individual packets. This explains the finite prefix test independently of how the packets were selected.

## 5. Terminal checks and a permitted reversal of one charge

For each remaining combination of state and prefix, test the following finite request. The height groups are the individual columns of \(h\), the protected groups of \(P\), and the fragments \(E_2,E_3\). Use the three short counts from Section 2 and \((W(P)+\sum h-L)/4\) rows of length four. In the first part of the lemma the program checks each of the two allowed exposures separately when both types are present. When neither is present it checks the ordinary unmarked request. In the second part it permits no corrections and needs no exposure.

A positive request requires an explicit diagram, with the possible modifications in Section 1. The native search processes columns, counting active rows with one, two or three entries still due. New rows start in increasing order of length and may not end before a previous row. All intervals over each protected group are also tested. The layouts are checked again by counting incidences, comparing the original groups and testing both endpoint orders, positions of any required interchanges, and the exposed row. A failed search is inconclusive.

There is one further option when the direct search for a full-group state fails. Return a previously removed single, pair or triple **from after the last full group** to the raw columns, with its weight added back to the corresponding final budget. This keeps \(\delta\) unchanged. Recompute the allowable pair and triple fragments. No other decision of the scan needs to be changed. To justify this option without assuming any particular suffix history, use the following test.

* All values in \(M=\{1,\ldots,w-1\}\) missing from the tail must occur in such removed groups.
* Each group of width \(j=1,2,3\) has positive heights at most \(w\) and consecutive differences at most one in sorted order. The total costs of the groups of each width are bounded, respectively, by \(x-1-a,\ x+y-1-b,\ x+y+z-1-c\). Use zero for an absent width.
* For every possible such group meeting \(M\), try returning it. Call the group successful only if all recomputed fragment choices yield checked certificates. Test whether the **unsuccessful** groups alone could cover \(M\) within the three cost bounds. Recursively select any group covering the greatest missing value, deduct its cost and remove every value it covers. This overestimates possible histories by allowing repetitions and ignoring their order.
* When even this relaxed cover does not exist, at least one actual removed group is successful. This is the only conclusion drawn from the auxiliary cover test. If \(M\) is empty this rule cannot discharge a failure.

Reinstating all deleted packets and layers and concatenating their components now gives the local diagram. The component containing the exposed row is put first. The protected layers are repeated rows, so testing one additional copy covers every multiplicity. For the source correction a possible intervening double is explicitly excluded, including any restored double. For the sink correction the demand difference is unchanged under restoration. Thus the marked interchanges still work.

The [finite inputs](verification/quartet-inputs.txt) list the numbers of states and endpoint choices, and [the verification receipts](verification/quartet-results.txt) give the tests. The eight presence choices produce 3,616,782 full-group requests with the indicated exposures, before considering fragment choices and possible returns. The test without corrections has 1,381,100 such requests. The no-full-group cases are additional. A second implementation, `verification/quartet_audit.py`, reconstructs the suffix states by prepending charges to tails and compares the resulting input lists. [AUDIT.md](AUDIT.md) describes the scope of the checks.

## 6. Passing a row between phases

Process phases chronologically, retaining unused earlier sources of all four sizes. Each fresh positive run provides at least one singleton. If it provides a new four it also provides a two and a three, by the downward step bound. At most one unfinished row is kept. It has used two incidences in an earlier phase and has \(p=1\) or \(2\) incidences still to use, according as its original supply was three or four. Write \(p=0\) if none is waiting.

Use as many whole fours as the current total demand allows, up to the number available. Let \(R\) be the still-unfilled demand.

**When a whole four remains**, \(0\le R\le3\). If \(R=0\) defer any unfinished row. Otherwise apply the following rules.

| Waiting weight | \(R=1\) | \(R=2\) | \(R=3\) |
| --- | --- | --- | --- |
| 0 | single | start four on a double | start four on a double and use a single |
| 1 | finish | finish and use a single | finish and use a double |
| 2 | single, defer | finish | finish and use a single |

The double in the middle row at \(R=3\) is available. A waiting unit is started only when there are no whole fours left. A later fresh run giving a four also supplies a double. As long as that unit is deferred with fours left, this table spends no double.

**When all fours have been used**, take as many whole triples as possible, then as many whole doubles as possible. If any of those larger rows remain, the balance is at most two. If none remain, the balance is at most the available number of singles plus \(p\), by Landau at the end of the phase. Finish a waiting row if its weight is at most the balance. Fill the rest with singles. If there is a shortage it can only be \(p=0\) and balance two with exactly one single available. A further triple must be available, since a whole double would have been used. Start that triple with two incidences, leaving one for a later phase.

Each rule uses at most one boundary operation. A new unfinished source uses the exposed ordinary double at the **right** end after reflection. To finish a waiting row use an exposed ordinary row of length \(p\) at the **left** of the new component, delete this row, and extend the waiting double over those same \(p\) columns. The lack of a singleton at the old right edge makes the original start of the double a latest start. At the new left edge no row ends before the deleted row. Consequently both endpoint orders remain nondecreasing. All column heights are unchanged. A row being lengthened started with length two, so it cannot create an intervening double in a helper interchange. At any internal boundary used by a sink interchange, it introduces no new start or end. In particular the joins of components preserve both kinds of correction.

A deferred row and its component can be set aside while unrelated phases are assembled. Its columns are made consecutive with the accepting component when that is chosen. Every assigned source precedes its own sinks, including either part of a joined row. The total remaining supply, counting just the unfinished part of a row in progress, drops by exactly the demand served. Total equality leaves none at completion.

This proves the general statement. In one phase with maximum four there is at least one source of every size 1 through 4. Use the uncorrected part of the lemma with no join. Then all upsets go directly from a positive position to a negative one, giving exactly the elementary lower bound. Smaller positive maxima in one phase are handled in [PROOF.md](PROOF.md). The implementation in `verification/four.py` reconstructs the ballots and checks every labelled outdegree and every pair.
