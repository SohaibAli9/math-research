# An all-size construction near the mean

**Theorem.** Let \(B\ge1\) be an integer. Every integer multiset of size \(n\), total \(\binom n2\), and entries at distance at most \(B\) from \((n-1)/2\) is realized by a three-voter unit profile whenever
\[
                      n\ge 700B^4 .
\]
In particular this proves [Conjecture 1](https://arxiv.org/pdf/2612.15764v1#page=17) in a growing central interval, for both parities of \(n\). The constant is a sufficient bound. The proof is elementary and does not use a finite search or the X-ray conjecture. The implementation is `verification/walks.py`.

## 1. Two ballots with local freedom

Use zero-based ranks with higher rank preferred. For odd \(n=2h+1\) start with rank triples
\[
  A_i=i,\qquad B_i=(i+h)\bmod(2h+1),\qquad C_i=3h-A_i-B_i.
\]
Each coordinate is a permutation, as \(C\) lists the even ranks in descending order and then the odd ranks in descending order. Constant sum excludes a unanimous pair. All outdegrees are \(h\) by the direct identity in [PROOF.md](PROOF.md).

For even \(n=2h\), delete candidate \(h\) from the odd construction on \(2h+1\) and renumber in increasing order of \(A\). The first \(h\) remaining candidates have scores \(h\), the last \(h\) have scores \(h-1\). Indeed the deleted candidate beat the former and lost to the latter. The new \(A_i\) are the indices, \(B_i=(i+h)\bmod(2h)\), and \(C_i\) equals \(2h-1-2i\) in the first half and \(4h-2-2i\) in the second.

For both parities put the cut after the first \(n-h\) indices. Within either side of the cut, \(A,B\) rank pairs in the same way, opposite to \(C\). For \(i<j\) straddling the cut and \(j-i<h\), it is \(A,C\) that both prefer \(j\). In fact \(C_j-C_i\) equals \(2h+1-2(j-i)\) or \(2h-1-2(j-i)\) in odd or even order, respectively.

Use adjacent groups of consecutive indices with sizes \(w_1,\ldots,w_k\). Exchange every neighbouring pair of groups as whole blocks on alternating ballots \(A,B\). On each ballot the block exchanges are disjoint. A series of such groups will be called a path. Multiple paths can be placed consecutively with no exchange between them. Zero-size groups are allowed, with no exchanges incident to them. Suppose that each exchanged pair of groups has combined size at most \(h\), and that the cut separates groups. Pick the alternation so that any exchange straddling the cut uses \(A\). Each modified comparison is then reversed in exactly one of its two original supporting ballots and still has margin one.

With \(w_0=w_{k+1}=0\), the score change in group \(i\) is
\[
                    w_{i+1}-w_{i-1}
             \quad\text{for each of its }w_i\text{ members}.
\]
It gained all games against the following group and lost all games against the preceding group. This is a calculation of actual majority scores. If a positive virtual right neighbour is specified instead, the weighted sum of changes on this path is \(w_k w_{k+1}\), by telescoping. This open end will join a path on the other side of the cut.

## 2. Splitting the prescribed changes

Assign \(n-h\) target scores to the first side so that their sum exceeds \((n-h)h\) by \(R\) with \(0\le R\le2B\). The smallest such subset by values has sum at most \((n-h)h\). The largest one has at least this much. In even order the latter follows because either its smallest entry is at least \(h\), or every entry outside it is at most \(h-1\), so use the total. Exchange small for large entries until the threshold is first reached. Each increment is at most \(2B\).

On the first side take the desired changes from its baseline \(h\). On the second side take the **negatives** of the desired changes from its baseline \(\lfloor(n-1)/2\rfloor\). Each resulting list has sum \(R\), length at least \(350B^4\) and absolute entries at most \(B\), including in even order by integrality. We will realize each by closed paths and, when \(R>0\), one path with a prescribed open end.

For the first side the last actual group of the open path must have size 1 with a virtual neighbour of size \(R\). For the second side require the last actual group to have size \(R\), with virtual neighbour 1. Reverse the second side's paths, thereby negating their changes, and put the open ends together at the cut. Each virtual neighbour is now replaced by an actual group of exactly its size. When \(R=0\) use only closed paths. This reduces the problem to the construction for one side.

## 3. Reserving simple exchanges

Let \(N\ge350B^4\) be the length on this side. Reserve all zero changes as a single supply. A pair of blocks of sizes \(q,p\) produces \(q\) changes \(+p\) and \(p\) changes \(-q\). Call this a rotation. Reserve batches of identical rotations by the following rule.

First repeatedly take the smallest \(p>0\) occurring positively at least \(B\) times. If there is a negative value \(-q\) occurring at least \(p\) times, remove the maximum possible number of these rotations in one batch. Otherwise stop this stage. Stop also if no such \(p\) exists. Then do the same with signs exchanged. Each stage has at most \(2B\) batches. Either the selected positive count drops below \(B\), or the selected negative count drops below the threshold \(p\) and can no longer be used in that stage because the threshold is nondecreasing. All together there are at most \(4B+1\) reserved supplies including the zeros.

At most \(3B^2\) nonzero entries remain. If every count is below \(B\), this follows immediately. Otherwise, interchanging signs if needed, let \(p\) be the smallest positive magnitude still occurring at least \(B\) times. Each negative magnitude occurs fewer than \(p\) times. This follows from the stopping rule, since if the first stage left such a positive count, the opposite stage cannot remove anything. There are at most \(B(p-1)\) negative entries with total magnitude at most \(B^2(p-1)\). The positive entries below \(p\) number at most \((p-1)(B-1)\). Those at least \(p\) number at most \((B^2(p-1)+2B)/p\), since the absolute imbalance is at most \(2B\). Summing gives at most \(B(B-1)+(B-1)^2+B^2+2B\le3B^2\).

Order the remaining steps as a walk starting at 0. When the current value is below \(B\), take a positive step if available. Otherwise, at values at least \(B\), take a negative step if available. If just one sign remains, finish monotonically towards \(R\). All partial sums are in \([0,2B]\). Cut out a closed walk whenever a height is revisited, then continue from that height. A cut-out walk can be rotated to start at a minimum, so its partial sums too are in \([0,2B]\). This gives words of length at most \(2B+1\). All are balanced except for the single remaining simple walk of sum \(R\) when \(R>0\).

## 4. Inserting a word into a reserved supply

Consider one such word of length \(s\). We realize its changes, along with some of the reserved changes, using a path of the form
\[
                     u_1,v_1,u_2,v_2,\ldots
\]
with \(v_0=0\). End the path at \(u_L\), taking \(v_L\) as a virtual neighbour, for a balanced word or the first-side open word. For the second-side open word include \(v_L\) and take \(u_{L+1}=1\) as virtual neighbour. Thus each \(u_i\) contributes \(u_i\) copies of the increment \(v_i-v_{i-1}\), and each actual \(v_i\) contributes \(v_i\) copies of \(u_{i+1}-u_i\).

With zeros available, set \(L=s\), set all \(u_i=1\), and use the partial sums of the word for \(v_i\). This consumes at most \(2Bs\) zeros.

For a supply of rotations with changes \(+p,-q\), set \(g=p+q\), \(d=\gcd(p,q)\), \(m=g/d\), \(L=(m+1)s\). Put \(j=L\) for the ending at \(u_L\), and \(j=L+1\) for the ending at \(v_L\). Define
\[
                 u_i=1+((i-j)p\bmod g)
\]
with residues in \([0,g-1]\). Its successive changes are \(+p\) or \(-q\), and \(u_j=1\). There are at least \(s\) indices with \(u_i=1\) in \(1,\ldots,L\), since every \(m\) consecutive indices contain one.

At \(s\) of these positions take the increments of the given word in their order for \(v_i-v_{i-1}\). At the other \(ms\) positions use, in order, the increments of the periodic walk \(kp\bmod g\) starting from zero. These too are \(+p\) or \(-q\). The periodic walk ends at zero. At each point \(v_i\) is the sum of the two current partial sums, so \(0\le v_i\le 2B+g\) and \(v_L\) equals the sum of the word.

Every intended step appears once because its \(u_i\) is one. All added changes are drawn from \(+p,-q\), with sum zero by the endpoint telescoping identity. Their number is therefore divisible by \(m\), with the unique proportions needed for balance. The entire path has length in candidates at most
\[
                (2g+2B)(m+1)s\le18B^2s,
\]
and the sum of any two adjacent group sizes is at most \(6B\).

## 5. Using the remaining supply

For changes \(+p,-q\) in the indicated balanced proportions, a remaining length divisible by \(g\) is handled by rotations. Every remaining length divisible by \(m\) and at least \(g(m-1)\) also works. To see this write the length as \(mt\), and let \(c\) be \(t\bmod d\). If it is nonzero then \(t\ge d(m-1)+c\). Make one closed path ending at \(u_m\) via
\[
 u_i=c+((i-1)p\bmod g),\qquad v_i=ip\bmod g,\qquad 1\le i\le m,
\]
where \(v_0=v_m=0\). All changes are the two allowed ones. Its total size is \(m(c+d(m-1))\), since the residues in one period are \(0,d,\ldots,(m-1)d\) in some order. This leaves a multiple of \(g\). Adjacent sizes here sum to at most \(2g\). Any unused zero supply gives one-member paths.

Assign each word from Section 3 to any supply that can pay for its added entries and whose remainder can be completed as just described. It suffices that a supply has at least
\[
             4B^2+18B^2(2B+1)
\]
entries, since \(g(m-1)\le4B^2\). At every stage at least
\[
       N-(1+18B^2)3B^2\ge293B^4
\]
reserved entries remain. If every supply were smaller than the sufficient amount, their total would be below
\[
         (4B+1)\bigl(4B^2+18B^2(2B+1)\bigr)\le290B^4,
\]
a contradiction. This proves that the assignment cannot fail. Complete the unused supplies. Place the open paths next to the cut as in Section 2. All neighbouring sums are at most \(6B\le h\), so the changes are legal ballot exchanges. Their multiset gives the prescribed scores, proving the theorem.

The compressed check in `verification/walks.py` counts exact scores, cluster sizes, boundary alignment and exchange spans without expanding repeated rotations. The full check actually makes the ballots and calls the separate pairwise verifier. When the numerical bound fails, the same search may still provide a certificate, but no conclusion is drawn from its failure.
