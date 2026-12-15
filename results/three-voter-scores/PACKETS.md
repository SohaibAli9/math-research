# A wider central interval

**Theorem.** There is an absolute constant \(C\) such that, for every integer \(B\ge1\), every integer multiset of size \(n\), total \(\binom n2\), and entries at distance at most \(B\) from \((n-1)/2\) is realized by a three-voter unit profile whenever
\[
                        n\ge C B^{7/2}.
\]
Thus some constant times \(n^{2/7}\) is an admissible radius around the mean. This applies to both parities. The elementary [earlier bound](NEAR-MEAN.md) gives an explicit constant at exponent \(1/4\). The present proof uses [Conlon, Fox and Pham, Theorem 1.9](https://arxiv.org/pdf/2104.14766#page=8) and does not specify a numerical value of \(C\).

We retain the baseline profile, cut, two sides, and interpretation of paths in Sections 1 and 2 of [NEAR-MEAN.md](NEAR-MEAN.md). On a given side there are \(N\ge\lfloor n/2\rfloor\) prescribed changes in \([-B,B]\) with sum \(R\in[0,2B]\). Use the same removal of rotations as in Section 3 there. It leaves at most \(3B^2\) nonzero entries, with the original sum \(R\), and at most \(4B+1\) supplies of reserved entries. Each supply consists of zeros or of rotations with changes \(+p,-q\), where \(1\le p,q\le B\). We improve the cost of processing the remainder.

## 1. How many different values occur in a minimal relation?

Call a nonempty multiset of nonzero integers an atom if its sum is zero and no proper nonempty submultiset has sum zero.

**Lemma.** An atom over \([-b,b]\) contains \(O(\sqrt b)\) distinct entries, with an absolute constant.

**Proof.** Let \(A\) be the set of distinct positive values in the atom. By [Conlon, Fox and Pham, Theorem 1.9](https://arxiv.org/pdf/2104.14766#page=8), if \(|A|\ge K\sqrt{4b}\) for a suitable absolute \(K\), then the subset sums of \(A\subseteq[1,4b]\) include \(4b\) consecutive multiples of some \(d>0\). The divisibility of the starting point by \(d\) is important here. The progression lies in \([0,M]\), where \(M\) is the common total of the positive entries and the absolute negative entries of the atom.

From the negative magnitudes, repeatedly extract a nonempty group of at most \(d\) entries with sum divisible by \(d\) while at least \(d\) entries remain. Such a group exists by comparing the \(d+1\) prefix residues of any \(d\) entries. The cumulative group sums start at 0, increase by at most \(bd\), are multiples of \(d\), and end within less than \(bd\) of \(M\). Therefore one of them lies strictly inside the progression interval of span \((4b-1)d\) contained in \([0,M]\). This gives a common subset sum strictly between 0 and \(M\), contradicting minimality. The bound for distinct negative values follows by changing signs. This proves the lemma.

## 2. A short list of small groups

From the remainder of size at most \(3B^2\), remove nonempty zero-sum submultisets until no such submultiset remains. Set aside the final residue if nonempty. This residue has sum \(R>0\). Order it by the bounded-walk rule of [Section 3](NEAR-MEAN.md). Its partial sums in \([0,2B]\) are distinct, so its length is at most \(2B\). Adjoining \(-R\) gives an atom over \([-2B,2B]\), since a proper zero-sum submultiset containing that entry would have nonempty zero-sum complement. The residue therefore has \(O(\sqrt B)\) different entries.

The union of all removed submultisets can be expressed using at most \(4B\) different atoms, with repetitions allowed. We include the elementary rounding argument for this integer Carathéodory bound. For related general results see [Integer Carathéodory results with bounded multiplicity](https://link.springer.com/article/10.1007/s13366-024-00739-w).

1. Use the \(2B\) nonzero values as coordinates for multiplicities. Atoms here have length at most \(2B+1\), since a bounded walk for an atom cannot repeat a partial sum except at the ends. There are finitely many possible atom vectors. Every balanced integral multiset is a sum of atoms by successive removal.
2. Write the given vector as a nonnegative **real** combination of atom vectors maximizing the sum of coefficients. The feasible set is nonempty and compact, since every vector is nonnegative and nonzero. An optimum has at most \(2B\) positive coefficients. Indeed a dependence on its support allows either an improvement or a move at constant objective until some positive coefficient vanishes. Use an optimum with least support.
3. Round those coefficients down. The residual is a nonnegative integral balanced vector. In any atomic decomposition of it the number of atoms, counted with multiplicity, cannot exceed the sum of the discarded fractions, since otherwise the original real optimum could be improved. This sum is less than \(2B\) unless the input was empty, in which case there is nothing to show.

For each type, put repetitions of the same atom into groups, each of length at most \(4B\), filling greedily. Every group except possibly the last for its type has length at least \(2B\), since the next atom would have length at most \(2B+1\). This gives \(O(B)\) groups in all. Include also the set-aside residue, the only group that may have nonzero sum. Each group has \(L\le4B\) entries and \(k=O(\sqrt B)\) distinct values by Section 1. All constants are uniform.

## 3. Processing one group

We show that **any** sufficiently large supply, of any allowed type, can take this group at a cost of \(O(B^{5/2})\) reserved entries. As in [Section 4](NEAR-MEAN.md), put \(v_0=0\) and use alternating sizes
\[
                     u_1,v_1,\ldots,u_J,v_J .
\]
On a closed path or the first-side open path, \(v_J\) is virtual and the last actual size \(u_J=1\). In the second-side open case, \(v_J=R\) is actual and \(u_{J+1}=1\) is virtual. Use \(R=0\) locally for any balanced group. The open ends are joined at the cut exactly as before. Each group of size \(u_i\) receives change \(v_i-v_{i-1}\), each actual group of size \(v_i\) receives \(u_{i+1}-u_i\).

A zero supply costs at most \(2BL\) by the earlier construction. For a rotation supply put
\[
        g=p+q,\qquad d=\gcd(p,q),\qquad m=g/d.
\]
If \(g\le\sqrt B\), use the ordinary insertion in [Section 4](NEAR-MEAN.md), on the entire bounded walk of this group. That insertion needs the partial-sum bound, with no simplicity requirement. Its cost is at most
\[
            (2g+2B)(m+1)L\le 8B^{3/2}L.
\]
Suppose \(g>\sqrt B\). We group equal changes into packets with weights in
\[
                            1,1+d,\ldots,g-d+1 .
\]
For \(c\) copies of one value, take the smallest number of packets at least \(\lceil c/(g-d+1)\rceil\) that is congruent to \(c\bmod d\). It is at most \(c\) since \(c\) itself qualifies. Start them all at one and distribute the remaining copies in increments of \(d\) without exceeding the largest weight. The capacity and congruence give precisely the needed conditions. Since \(g-d+1\ge g/2\), the total number \(P\) of packets satisfies
\[
                           P\le 2L/g+dk.
\]

Let \(U\) denote the sum of the changes of the packets, counting each packet **once**. Then \(U\equiv R\pmod d\). Prescribe the length \(J\) modulo \(m\) by
\[
                        (J-P)p\equiv R-U\pmod g .
\]
This has exactly one solution modulo \(m\). Let \(\epsilon=1\) for the second-side open path, and zero otherwise. For each index \(i\), set
\[
                   u_i=1+((i-J-\epsilon)p\bmod g).
\]
The residue class of \(J\) suffices to define these sizes in advance. They visit each permitted weight once every \(m\) positions. Their successive increments are \(+p\) or \(-q\).

Process the packets in any order. Given a packet of weight \(w\) and change \(t\), add \(r\) ordinary steps to the \(v\)-walk before this packet, choosing
\[
            \lceil4B/d\rceil\le r<\lceil4B/d\rceil+m
\]
so the next \(u\)-size will be \(w\). The ordinary steps are \(+p\) or \(-q\). If the current height is \(x\in[0,4B]\), end the ordinary steps at the unique \(y\in[B,B+g-1]\) congruent to \(x+rp\bmod g\). Then take the desired step \(t\), contributing \(w\) copies of it. The resulting height is again in \([0,4B]\).

After the packets, choose one last \(r\) in the same range to meet the prescribed total length modulo \(m\). Now end at \(y=R\), with the necessary congruence guaranteed by the choice of \(J\). In each ordinary stretch the number of upward steps must be
\[
                         (y-x+rq)/g .
\]
It is integral and lies in \([0,r]\) since \(rp,rq\ge4B\). Take a positive step below \(B\) and a negative one at or above \(B\) while both signs remain, then finish monotonically. This keeps all heights in \([0,4B]\). The terminal size equal to one, actual or virtual as required, follows from the phase choice in \(u_i\).

The adjacent sums are at most \(6B\). There are at most \((P+1)7B/d\) pairs of sizes, including any virtual last \(v_J\). Thus the number of candidates used, including the requested changes, is at most
\[
 \frac{42 B^2}{d}(P+1)
 \ \le\ 42 B^2(k+1)+84 B^{3/2} L
 \ =\ O(B^{5/2}).
\]
All added changes are \(+p,-q\). Their sum is zero, by the endpoint telescoping identity and the group's prescribed sum. Their counts are in the required proportions. In particular their total number is a multiple of \(m\).

## 4. Paying for the construction

Every supply started as a union of rotations or as zeros. For a rotation supply allow an additional \(g(m-1)\le4B^2\) entries as a reserve for the completion rule in [Section 5](NEAR-MEAN.md). Any supply with at least \(C_1 B^{5/2}\) entries can therefore process the next group and leave a completable remainder, for one absolute \(C_1\). Zero supplies obey the same bound.

There are at most \(C_2 B\) groups and at most \(5B\) supplies. Starting with \(N\ge(3+(C_2+5)C_1)B^{7/2}\), even after setting aside the original at most \(3B^2\) entries and paying for earlier groups, at least \(5C_1 B^{7/2}\) reserved entries remain. Consequently a sufficiently large supply is available at each step. Complete all unused supplies. Join the two open ends when present, as in the earlier proof. Taking \(C\) sufficiently large guarantees both this half-size condition and the exchange span \(6B\le\lfloor n/2\rfloor\). This proves the theorem.

The tests in `verification/packets.py` exercise the scheduling and the conversion to actual ballots. The arithmetic progression lemma and the sparse decomposition are proved above. The program does not compute the unspecified absolute constant or solve the auxiliary linear program.

## 5. An explicit bound using the number of score levels

**Theorem.** Under the same size, total and distance conventions, if there are at most \(K\) distinct scores, then
\[
                            n\ge3000 K^2 B^2
\]
suffices. For each fixed \(K\), this gives a radius proportional to \(\sqrt n\). This part uses no external subset-sum or cone theorem. The implementation is `verification/few_levels.py`.

On each side, there are at most \(K\) different changes. The ordinary rotation-removal procedure has at most \(K\) batches in each of its two stages, since every batch retires a type within its stage. There are at most \(2K+1\le3K\) supplies including the zeros. At most \(4KB\) nonzero entries remain. Indeed if all multiplicities are below \(B\), this is immediate. Otherwise suppose \(p\) is the smallest positive magnitude still occurring at least \(B\) times, exchanging signs if needed. By the stopping rule each negative magnitude occurs fewer than \(p\) times. There are at most \(K(p-1)\) negative entries. There are at most \(K(B-1)\) positive entries below \(p\), and at most
\[
                      \frac{KB(p-1)+2B}{p}
\]
positive entries at least \(p\). Adding the bounds gives at most \(4KB\), also for \(K=1\).

We process this entire residue in one supply. Write \(L\le4KB\) for its length and \(k\le K\) for its number of different values. Empty residues require only completion. A zero supply needs at most \(2BL\) entries, by the elementary insertion. We give a more efficient schedule for the rotation supplies of Section 3, keeping their notation and allowing any \(p,q\).

For each value \(t\), let \(c_t\) be its count and \(h_t\) its packet count as chosen in Section 3. With \(W=g-d+1\), we have \(0\le h_t-c_t/W<d\), so
\[
               |U-R|\le kdB+2B.
\]
Use the same phase of the \(u\)-sizes, defined by \((J-P)p\equiv R-U\bmod g\). Add
\[
                         |z|,\qquad z=\lfloor(R-U)/g\rfloor,
\]
correction steps to the list of packet changes. Each correction is \(g\) for \(z>0\), \(-g\) for \(z<0\). Their adjusted total \(U+zg\) lies in \((R-g,R]\). Treat each correction as one step for now. Take a positive step at a nonpositive current value and a negative step at a positive current value until one sign runs out, then finish monotonically. Starting at zero, the partial sums of this list lie in \([-2B,2B]\).

Build the actual \(v\)-walk as follows.

1. Begin with \(\lceil4B/p\rceil\) ordinary upward steps, reaching a height \(x\in[4B,5B]\).
2. Follow the list just constructed. For a packet, wait between zero and \(m-1\) ordinary steps until its required \(u\)-weight is reached, then take its step. Use a **single** successive stream of ordinary waiting increments from the periodic walk \(ip\bmod g\), started at zero and paused during all other operations. The cumulative effect of all waits so far always lies in \([0,g)\).
3. For each correction use a separate full period of \(m\) ordinary increments from the same zero-started periodic walk, changing one negative increment to a positive one for a positive correction, or one positive to a negative for a negative correction. Both signs occur. This produces the required total \(\pm g\) and moves the height, relative to the start of this period, by between \(-g\) and \(2g\).
4. The walk so far stays in \([0,13B]\), by adding the initial buffer, list partial sum, waiting contribution and any correction in progress. At the end of the list the height is at most \(9B\). Add \(r\) ordinary steps with \(\lceil10B/d\rceil\le r<\lceil10B/d\rceil+m\) so the total length has the prescribed phase. End at \(R\). This is possible by the same count and ordering of signs as in Section 3. Every correction period consisted solely of ordinary steps, so the final congruence still holds.

The number \(J\) of pairs of sizes satisfies
\[
 J\le 5B/d +mP+m|z|+12B/d
   \le 21B/d+2L/d+3Bk.
\]
Indeed \(mP\le 2L/d+gk\), and \(m|z|\le (kd+2)B/d+g/d\). Each pair has total size at most \(15B\), and this is also a bound for neighbouring sizes across pairs. Hence the number of candidates used is at most
\[
          315B^2/d+30BL/d+45B^2k \le 480 KB^2.
\]
The supply must also leave at most \(4B^2\) entries of extra room for the completion rule. Thus \(484KB^2\) entries are sufficient. At least \(1500K^2B^2-4KB\) entries were reserved on this side among at most \(3K\) supplies. One has the required capacity. This proves the theorem, with the same cut alignment as before.

The sharper schedule also gives the sufficient condition \(n\ge C' K B^{5/2}\) with an unspecified absolute \(C'\). Use the support lemma of Section 1. In Section 2 only \(K\) coordinates are needed, so there are at most \(2K\) different atoms after rounding, and \(O(K)\) groups of length at most \(4B\) after splitting repetitions. The number of supplies is also \(O(K)\). The cost \(O(B^{5/2})\) per group from Section 3 now gives this assertion directly.
