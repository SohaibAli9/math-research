# Two staircases with arbitrarily many zeros

**Theorem.** For integers \(a,u\ge0\), set \(n=2a+u+1\). There is a permutation \(\pi\) of \([0,n)\) whose sorted sums \(i+\pi(i)\) equal \(2i+e_i\) for the word
\[
           e=(a,a-1,\ldots,1,\ \underbrace{0,\ldots,0}_{u+1},\
                        -1,-2,\ldots,-a).
\]
In particular the stronger binary X-ray assertion holds on this family, even when both extremes of the deviation word are unbounded. The corresponding scores are \(d_i=i+e_i\). The first ballot in the associated unit profile ranks smaller scores first.

We use the undirected formulation also used in [the xRayLean note, Section 2](https://raw.githubusercontent.com/JD-Jones-ASES/x-ray-lean/main/PROOF.md). We need pairs of endpoints from \([0,n)\), one per prescribed sum, with each vertex used exactly twice. A loop uses both incidences at its vertex. Each component of the resulting multigraph is a cycle, possibly a loop or two parallel edges. Direct the cycles consistently to obtain the desired permutation. This argument also applies to auxiliary lists with repeated sums.

## 1. Interior pairs

The case \(a=0\) is the identity. Otherwise let
\[
       \eta=\begin{cases}0 & a\text{ odd},\\1 & a\text{ even},\end{cases}
       \qquad h=a+\eta=2t+1 .
\]
For \(0\le j\le t\), define
\[
       S_j=\{0,2,\ldots,2j\}\ \cup\
                    \{2j+1,2j+3,\ldots,2t-1\}.
\]
An empty range contributes nothing. In arithmetic modulo \(h\) this is the translate of \(S_t\) by \(2j+1\). Since \(-S_t=1+S_t\) modulo \(h\), the reflected set \(u-S_j\) is \(S_k\) provided
\[
                         2(j+k)+1\equiv u\pmod h.
\]
We can take \(j+k\) to be the unique representative in \([0,2t]\) of \((u-1)/2\) modulo this odd \(h\), and split it into two numbers in \([0,t]\).

For each \(i=a,\ldots,a+u\), take the pair
\[
       (i-r_i,i+r_i),\qquad
       r_i=\begin{cases}
                a & (i-a)\bmod h\in S_j,\\
                \eta & \text{otherwise}.
            \end{cases}
\]
The sums are the required central even values. Reflection of every rank \(x\) to \(n-1-x\) gives the same recipe with phase \(k\).

## 2. Boundary counts

Write \(I_s=\{0,\ldots,s-1\}\) and use multiset addition and subtraction for endpoint counts. For a phase \(S\) put
\[
    L(S) = I_{a-\eta}+I_{a+\eta}
              +\sum_{b\in S}(\{b+a-\eta\}-\{b\}).
\]
We claim that the counts still required after the interior pairs are **exactly** \(L(S_j)\) plus the reflection of \(L(S_k)\). The two contributions may overlap, including when the middle has only one position.

First use only the shorter radius \(\eta\). The intervals of used endpoints are then \([a-\eta,a+u-\eta]\) and \([a+\eta,a+u+\eta]\), so the assertion holds without the phase adjustments. A switch of center \(a+b\) to radius \(a\) changes the **required** counts by
\[
   \{b+a-\eta\}-\{b\}+\{b+a+\eta\}-\{b+2a\}
          = F(b)-F(b+h),\qquad F(b)=\{b+a-\eta\}-\{b\}.
\]
For a selected residue \(b\in S_j\), sum this identity along \(b,b+h,\ldots\) up to \(u\). The last negative term is \(-F(u+h-b')\), with \(b'=(u-b)\bmod h\). This is the reflection of \(F(b')\) about \(n-1=2a+u\). When \(b>u\), the two terms cancel since \(u+h-b'=b\). Thus the formula accounts for all interior pairs even when a residue has no center in the finite interval.

## 3. Realizing a boundary

It remains to partition \(L(S_j)\) into pairs with sums \(a,a+1,\ldots,2a-1\). The upper boundary will then follow by reflection. One copy of \(I_a\) can be separated from \(L(S_j)\). If \(\eta=0\), it is the unchanged first copy. If \(\eta=1\), the phase contains 0 and the replacement of 0 by \(a-1\) supplies the last member missing from \(I_{a-1}\). In either case the remaining multiset is
\[
 Y=(I_h\setminus S_j)\quad\uplus\quad
      \{b+a-\eta:b\in S_j,\ b\ge\eta\}.
\]
The symbol \(\uplus\) retains multiplicities.

We need a permutation \(f\) of \(I_a\) with the sorted sums \(i+f(i)\) equal to the sorted list of \(Y-1\). Indeed, once given this permutation, take the boundary pairs
\[
                      (i,\ a+f(a-1-i)-i)\qquad(0\le i<a).
\]
The first endpoints are \(I_a\). The second endpoints are \(Y\) by setting \(s=a-1-i\) and writing them as \(s+f(s)+1\). The sums \(a+f(a-1-i)\) give exactly the required interval.

For completeness, the sorted list of \(Y-1\) has deviations from \(0,2,\ldots,2a-2\) equal to
\[
               0^j,\quad 1^{t-j},\quad 0^{j+1-\eta},\quad (-1)^{t-j}.    \tag{1}
\]
Here exponents count repetitions. To check this, the first part of \(Y\) consists of the \(j\) odd numbers from 1 through \(2j-1\), followed by the \(t-j\) even numbers from \(2j+2\) through \(2t\). The second part is obtained by adding \(a-\eta\) to the even elements of \(S_j\) starting at \(2\eta\), then to the odd elements starting at \(2j+1\). The two lists concatenate in increasing order with a possible tie. Subtracting one gives (1).

The following elementary operation produces (1), allowing a tie. From any permutation on \(m\) vertices form the undirected pairs \((i,f(i)+2)\), and add \((0,1)\) and \((m,m+1)\). Every vertex in \(I_{m+2}\) is used twice. The original sums have increased by two, and the two new sums are 1 and \(2m+1\). This places a deviation \(+1\) at the start and \(-1\) at the end of the given word, as a multiset of prescribed sums in that order. We may start at order zero, when the two added edges coincide. Start with the identity on \(j+1-\eta\) vertices, perform \(t-j\) operations, then prepend an identity block of size \(j\), translating the previous rows and columns up by \(j\). This gives \(f\) and proves (1) without an external existence hypothesis. These boundary pairs and their reflection complete the proof.

## 4. A regular profile with two consecutive blocks

**Consequence.** Suppose \(n=p+q+z=2h+1\), where \(p,q\ge1\) and \(z\ge\max(p,q)\). Then the three-level list with \(p\) copies of \(h-q\), \(z\) copies of \(h\) and \(q\) copies of \(h+p\) has a unit profile. For these multiplicities the condition on \(z\) is equivalent to Landau's endpoint inequalities for the two outer levels.

When \(p+q\le h+1\), a rotation of that length in the regular profile from [PROOF.md](PROOF.md) suffices. For \(g=p+q\ge h+1\), put
\[
    a=g-h-1,\quad w=2a+1=g-z,\quad u=q-w=z-p,\quad v=p-w=z-q.
\]
Thus \(q=w+u,\ p=w+v,\ z=w+u+v\), all with nonnegative \(a,u,v\).

Use three groups \(Q,P,R\) of sizes \(q,p,z\), with increasing ranks in ballot \(A\) in that group order. Ballot \(B\) uses increasing group order \(R,Q,P\). Inside \(Q\), use the permutation from the theorem with parameters \(a,u\) on the indices in \(A\)-order. Inside \(P\), use the reflection of the permutation for \(a,v\), reversing indices and complementing ranks. Inside \(R\), use the identity on the first \(u\) and last \(v\) positions and a rotation by \(a\) in the middle \(w\).

We check that the values \(A_i+B_i-h\) form a permutation of \(I_n\).

* In \(Q\) the offset before adding the two local ranks is \(z-h=-a\). By the theorem the output set is \(I_{w+2u}\) with the \(u\) entries \(a+1+2j\), \(0\le j<u\), omitted. Those entries come exactly from the first \(u\) positions of \(R\), where the offset is \(g-h=a+1\).
* Reflection gives the corresponding last \(w+2v\) outputs from \(P\) and the last \(v\) positions of \(R\). In fact reversing both full ranks exchanges the roles of the two outer computations. Equivalently the sum offsets within \(Q,P\) are \(-a\) and \(2q-a\), and \(2q-a=n-1+a-2(p-1)\).
* The middle of \(R\) supplies the remaining \(w\) consecutive outputs starting at \(w+2u\), since a rotation by \(a\) in \(2a+1\) positions gives all local sums \(a,\ldots,3a\).

Set \(C_i=3h-A_i-B_i\). This is a permutation. Constant total excludes unanimity and all scores are \(h\). Both \(A,B\) prefer every member of \(P\) to every member of \(Q\). Exchanging just these two adjacent groups on \(A\) therefore preserves all two-to-one margins and gives the announced scores.

The implementation and the independent comparison of endpoint counts are in `verification/staircase.py`. It constructs the actual ballots and checks every comparison.
