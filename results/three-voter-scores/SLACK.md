# Verifying bounded Landau slack for arbitrary lengths

**Theorem.** A largest prefix slack of at most 36 suffices for the binary X-ray assertion, with no bound on the length of the list. This is a computer-assisted result. Write
\[
 e_i=d_i-i,\quad H(k)=\sum_{i<k} e_i .
\]
Then \(e_{i+1}\ge e_i-1\). Landau says \(H(k)\ge0\), \(H(0)=H(n)=0\). Conversely, these conditions recover exactly the sorted score lists, since the first and last steps imply the endpoint bounds. We seek a permutation with antidiagonal sums \(2i+e_i\).

## The two finite sets of states

Fix a positive integer \(T\). The input after \(k\) letters is summarized by \((H(k),t)\), with \(t=e_{k-1}\), using \(t=0\) initially. Write \(\tau(M)=\max\{j\ge0:j(j+1)/2\le M\}\). From height \(h\) and last step \(t\), consider all next letters \(x\) in
\[
                        \max(-h,t-1)\le x\le \tau(T-h).
\]
Every list of maximum slack at most \(T\) obeys this restriction. In particular a positive next step forces a further rise by at least \(x-1,\ldots,1\) before the path can return to zero. A negative step \(-r\) has been preceded by a descent through at least \(-1,\ldots,-(r-1)\) after the last nonnegative step. Thus all steps have absolute value at most \(\tau(T)\). The new input state is \((h+x,x)\).

For the output, use the undirected formulation of [STAIRCASE.md](STAIRCASE.md). At each step we place a pair, possibly a loop, and use each integer at most twice. Fix a positive integer \(b\). At time \(k\), keep the counts of uses at the \(2b\) ranks
\[
                    k-b,\ k-b+1,\ldots,k+b-1.
\]
Treat every negative rank as already filled twice. All earlier ranks are required to be full, and later ranks are empty. This restriction can discard witnesses. A positive proof in this restricted model is sufficient. Initially the first \(b\) counts are two and the remaining counts are zero.

For letter \(x\), choose two offsets \(i\le j\) in \([-b,b]\) with \(i+j=x\), increment the corresponding counts without exceeding two, require count two at the departing offset \(-b\), then shift the window right by one. Offset \(b\) was empty before the step. The new undirected edge has sum \(2k+x\). The code uses two bits per count. The inequality on the counts before addition guarantees that no carry crosses a two-bit field. The bottom field is discarded only if full.

After \(k\) steps the \(2k\) nonnegative endpoints have sum \(k(k-1)+H(k)\). At height zero this is the minimum possible total, since at most two endpoints have any given rank. Attaining the minimum requires exactly two copies of \(0,\ldots,k-1\). Consequently the initial window is the only possible terminal one, and no separate upper-rank restriction is needed in the transitions. Orienting the resulting cycles gives a permutation. The sums are strictly increasing by the step inequality, so this also gives the ballot with lower scores ranked first.

## A finite induction certificate

A node consists of \(h,t\) and a nonempty finite set \(S\) of windows. For an input prefix at height \(h\) whose last letter is \(t'\), the node certifies that \(t\le t'\) and **every** window in \(S\) can be reached by some choices for that same input prefix. The choices may differ between windows. This is an existence proof for each whole word. It does not require making irrevocable choices without seeing the rest of the word.

Let \(N_x(S)\) be the union of possible successor windows under \(x\). For each stored node and each permitted \(x\) it suffices to have a stored node
\[
                (h+x,t'',S')\quad\text{with}\quad
                t''\le x,\qquad \varnothing\ne S'\subseteq N_x(S).
\]
Indeed the next letter permitted by the actual previous letter \(t'\) is also permitted by \(t\). This establishes the assertion for the longer prefix. A starting node at height zero with \(t\le0\) and the singleton initial window starts the induction. Every complete valid input therefore has a witness.

The search in `verification/slack.cpp` starts from \((0,0)\) and the singleton initial set. At the same height, a node with a smaller or equal last letter and a subset of windows can replace a node in the closure test. A newly generated node is omitted if already covered this way. Otherwise it replaces all nodes it can cover, then enters the queue. Each replacement preserves every obligation previously discharged by a deleted node. The search terminates because there are only finitely many nodes and the set of covered nodes strictly increases at each admission. A size or band limit causing an empty image would abort the run.

After the queue empties the program repeats the closure tests on all surviving nodes, using the same cached individual transitions. Every successful node at height zero must still have only the initial window. The independent small calculation checks the state and transition conventions without the packed bit fields.

## Relation to other bounds

A bound on \(\max H(k)\) limits every individual \(|e_i|\) by the triangular-number argument above. A bound on those individual deviations alone may still allow the maximum slack to grow without limit. For example, take any number of steps \(+1\), one zero, and equally many steps \(-1\). The [xRayLean results](https://raw.githubusercontent.com/JD-Jones-ASES/x-ray-lean/main/PROOF.md) cover several families of the latter kind. The present method has a different hypothesis.

## Verified parameters and use in the finite calculation

**Computer-assisted theorem.** Every sorted score list of any size with \(H(k)\le36\) for every \(k\) has a binary X-ray witness and therefore a unit profile. With \(T=36\) and \(b=10\) the [closure receipt](verification/slack.txt) records 172,431 sets and 356,930 obligations rechecked after termination.

For additional finite orders, `verification/crest.cpp` uses the ordinary strict-list recursion from [PROOF.md](PROOF.md) with one additional Boolean value recording whether \(H(k)\) has already exceeded \(T\). The subtree count is indexed by prefix length, total, last entry and this Boolean. A completed strict list belongs to that enumeration exactly when the flag is true. Once true, the ordinary subtree can be used without any more restrictions. Complementary reversal preserves maximum slack, so one member of each dual pair suffices as before.

The separate `verification/crest.py` counter works on step values rather than score values. For a self-dual list the first half ends at most at the mean, the rest is determined and the second half of the slack path retraces the first. Thus its maximum slack is reached on the first half. The script checks, for each order, the counts of higher-slack direct witnesses, their reflected partners, strict lists covered by the bounded-slack theorem, and the remaining lists with a proper tight cut. The latter use induction on the size. All high-slack assignments undergo the ordinary direct pairwise ballot test.
