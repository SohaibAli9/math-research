# Exploratory record

None of these probes is an input to the sharp modulo-four or uniform degree-bound checkers in the sibling verification directory.

## Starting points

1. A longest-path collision leaves $a_i+a_j+2e_{ij}$ for an undirected backtrack. A backtrack is not a simple cycle. Absorbing every vertex label by halving works for odd moduli. For even moduli, an odd label at every vertex can also be handled by subtracting one uniformly and adding one to every edge. Mixed parities must be retained. The candidate search does this.
2. [frontier.py](frontier.py) and [states.py](states.py) implement an early path-system model. The latter closes a reduced modulo-three calculation with 45 distinct keyed states. The proof package uses an explicit traversal with 234 visits for this control and two independent programs.
3. [symbolic.py](symbolic.py) explores integer equations for a weaker initial collection of degree and rank rules. Keeping only caps up to three can leave an open branch after two multi-hit steps. [phase.py](phase.py) follows one associated family after allowing marks through cap four. [shield.py](shield.py) tests for rooted three-arm trees with path alternatives outside them. A surviving partial assignment in these experiments is not a graph with the minimum degree required for a counterexample.
4. [abelian.cpp](abelian.cpp) and [linear.hpp](linear.hpp) are development versions for exploring altered rank thresholds. Replacing $t_s=2s-3$ by $2s-4$ increases the symbolic search substantially. A bounded attempt did not certify the latter. The checked uniform calculation uses neither the odd-order-only simplification nor memoization. The separate [uniform proof](../UNIFORM.md) includes the order-two escape that prevents arbitrarily long chains with two-torsion labels.

## Four-leaf test

At a reverse prefix $H$, take four terminals with degrees strictly less than the proposed final minimum degree. Future vertices contain the interior of a tree with these four leaves. Start each as a one-vertex component with a designated tip. Whenever a newly added vertex hits at least one tip, attach it to the hit tips and replace them by the new tip. If another tip is untouched, the new degree is bounded by the degree of that untouched tip. All current tips therefore have degrees below the final minimum until one addition joins all the remaining components. The tree uses only edges chosen by this procedure.

Write $R_{ij}=A\setminus P_{ij}$. The negative of the weight of the outside tree path between leaves $i,j$, excluding the two leaves, has to lie in $R_{ij}$. For four leaves the three sums of the two opposite-pair path weights have at least two equal values. This follows by adding the four leaf-leg weights and examining the common central segment of the tree. If there is a single central branch vertex all three sums are equal. Consequently the three sumsets
\[
 R_{12}+R_{34},\qquad R_{13}+R_{24},\qquad R_{14}+R_{23}
\]
cannot be pairwise disjoint. If the branch vertices are distinct, say the split is $12$ versus $34$, the negative sum on that split must also avoid both total-weight sets of the other two disjoint matchings in $H$. This is because either such matching closes with the disjoint outside paths into a simple cycle. The test can prune some cases but was not used for the reported degree bounds.

## Last two missing weights

The primary [two-residue note](../TAIL.md) proves the order-two subcase analytically. [tail.py](tail.py) tests a relative degree calculation for small numerical moduli. [gain.cpp](gain.cpp) explores an arbitrary group with two omitted residues $0,t$. It represents paths using the special edge by translates of $A\setminus\{0,t\}$ and other paths by ordinary linear expressions. A nonempty intersection of omitted sets can be tested using two possible candidates. Branches with $2t=0$ can generate repeatedly extended chains, which motivated the analytic subcase.

[holes.cpp](holes.cpp) experiments with recording only coefficients of $t$. A special edge represents all alternatives with the two omitted weights. Ordinary paths through either of its original ends can be left out of the lower bounds. For a surviving extension the gains relative to the first hit must be differences of omitted values from pairs to a third terminal. If a retained hit moves to an intermediate vertex, the new label likewise has only a few candidates. The experiment explores how much information this retains. Arbitrary projection to only the first four or five low-cap terminals in this model yielded extinction of the tracked list. Extinction disproves a proposed invariant, not Diwan's conjecture.

Exploratory flags, stop limits and partial branches are intentionally kept outside the certified calculations. No unresolved search is a proof.

The final methods are in [TAIL.md](../TAIL.md), with a direct proof for the order-two gap, an integer coefficient bound and a second symbolic exhaustion for the other gaps. The [numerical probe](five.cpp) also explores whether the order-five threshold can be lowered further than the certified run. A limit, or loss of the remaining terminal list in a projection, is an inconclusive outcome.

## Why rooted length arguments need more information

[Gao, Huo, Liu and Ma, Theorem 3.1](https://arxiv.org/abs/1904.08126) give a strong path-length theorem for a graph rooted at two vertices. Replacing the length condition with the same number of distinct weights in an unrestricted larger group fails. For example take $K_4$ without the edge between the roots, assigning weight one to all four edges from a root to a nonroot, zero to the remaining edge and zero to all vertices. Both nonroots have degree three. All paths between the roots have weight two. The triangles have weight two and the quadrilateral has weight four. This is zero-free modulo five. Any inductive application of a rooted statement must therefore retain additional hypotheses.

A further failed shortcut is to demand rank four between vertices of degree at most four at an early prefix independently of the size of the group. In the complete graph on five vertices put vertex labels $(0,0,-1,0,-1)$. Put label zero on edges $01,03$ and one on all others. It is zero-free modulo five and every pair has at most three path weights. The [rank probe](rank4.cpp) encountered exactly these labels. A simulation may drop all its marks on one further common hit, which only refutes this stronger intermediate claim.

## Later developments

The order-five calculation became a proof by retaining a larger list whenever the preferred four-position projection failed. The extra three-position trials are optional, as demonstrated by an uncapped full replay with those trials disabled. At order six a separate positive-certificate checker directly verifies every retained row, eliminating the need to trust the search strategy. See [SHARP5.md](../SHARP5.md) and [SHARP6.md](../SHARP6.md).

[translate.cpp](translate.cpp) explores a putative two-rank improvement for a general path-weight set. The [restricted translation lemma](../STEPS.md) closes sets with no nontrivial shift replacing just one value. An interval can still defeat the more ambitious local simulation. [relations.py](relations.py) and the coefficient experiments study the exceptions at three omissions. The proof obligations are set out in [THREE.md](../THREE.md).
