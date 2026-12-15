# Record counts and commutative record partitions

**Both verdicts are partial.** Neither general conjecture is settled here.
The verification tier is `partial-result`.
The results concern Conjectures 6.13 and 6.8 of Adrián Lillo and
Mercedes Rosas, [Record partitions determine rooted forests: a Hopf-algebraic approach](https://arxiv.org/abs/2612.18870v1).
No counterexample to either question was found. There is no formal verification.

A vertex is a record when its label is the maximum on its root path.
Cutting above nonroot records gives blocks of sizes $\lambda(L)$.
Write $Q_F(t)=\mathbb E\,t^{\mathrm{rec}(L)}$ and
$R_F=\mathbb E\,p_{\lambda(L)}$. Then $Q_F=R_F|_{p_i=t}$.
The degree of $Q_F$ is the forest order $n$, so the polynomial in
6.13 is equivalently $n!Q_F$.

## Main results

| Question | What the results establish |
|---|---|
| 6.13, arbitrary multiplicities | $Q$ distinguishes forests mixing all 20,247,374 tree types through order 20 with arbitrary paths, center-rooted stars and end-rooted paths with one added leaf. There is no bound on total order. [Factor argument](PROOF.md#15-mixing-the-finite-and-infinite-component-families) |
| 6.13, connected trees | Replacing a collection of child branches totaling at most 19 vertices by a different collection of the same order changes $Q$, at any vertex and in any common exterior. [Replacement proof](PROOF.md#8-replacing-subforests-anywhere-in-a-tree) |
| 6.13, explicit classes | $Q$ distinguishes connected trees with at most two leaves within that class. It is also injective within the class of trees of height at most three. [Two leaves](PROOF.md#3-connected-trees-with-at-most-two-leaves) and [three levels](THREE_LEVELS.md) |
| 6.8, four levels | Every tree of height at most four, counting vertices, is distinguished from every rooted tree. The same holds for forests of such trees. [Combinatorial proof](FOUR_LEVELS.md) |
| 6.8, fixed branch bound | For each fixed $K$, only finitely many exceptional tree orders are possible if each root branch has at most $K$ vertices. The proof gives a terminating search for a cutoff, with no numerical estimate. [Analytic proof](EVENTUAL.md) |
| 6.8, explicit all-orders bound | $R$ detects a change to any number of branches of order at most eleven at one vertex, regardless of the surrounding tree or total order. [Pattern argument](PROOF.md#12-detecting-arbitrary-numbers-of-branches-of-order-at-most-nine) and [extension](PROOF.md#16-extension-to-branches-of-order-eleven) |

The four-level and eventual results need no enumeration. The numerical
component, replacement and branch bounds have executable certificates.
There is also an [eventual result for 6.13](PROOF.md#11-large-trees-from-an-independent-collection-of-branches)
for any fixed finite list of independent branch types.

The main obstruction to a local counterexample is especially simple.
Keeping the threshold $x$ gives a complete bivariate invariant by
Eisenstein's criterion. For any two different fixed subforests, the
first differing coefficients at $t=0$ and $t=1$ restrict the size of
the surrounding tree and the number of ancestors to finite lists.
The unrestricted conjectures allow the differing part itself to grow.

## Replay

From this result directory, the standalone check needs only Python.

```bash
python3 verification/verify.py --through 8
python3 verification/verify.py --forest '(()())()'
python3 verification/structural.py
```

The first command checks all 12,148,326 labelings of all 486 forest
shapes through order eight, including 200 trees and the empty forest.
Parentheses enclose the children of one tree and juxtaposition means
disjoint union. The example is a three-vertex star and a singleton.

The larger checks use C++17, Python 3.13 and the locked python-flint
environment. The manual runner puts its binaries, cache and generated
lists outside the repository. Set the environment variable
`RECORDS_DATA` to select another data directory.

```bash
bash verification/run.sh quick
bash verification/run.sh full
```

The quick replay covers the main methods on small inputs. The full
replay includes the order-eleven extension and recomputes the larger
certificates. Allow roughly two hours on a comparable machine.
[Audit and receipts](AUDIT.md) describes the exact scope, data paths,
resource use and independent tests. [Screening](SCREENING.md) records
the statements, prior-art search and original verification bounds.
The authors' finite checks and the separate question about expected
bonsai counts are not treated as original discoveries here.
