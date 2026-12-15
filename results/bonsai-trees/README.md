# Expected bonsai counts do not determine a rooted tree

**DISPROVED.** For every integer $k\ge 0$, there is an unrooted tree on $134+18k$ vertices with two adjacent choices of root that give nonisomorphic rooted trees and exactly the same expected counts of bonsai trees of every order. A second construction extends this to every order $n\ge164$ congruent to 2 modulo 6. The smallest example given here has 134 vertices. No minimality is claimed.

This refutes [Conjecture 6.9, p. 20](https://arxiv.org/pdf/2612.18870v1#page=20) of Adrián Lillo and Mercedes Rosas, [*Record partitions determine rooted forests: a Hopf-algebraic approach*](https://arxiv.org/abs/2612.18870v1), submitted 11 December 2026. A bounded search found no prior resolution. See [the source and screening notes](SCREENING.md). The authors report checking all rooted trees through order 26.

**Verification tier.** `formal-complete` (Lean 4 kernel-verified, zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only; see [FORMALIZATION.md](FORMALIZATION.md) and [`lean/Bonsai69/`](../../lean/Bonsai69/)). Also independently audited by Claude Opus 5.5 ([OPUS_AUDIT.md](OPUS_AUDIT.md), 74/74 checks passing in [opus_independent_audit.py](verification/opus_independent_audit.py)). No external human referee has reviewed it yet.

Read the [three-page proof with a diagram](PROOF.pdf) or the [Markdown proof](PROOF.md).

## The question

Give the vertices of a rooted tree a uniformly random permutation of $1,\ldots,n$. A vertex is a record when its label is larger than every strict ancestor's label. Delete the parent edge of every nonroot record. Write $N_m$ for the number of resulting components with $m$ vertices, and $E_m=\mathbb E[N_m]$. Conjecture 6.9 asks whether agreement in every $E_m$ implies rooted isomorphism.

## Why equality occurs

The [proof](PROOF.md) arranges nine forests in three rows. Taking one entry from each row and column gives six choices, divided by permutation parity into two groups of three. Each entry occurs once on each side, and a determinant identity cancels all contributions below the two roots. Join the roots by an edge. Switching which endpoint is the root now gives the following difference of the expected-count generating polynomials.

$$
 z^5(z-1)^4 \int_0^1
 p^8(1-p)^8\big(1+p(1-p)z\big)(1-2p)\,dp.
$$

Replacing $p$ by $1-p$ reverses the sign, so every coefficient vanishes. The two rooted trees have different root-cluster polynomials, and a local comparison also separates them.

## Reproduce the 134-vertex example

Run these commands from this directory. Python 3.10 or later suffices, using only the standard library.

```sh
python3 verification/verify.py
python3 verification/audit.py
python3 verification/identity.py
```

- [witness.json](verification/witness.json) describes one tree. Join each $i>0$ to `parent[i]`. Use vertex 0 or 67 as its root. The $-1$ at index zero is a sentinel.
- [expectations.tsv](verification/expectations.tsv) gives all 134 common rational expectations. Examples include $E_1=1831/140$, $E_{134}=1/134$ and $\sum_m E_m=1039/35$.
- [verify.py](verification/verify.py) builds the two trees, computes both vectors with `fractions.Fraction`, and checks its recurrence against all 257,511 labelings of all 85 rooted tree shapes of orders 1 through 7.
- [audit.py](verification/audit.py) starts from only the parent list. It tests rooted nonisomorphism, independently compares the binomial moments via unions of paths, then inverts them and checks every entry in the table.
- [identity.py](verification/identity.py) expands the two infinite constructions over a polynomial ring with arbitrary input symbols, then integrates term by term.
- [AUDIT.md](AUDIT.md) gives the author-side checks, limitations, and receipts; [OPUS_AUDIT.md](OPUS_AUDIT.md) gives the independent cross-provider audit (Claude Opus 5.5) and [opus_independent_audit.py](verification/opus_independent_audit.py) is its independent verifier written from scratch. [RESULT.md](RESULT.md) collects related reconstruction results and constructions that almost give equal vectors.

The example separates the first moments from the distribution of the total record count $R$. In the 134-vertex example the two values of $\mathbb E\binom R3$ differ by $-1/360360$ in the indicated root order. Thus neither the total-count law nor the joint component-count law coincides. This leaves Conjectures 6.8 and 6.13 unresolved.
