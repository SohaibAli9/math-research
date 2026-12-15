# Diwan, Question 2

**Gate, 2026-12-15 UTC.** I found no full proof or counterexample in the material checked below. This is a bounded search. There is recent prior work on small moduli.

## Target

Ajit A. Diwan, [Cycles of weight divisible by k](https://arxiv.org/pdf/2407.01198v1#page=14), July 2024, Section 4, Question 2, p. 14, transcribed from the [TeX](https://arxiv.org/e-print/2407.01198).

> Is it true that every $\mathbb{Z}_k$-weighted undirected graph with minimum degree $k+1$ contains a zero cycle?

The target is the finite simple undirected version for every integer $k\ge 2$. Give every vertex and every edge an arbitrary integer label. Count each vertex and each edge on a simple cycle exactly once and reduce the sum modulo $k$. Cycles have length at least three. In [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/3a3a61331eab83e486ac09b943742b60496a16e5/FormalConjectures/Arxiv/2407.01198/CyclesOfWeightDivisibleByK.lean), `exists_cycle_weight_dvd` has the open tag and a `sorry`. Its `cycleWeight` uses the tail of the vertex list and all edges. Labels on nonedges do not enter. This matches the cyclic group question. The empty graph has minimum degree zero in this convention.

The downloaded v1 PDF, decompressed TeX, and raw Lean file have SHA-256 digests, respectively,

```
b4c998ee3c97515f4611a3ad8e1800281a6c566e9c8be11cdce4b50ec7c9bbb9
0449bbc399c7fac5b4b5e70d2cb0d5a93e0c0bb77a412902a8f4451303c4c6da
4bb96ae817d2b1b1364e7750839831f92f985cdcc8eec1cb9d28a1ef5558f15f
```

## Prior work and scope

* [Diwan, Section 3, Theorem 2](https://arxiv.org/pdf/2407.01198v1#page=10) proves sufficiency at $2k-1$ for any finite abelian group of order $k$. This covers $k=2$. Section 4 gives zero-free examples $K_{k-1}\vee T$ for each nontrivial tree $T$ at degree $k$.
* [Campbell, Gollin, Hendrey and Steiner, Theorem 1.1](https://arxiv.org/pdf/2406.19855v2#page=1) treats complete digraphs over odd-order groups. It announces the even-order extension. A directed two-cycle is allowed. Bidirecting a single undirected edge $uv$ and charging the tail vertex gives backtrack sum $w_v(u)+w_v(v)+2w_e(uv)$, which can vanish. Even the announced extension does not imply the minimum-degree statement. Diwan's own Corollary 1 for undirected complete graphs uses $k+1+2\Omega(k)$ vertices.
* [OpenAlex citation query](https://api.openalex.org/works?filter=cites:W4400337704&select=id,title,doi,publication_date) returned four records, although the work page gave a count of five. [Luo, Ma and Zhao](https://arxiv.org/abs/2601.13552) treat cycle lengths, [the ITCS paper](https://doi.org/10.4230/LIPIcs.ITCS.2025.5) treats walks, [the EFX paper](https://arxiv.org/abs/2607.27455) treats rainbow cycles, and [Sivashankar, Section 1.3](https://arxiv.org/pdf/2608.14515) explicitly distinguishes the open undirected bound from his regular digraph results. Semantic Scholar's API returned HTTP 429. Web and arXiv literature searches included the title, identifier, author plus zero-sum cycles, minimum degree, weighted undirected graphs, counterexamples, and the even-order sequel, with 2025 and 2026 follow-ups. No matching OEIS or Mathlib result surfaced.
* **Prior small-modulus proof.** [Lucas Daniel Flowers, December 13, 2026](https://github.com/lflowers01/cycles-weight-divisible-by-k/blob/773e6c906b131b36ee17c635c7cdf516c23e1d8c/paper/cycles-weight-divisible-by-3.md) supplies a manuscript and Lean code for $k=3$ with arbitrary weights and $k=4$ with **all vertex weights even**, as well as a deficit induction and a description of its stalls. I treat these as prior work and did not rebuild the Lean project. GitHub searches included `2407.01198`, `arxiv-2407.01198`, `exists_cycle_weight_dvd`, `exists_cycle_weight_dvd_four` and [the upstream issue](https://github.com/google-deepmind/formal-conjectures/issues/10019). 
* [Left to Solve](https://lefttosolve.com/p/arxiv-2407.01198) tracks a stronger finite abelian group version. Its reduction has open hypotheses. Its [research notes](https://lefttosolve.com/p/arxiv-2407.01198/agent.txt) report earlier small-graph searches including $K_6$ and $K_{5,5}$ modulo four and $K_7$ modulo five. These are leads only. [certXiv](https://certxiv.org/abs/arxiv:2407.01198) lists the problem as open in its index. Queries used Diwan, the identifier, weight divisible, and the Lean name. I scanned the [Palomar math.CO archive](https://data.palomar-registry.org/subjects/arxiv/math.CO/2026.json) through December 14, 108 daily pages with 1,213 records, and [200 recent entries](https://data.palomar-registry.org/recent.json) by title, abstract and metadata for Diwan, the identifier, name, weighted cycle, weight divisible and zero-sum variants. No resolution appeared. Registry coverage can lag.

## Significance, boundary and attack

A positive answer would identify the sharp degree threshold and give Diwan's edge-count corollary by peeling vertices of degree at most $k$. A negative answer needs one admissible cyclic-group instance with **every** simple cycle nonzero. A bound for selected moduli, parities, graph classes or finite orders is partial.

First build a deterministic certificate verifier with independent cycle checks and positive and negative controls. Then search arbitrary weights by exact finite-domain backtracking with modular normalizations, retaining odd vertex residues when $k$ is even. In parallel with the search, analyze path-weight growth in Diwan's induction, especially the first and last transitions that can stall. Check any proposed strengthening against the sharp join examples and small weighted configurations.
