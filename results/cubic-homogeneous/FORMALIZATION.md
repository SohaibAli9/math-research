# Kernel-checked part

**Scope.** The seven negative examples are proved impossible for any
colour type in a standalone Lean incidence-list model. Each list
is also proved simple, cubic, connected and connected after deletion
of each edge. The formal bound lemma shows that any threshold in
the corresponding row-model version of Problem 5.2 is at least 22.
The earlier prism obstruction is checked with the subdivision's
neighbourhood exempt.

This is a partial formalization. The Lean files do not prove the
two general conjectures, certify generation of the large census,
formalize the special-class proofs, or translate the incidence-list
model to Mathlib's SimpleGraph. There is no claim of a completed
entry in the [Formal Conjectures repository](https://github.com/google-deepmind/formal-conjectures/blob/9bcc9b619788fd8cc98b530b208f708f0d0e7244/FormalConjectures/Arxiv/2511.02892/HomogeneousColouring.lean).

## Statements

* [Checker.lean](verification/lean/Checker.lean) treats a row as
  a centre and three neighbour indices. Two says that membership
  in this neighbourhood's colour set is equivalent to equality
  to one of two distinct colours. Star adds the three properness
  inequalities. The lemma two_iff proves the exact pair
  characterization. The theorem sound proves that an accepted
  tree of forced merges, with literal contradictions at its leaves,
  rules out every assignment. The label type is arbitrary and
  requires no decidable equality.
* [Graph.lean](verification/lean/Graph.lean) checks that the centre
  list is precisely 0 through n-1, that each list of three neighbours
  has distinct in-range entries, and that each edge has a reverse
  incidence and no loop. Connectivity is reachability from zero.
  Each step is an actual edge, excluding either orientation of the
  deleted edge. Theorem certified_robust proves this reachability
  for the whole graph and after each deletion, using a collection
  of spanning trees with no common edge. Omitting (0,0) tests the
  full graph because loops are absent.
* [Examples.lean](verification/lean/Examples.lean) supplies the seven
  explicit row lists, the contradiction trees, and the spanning
  witnesses. The colourings are functions on the natural numbers.
  Only the listed vertices are observed. Any assignment on the
  finite vertex set extends to all natural indices by repeating
  the colour at zero. The order-22 threshold lower bound is
  bound_at_least_22. For the prism only vertices 0 through 5
  carry rows, and vertex 6 represents the common outside neighbour
  of the two ports.

[certify.py](verification/certify.py) regenerates the source
deterministically from the named constructions. The generator is
outside the trusted proof. An incorrect proof tree, missing branch
or invalid spanning witness is rejected by the formal checker.
Comparing the row lists to the intended graphs is still a separate
specification check. The Python suite checks correspondence with
the graph6 examples and the standalone constructions.

## Reproduction

The [local replay transcript](verification/lean/replay.txt) records
the kernel run and the axiom reports. The [upstream toolchain](https://github.com/google-deepmind/formal-conjectures/blob/9bcc9b619788fd8cc98b530b208f708f0d0e7244/lean-toolchain)
used here is Lean 4.33.1, commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
The [Linux x86-64 archive](https://github.com/leanprover/lean4/releases/download/v4.33.1/lean-4.33.1-linux.tar.zst)
had SHA-256
`890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`.
Only Lean's standard distribution is required. With lean and
leanchecker of that version on PATH, use

```bash
D=/root/data/math-research/cubic-homogeneous
export PATH="$D/lean-4.33.1-linux/bin:$PATH"
bash verification/check-lean.sh "$D/lean-final"
```

The [build script](verification/check-lean.sh) first checks that
the generated source matches the constructions, then builds all
three modules with warnings treated as errors. It checks the
nineteen axiom reports. The theorem two_iff uses propext, and the
others report only propext and Quot.sound. All finite proof terms
use kernel reduction. The last step replays the module and its
imports in a fresh kernel environment. This checks proof terms
again in the same proof assistant. It is not a review of the
translation from the original question.
