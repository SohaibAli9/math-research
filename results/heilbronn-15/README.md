# Heilbronn, 15 points in the unit square

**Partial result.** Search for a better lower bound. Global optimality is outside this experiment.

## Screening, 2026-12-14

The [record collection](https://math.tejstead.com/heilbronn/) asks us to “Place n points in a unit-area region such that the smallest triangle determined by any three points achieves the largest possible area, A(n).” Fix the closed unit square and n = 15. Every triple counts, including collinear triples.

The [square table](https://math.tejstead.com/heilbronn/square/15/) credits Nathan Sudermann-Merx (August 2026). The page prints 0.0212105410054906282998648191905. The [ladder](https://isitsolved.com/ladders/heilbronn) uses fewer digits. [The author’s data](https://github.com/spiralulam/heilbronn/tree/21eb39efa94f36ec7019e63ee97e52d0110f839b/best-known-configurations) classifies this as best known. The [mixed-integer study](https://arxiv.org/abs/2603.11107) and [optimization pipeline](https://arxiv.org/abs/2611.38364) distinguish numerical lower bounds from proofs of optimality. This is a bounded literature check. No priority claim follows from beating a finite decimal.

First verify the input, then search perturbed arrangements under signed area constraints. For the seed, use the nearly tight triangles to derive simultaneous equal-area equations and check the result against every omitted constraint. A small gain within the same arrangement is a refinement only. A competing configuration would require a fresh prior-art and symmetry check.

Input config_n15.json is copied from the commit above, alongside its MIT license. SHA-256 db55dbd9c8b9282791590c5e0c29fb35479438faede4cbb6ad8bca3bfbb1a48a.

## Evidence and replay

[Local bound and search results](RESULT.md) · [Audit](AUDIT.md) · [All trials](runs.json)

The [record holder's full decimal coordinates](https://math.tejstead.com/heilbronn/square/15/points.txt) are preserved in inputs/points.txt with their attribution. Use those coordinates for comparisons. The table header truncates their exact score after 31 decimal places.

From the repository root, the first two commands use only the Python standard library. The last two regenerate the certificates and search log using the locked dependencies.

```bash
D=results/heilbronn-15
python3 "$D/verification/test_checks.py"
python3 "$D/verification/verify.py"
python3 "$D/verification/bound.py"
uv run --locked python "$D/local.py"
OPENBLAS_NUM_THREADS=1 uv run --locked python "$D/search.py"
```

Search uses floating-point optimization, so candidates can vary by platform. The saved decimal coordinates are the input to all exact claims. The search seed is 20261214.

## Second campaign screening

Keep the same 15-point target and reference. To leave the local neighborhood, evolve the signs of oriented triangles. Include 15-point subsets of M. Beyleveld's 16-point configuration from the same MIT-licensed source (inputs/config_n16.json). Removing a point cannot lower the smallest area, so this is a useful control. Compare order types up to permutations and reflection, then check every retained score with integer determinants and the final witness with the separate fraction checker. A gain over a deletion alone does not establish a record.

[Campaign findings](evolution/RESULT.md) · [Verification notes](evolution/AUDIT.md) · [Grid witness](evolution/rational.json)

Run these from the root to check the saved candidates or rerun the search. The second command overwrites the campaign files. The grid reconstruction uses denominators identified on the initial run.

```bash
D=results/heilbronn-15
uv run --locked python "$D/check_evolution.py"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 uv run --locked python "$D/evolve.py"
```

[Modular follow-up](modular/README.md) examines whether the rational alternative can be improved by changing its underlying grid.

[Free relocation](relocation/RESULT.md) strengthens the replacement lower bound to nine for the rational alternative.

[15 and 16 points](extension/README.md) connects both constructions and checks replacements with closed area constraints.
