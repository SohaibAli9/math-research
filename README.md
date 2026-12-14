# Math research

Reproducible experiments and checked results on open mathematical problems.

## Reviewed results

No results promoted yet. Exploratory work lives on the research branch.

## Active research

- [Combined four-cube manuscript](results/cube16/manuscript/paper.pdf) · research draft · both theorems with executable supplement

- [The corner-constrained four-cube](results/cube16/CORNER.md) · computational-audited · unique quadratic optimum

- [The four-cube optimum](results/cube16/PROOF.md) · computational-audited · 7/341 for every real affine image, with equality characterized

- [Quadratic 16-point projection](results/heilbronn-15/neon-search/QUADRATIC.md) · computational-audited · strict local maximum within 1/250

- [Shoal review package](contributions/shoal-99/README.md) · local draft · clean replay of PR 99 and independent overlap checks
- [16-point search](results/heilbronn-15/deletions/RESULT.md) · partial-result · deletion, relocation and line crossing

- [Beyleveld overlap bounds](results/heilbronn-15/extension/OVERLAP.md) · partial-result · uniqueness with nine retained points, improvement requires ten replacements
- [15- and 16-point optima through class five](results/heilbronn-15/extension/RESULT.md) · partial-result · exact local certificates and modular scan

- [How much of the grid can an improvement keep?](results/heilbronn-15/relocation/RESULT.md) · computational-audited · exact packing counts for seven and eight anchors

- [Modular grid search](results/heilbronn-15/modular/RESULT.md) · partial-result · restricted optimum for four area classes

- [Heilbronn, 15 points](results/heilbronn-15/README.md) · partial-result · local upper bound and reproducible search

## Workflow

1. Screen the precise claim against primary sources and record what would count as progress.
2. Write an exact verifier and adversarial tests before searching.
3. Save the input provenance, locked environment, commands, seed and certificate for each run.
4. Separate the argument in RESULT.md from the checks and open objections in AUDIT.md.
5. Require a fresh independent review before promoting a scoped package to main. Log promotions, corrections and withdrawals in HISTORY.md.

Use results/<slug>/ for each problem. Distinguish partial results, independently audited computational or written results, and formal proofs. A successful search only establishes what its certificate verifies. Credit the original construction when refining a published example.
