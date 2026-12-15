# Math research

Reproducible experiments and checked results on open mathematical problems.

## Reviewed results

Promoted to `main`:

- [Kourovka Notebook Problem 20.52 (D. MacHale)](results/kourovka-20-52/) · disproved · computational-audited + independent audit (`m = 16,384` impossible; all other powers of two realized)
- [Kourovka Notebook Problem 20.51 (D. MacHale)](results/kourovka-20-52/) · proved · computational-audited + independent audit (every odd `t > 3` realized by an odd-order non-abelian group)
- [Lillo and Rosas Conjecture 6.9 (arXiv:2612.18870v1)](results/bonsai-trees/) · disproved · written-audited + computational-audited + independent audit (134-vertex tree with two adjacent rootings and infinite family)

## Active research

- [Diwan weighted-cycle conjecture (arXiv:2407.01198)](results/diwan-cycles/README.md) · partial-result · uniform `2k - 3` bound (`2k - 4` odd `k >= 7`) and sharp `k + 1` for abelian groups of order `<= 6`
- [Lillo and Rosas Conjectures 6.13 and 6.8 (arXiv:2612.18870v1)](results/bonsai-records/README.md) · partial-result · multiplicative independence through order 20 and low-height reconstruction
- [Karpov and Karabekyan Conjecture 1 (arXiv:2612.15764v1)](results/three-voter-scores/README.md) · partial-result · verified through `n = 30` plus infinite families
- [Luzar and Sotak Problems 5.1 and 5.2 (arXiv:2511.02892)](results/cubic-homogeneous/README.md) · partial-result · structural partial results on cubic 2-homogeneous colourings
- [Quandle orbit series tree (arXiv:2612.03141)](results/quandle-ost/SCREENING.md) · screening · paused after initial screening
- [Prior-art stops](results/lm-rulers/README.md) · stopped at prior-art gate (`lm-rulers` and `txgraffiti-3` already resolved in 2026)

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
