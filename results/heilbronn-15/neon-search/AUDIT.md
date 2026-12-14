# Verification notes

We independently scored all 18 saved point files using the repository's rational verifier. All four saved exact fractions agree. No point file beats the respective published reference. [audit.py](audit.py) uses the full 15-point reference file and 7/341 for 16. The solver was rebuilt from source and its geometry and simplex self-test ran successfully. The archived time-bounded campaign was not repeated for verification.

The 16-point cube search used the reference for comparison. Its initial generator sampled four-vector shapes without seeding from the benchmark. The evaluation counter includes refinement steps. The 15-point search could restart from modified reference coordinates. Timings and numerical convergence do not establish priority, optimality or discovery without prior information.

The exact projection is a reconstruction of the numerical candidate. We corrected a coefficient in the second generator after the initial coordinate comparison failed. Equality and local maximality apply to the reconstructed set. Finite decimal files are approximations. The optimization routine selects candidate weights but is not needed to verify the integer certificate.

A fresh reviewer independently checked the 560 exact areas via the shoelace formula and rational bounds on √53, then recovered gradients by coordinate differences. They confirmed 62 tight triangles, 8 active walls, all 64 nonnegative combinations, maximum triangle mass 124.38093405889 and residuals below 6.485 × 10⁻¹¹. The checker uses a looser sufficient bound.
