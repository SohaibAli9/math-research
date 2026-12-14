# The corner case for affine images of the four-cube

**Computer-assisted proof · 15 December 2026**

We restrict the [four-cube problem](PROOF.md) by requiring a corner. Neon suggested testing the positive chart against the [quadratic candidate](../heilbronn-15/neon-search/QUADRATIC.md) using a slightly smaller rational threshold. The earlier literature screening applies. No priority claim is made.

## Theorem

Among real affine images of the sixteen binary four-cube vertices in the closed unit square with **at least one image at a square corner**, the maximum minimum area is

    A = (181 − 24√53) / 308 ≈ 0.02038104758853104.

The maximizing image set is unique up to square symmetries. This is a separate constrained optimum. Arbitrarily small perturbations of the unrestricted cube optimum can give scores strictly between A and 7/341.

## Reduction to one sign

As in the [main proof](PROOF.md), a positive score forces four nonzero, pairwise nonparallel columns. Reflect the square and complement bits to send the chosen corner to the origin and give it label 0000. Each column is now itself a point in the square, with nonnegative components.

Replace x by x − λy, with λ the smallest x/y over columns with positive y. All columns remain nonnegative and one is vertical. The horizontal span is their sum of horizontal components, so decreases strictly if λ is positive. Now replace y by y − μx, taking the smallest y/x for positive x after the first shear. The vertical column remains vertical, and a different column becomes horizontal. The same strict decrease holds for the vertical span when μ is positive. Both operations preserve areas.

Normalize each span to one, increasing the score strictly unless both original spans were one and both shears zero. Reorder the columns. We are in the first chart of the main proof with e = d, with no rationality restriction.

## Equality configuration

Put z = √53 and form all sixteen subset sums of these vectors.

    U = ((714 − 70z)/308, 0)
    V = (0, (352 − 22z)/308)
    W = ((224 − 28z)/308, (33z − 143)/308)
    T = (1,1) − U − V − W.

They include (0,0) and (1,1). The [quadratic certificate](../heilbronn-15/neon-search/QUADRATIC.md) verifies all 560 areas in the field of numbers a + b√53 with rational a,b. Exactly 62 attain A. The same certificate proves strict local maximality against arbitrary displacements of the points of coordinate radius at most 1/250. Briefly, for a displacement of maximum coordinate r, the error beyond the linear term in an oriented area is at most 2r². Orientation cannot reverse at this radius. The nonnegative gradient combinations give 0.999r ≤ 2 × 124.38093405889 × r² for a nondecreasing score, impossible for 0 < r ≤ 1/250.

## Global exclusion

The [corner checker](corner_check.py) first verifies the quadratic certificate. It then reads a single tree covering the whole positive chart. Domain and subdivision tokens have the same meaning as in the main proof. Each triangle token now tests the strict upper bound 4076/100000 on the absolute double area at all 16 corners of the parameter box. This rational threshold is strictly below 2A, checked in the quadratic field.

For an L token the checker requires a bijection from all sixteen labels to the quadratic configuration, possibly after exchanging the two axes. It checks every vertex of the parameter box against the same matched point for that label. Since point coordinates are affine in the parameters, the entire box is within the certified coordinate radius. Exchanging the parameter pairs corresponds to swapping axes and exchanging the first two bits. Thus no other equal-scoring set can occur in an L box.

There are 35,985 nodes including 30,794 triangle exclusions, 2,910 domain exclusions, 32 local boxes and 2,249 splits. This proves the bound for the chart and hence for the corner family. The strict span argument rules out any additional equality cases during normalization.
