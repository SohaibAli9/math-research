# A local bound around the 15-point arrangement

**Scope: partial result.** This is a local calculation around Nathan Sudermann-Merx's configuration. No new arrangement beating the published record was found.

## Claim

Let A be the exact minimum area of the 455 triangles in [refined.json](refined.json), about 0.0212105410054906283. Move each coordinate by at most 10⁻⁵, keeping all points inside the unit square. No such move can raise the minimum area by 1.2 × 10⁻²⁰⁹ or more. This leaves open arbitrarily tiny gains, including simple rounding effects. It gives no global upper bound.

## How to check it

The construction starts with the 25 smallest areas of the published short decimal seed and six boundary coordinates. Five Newton steps at 260 decimal digits solve the equal-area equations numerically. Their solution is rounded to a rational center. The proof does not assume Newton converged, that the system is nonsingular, or that any areas tie exactly.

Write d for the 30 changes in coordinates, r for the largest absolute change, and E for the largest excess over A among the 25 selected areas. The [checker](verification/bound.py) uses integers and rational numbers to verify A > 0.02 and E < 10⁻²¹⁴. It computes the area gradients at the center by exact coordinate differences of the signed double area, orienting each triangle positively.

Each signed area changes by its gradient applied to d plus a remainder of magnitude at most 4r². Indeed the remainder is half the determinant of two edge changes with components bounded by 2r. Each gradient has six components of absolute value at most 1/2, so the change is at most 3r + 4r². No orientation can flip within the box.

Suppose the minimum stays at least A. Each selected gradient applied to d is then at least −E − 4r². Each inward coordinate normal on an occupied boundary has nonnegative product with d, since points stay inside the square.

For each of the 60 signed coordinate directions, [dual.json](dual.json) supplies a nonnegative combination of these 31 rows with total weight at most 10,000. The checker verifies that the sum of absolute coordinate errors from the requested signed unit vector is at most 1/4. Choose the sign and coordinate whose product with d is −r. The combined row applied to d is at most −3r/4 and at least −10,000(E + 4r²). Hence

    (0.75 − 40,000r) r ≤ 10,000 E.

Since r ≤ 0.00001, this implies r < 3 × 10⁻²¹⁰. Applying the change bound to an original minimum triangle gives the claimed gain bound. All coordinate directions, including displacements off the occupied boundaries, are covered.

## Search log

[search.py](search.py) tries 48 point relocations, 32 Gaussian perturbations and 16 uniform starts. Each constrained solve keeps the initial signs of all 455 labelled determinants. Eleven starts had the original signs and were skipped. The other 85 passed the solver and orientation checks. Trial 24 was best at approximately 0.020381047588530706. See [coordinates](search-best.json). Different labelled signs need not mean inequivalent arrangements.

The refined center beats the full published decimal coordinates by only about 3.67 × 10⁻²⁰¹, consistent with numerical rounding. Count this as reproducing the configuration. The next search should explore different arrangements, deduplicate equivalent point permutations and square symmetries, and retain the independent exact scorer.
