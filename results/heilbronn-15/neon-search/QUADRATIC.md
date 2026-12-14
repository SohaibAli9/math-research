# A strict 16-point local maximum over the square root of 53

Let s = √53 and define four vectors by

    u = ((714 − 70s)/308, 0)
    v = (0, (352 − 22s)/308)
    w = ((224 − 28s)/308, (33s − 143)/308)
    z = (1,1) − u − v − w.

Take all 16 subset sums, including the empty sum. They lie in the closed unit square. The minimum triangle area is exactly **(181 − 24√53)/308**, about 0.02038104758853104. Exactly 62 of 560 triangles attain it. This is about 0.715% below 7/341. The construction contains two opposite corners, unlike Beyleveld's, so the two are distinct under square symmetries.

**Strict local maximum.** Move the points independently within the square. If the largest absolute coordinate displacement r satisfies 0 < r ≤ 1/250, the minimum area strictly decreases. No symmetry or cube constraint is required on the displaced points.

## Computation and proof

[quadratic.py](quadratic.py) represents a + b√53 by (a,b). For opposite signs, compare a² with 53b² to decide which term dominates. The checker uses denominator 308 for coordinates and twice its square for unsigned triangle areas. It checks bounds, distinctness, all determinants, the exact number of ties and a bijective match within 10⁻³⁸ per coordinate to the numerical candidate. The explicit vectors define the construction independently of that match.

Orient each tight triangle for positive area. The sum of the absolute gradient entries is the sum of its horizontal and vertical ranges, at most 2. The quadratic remainder is a signed triangle area in the displacement square, so is bounded in absolute value by 2r². This follows by maximizing over the corners separately for each displacement. Since 2r + 2r² is below the minimum, tight triangles cannot flip orientation. A nondecreasing score would therefore require each tight gradient applied to the displacement to be at least −2r². Inward coordinate normals at occupied boundaries have nonnegative product with every feasible displacement.

For each of 64 signed coordinate directions, the [integer certificate](quadratic-weights.json) gives a nonnegative combination of these gradients and normals within 1/1000 in the sum of absolute errors. The largest sum of triangle weights is M = 124.38093405889. Weights have denominator 10¹¹. The checker verifies the inequalities in the quadratic field, including the factor 616 converting gradient numerators to unit-square area gradients.

Choose the signed direction with product −r against the displacement. Its approximating combination has product at most −0.999r and at least −2Mr². This is impossible for positive r ≤ 1/250 because 2M/250 < 0.999. The radius is sufficient, not claimed sharp.

## Prior numerical work

[The November 2026 Shoal search](https://shoal.club/bo/heilbronn-triangle/pull/21) predates our work. After swapping axes, its coordinates agree with the exact set here to within 10⁻¹⁶ per coordinate. See the [publication assessment](../../cube16/publication/ASSESSMENT.md) for attribution and limits.
