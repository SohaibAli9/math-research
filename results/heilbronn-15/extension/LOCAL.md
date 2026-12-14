# Strict local maxima for the two rational grids

Use the original unit-square coordinates in [witnesses.py](witnesses.py). Match labels and let r be the largest absolute coordinate displacement over all points. The following claims concern every real displacement that stays in the square.

| Points | Original minimum | Number of tight triangles | Strict radius R |
|---:|---:|---:|---:|
| 15 | 31/1485 | 54 | 409205070853/337187043282111 |
| 16 | 7/341 | 64 | 13/2046 |

For 0 < r < R, the minimum strictly decreases. This does not claim that R is the largest possible radius.

Orient each tight triangle for positive signed area. Its gradient has sum of absolute components equal to the horizontal range plus the vertical range, at most two. The quadratic remainder is the signed area of the triangle of displacements. Its absolute value is at most 2r² since the triangle lies in a square of side 2r and extremal areas occur at corners by separate affinity. The checker verifies that 2R + 2R² is below the original minimum, so no tight triangle can flip orientation in this box.

For a nondecreasing score, each tight gradient applied to the displacement must therefore be at least −2r². The same product for an inward coordinate normal at a boundary point is nonnegative. For every signed unit coordinate direction, [local.py](local.py) verifies an exact nonnegative linear combination of these rows equal to that direction. Let M be the largest sum of weights on triangle rows only. Take the direction giving product −r with the displacement. Then

    −r ≥ −2M r².

So either r is zero or r ≥ 1/(2M). This latter number is exactly R in each row of the table.

The generator uses a floating-point linear program only to select columns. Rational elimination computes the weights. The replay needs only Python's standard library. The checker reconstructs each row, checks the signs and every component of all 124 identities and derives R. Run it without the generator option. The inputs and weight files are stored here.
