# The Heilbronn optimum for affine images of the four-cube

**Computer-assisted proof · 15 December 2026**

## Theorem

Map the sixteen vertices of the binary four-cube by any real affine map into the closed unit square. Among the 560 triangles on distinct vertex labels, the smallest area is at most **7/341**. Equality holds precisely when the image set is Mark Beyleveld's 16-point configuration up to a symmetry of the square. The claim is about the image set, not uniqueness of the affine map.

[Beyleveld found the set in 2006](https://math.tejstead.com/heilbronn/square/16/). [Sudermann-Merx, pp. 25 to 26](https://arxiv.org/pdf/2603.11107v3#page=25), credits Tej Stead with its four-cube representation. We prove optimality within that family. The unrestricted problem remains open.

## 1. Two normal forms suffice

Let the map have translation p and four column vectors (xᵢ,yᵢ). If the minimum area is zero there is nothing to prove. Otherwise no column is zero and no two are parallel, by considering the origin and two one-bit vertices.

Apply a horizontal shear replacing x by x + λy. The horizontal span of the sixteen points becomes

    W(λ) = Σ |xᵢ + λyᵢ|.

This follows by choosing each bit independently to maximize or minimize the projected coordinate. The span is convex, piecewise linear and tends to infinity at both ends. At an endpoint of its minimizing interval a column is vertical. The vertical span has not changed. Now apply a vertical shear minimizing the vertical span, again at a breakpoint. This gives a horizontal column and leaves the vertical column vertical. Both shears preserve every triangle area.

Each span is now positive and at most one. Translate and rescale each coordinate to span [0,1]. This can only increase the score. Complement input bits as needed to make the nonzero horizontal components positive and the vertical column point upward. Reflect the square vertically if necessary, complementing the vertical bit again, so the first mixed column has positive vertical component. Label the horizontal and vertical bits a,b and the mixed bits c,d. The only remaining sign choice concerns the last vertical component.

Thus the 16 points, indexed by bits a,b,c,d, have coordinates

    X = (1−u−v)a + uc + vd
    Y = (1−s−t)b + sc + te

where e is either d or 1−d. In the latter case the constant t translates the lowest vertical coordinate to zero. The four parameters are nonnegative, with u+v ≤ 1 and s+t ≤ 1. The proof includes the boundaries. No assumption of rational coordinates or of an orthogonal projection has been made.

## 2. Equality candidates

Use e = 1−d and the parameter tuple

    (2/31, 8/31, 10/33, 2/33).

The horizontal and vertical single-bit lengths are 21/31 and 21/33. The image is the following set of pairs with first coordinate divided by 31 and second by 33.

    ( 0, 2)   ( 0,23)   ( 2,12)   ( 2,33)
    ( 8, 0)   ( 8,21)   (10,10)   (10,31)
    (21, 2)   (21,23)   (23,12)   (23,33)
    (29, 0)   (29,21)   (31,10)   (31,31)

Its minimum absolute integer determinant is 42, so its score is 42/(2 × 31 × 33) = 7/341. The checker verifies all 560 triangles and finds 64 at equality. It also checks the three additional parameter centers obtained by simultaneously swapping u,v and s,t, exchanging the two pairs, or doing both. Their image sets agree up to square symmetries.

## 3. Excluding a neighborhood except for its center

Fix one of the four centers. For each of its 64 tight triples, orient the signed double area F to be positive there. Write g for its gradient in the four parameters. The determinant is affine in each parameter separately, so a unit forward difference gives the exact partial derivative. For each of the eight signed coordinate unit vectors the checker finds a nonnegative linear combination of these gradients equal to that vector, with coefficient sum at most four. It tries invertible groups of four distinct gradients, solves by rational elimination and verifies the resulting identities by multiplication.

Let h be a parameter change with maximum absolute component r ≤ 1/256. Each point coordinate changes by at most 2r. The sum of the absolute coordinate derivatives of a signed double area with respect to the three vertices is twice the sum of the horizontal and vertical ranges, hence at most four. Its linear change is at most 8r in magnitude. The quadratic remainder is the signed double area of the three displacement vectors in a square of side 4r. Its magnitude is at most 16r², by maximizing at corners. Thus the total change is at most 129/4096, strictly less than 14/341. No tight triangle can reverse orientation.

If the score remains at least 7/341, every tight gradient satisfies

    g · h ≥ −16r².

Take a signed coordinate direction whose product with h is −r. Applying its nonnegative combination gives −r ≥ −64r². This is impossible for 0 < r ≤ 1/256. Only the center remains.

## 4. Exhausting the other parameter values

For each sign start with the closed four-dimensional unit box. A split bisects all four coordinates, giving 16 closed children. Each triangle's signed determinant is affine in (u,v) for fixed (s,t) and conversely. In particular its value on any box is a convex combination of the 16 corner values. This makes a strict exclusion at all corners of one fixed triangle valid throughout that box, including possible orientation changes.

The accompanying [tree](tree.txt) supplies two preorder traversals, first e = d, then e = 1−d. The [checker](verify.py) reconstructs all boxes from the following tokens.

* **+** requires all 16 child proofs in lexicographic bit order.
* **X** requires a lower endpoint sum strictly above one in at least one pair.
* **L0 through L3** require the second sign and the entire box within maximum distance 1/256 of the indexed center from Section 2.
* **Three hexadecimal digits** name the three distinct vertices, with the bits of each digit in order a,b,c,d. The checker computes that triangle directly at all 16 corners. With common coordinate denominator q, the integer determinant D must satisfy 341 |D| < 14 q² at every corner.

There are 4,978 splits, 5,820 domain exclusions, 68,828 triangle exclusions and 24 local boxes, giving 79,650 nodes in total. The checker requires both roots to close and consumes every token. It uses no floating point, external solver, or search tolerance.

## 5. Undoing the normalization

Equality before normalization requires both final spans to equal one. Neither original span could exceed one, and neither shear increased its corresponding span. Consequently each step preserved both spans; the only remaining translations align the minima with zero.

On the displayed grid, the x numerators at the bottom are 8 and 29, and at the top 2 and 23. The y numerators on the left are 2 and 23, and on the right 10 and 31. In each direction the two opposite contact sets therefore admit transverse differences of both signs. The checker verifies this condition for every center. Any nonzero inverse vertical shear would increase the vertical span beyond one by choosing the top and bottom pair with the appropriate sign. That shear must vanish. The same argument then excludes a nonzero inverse horizontal shear. The property is unchanged by square symmetries.

This proves the upper bound and characterizes every equality set. The explicit witness attains the bound.
