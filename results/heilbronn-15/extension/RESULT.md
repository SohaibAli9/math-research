# A restricted optimum for 16 points and an extension for 15

**Computational result.** Suppose every triangle among n points of the closed unit square has area an integer multiple of a positive unit g, and the least area is at most 5g. Then the following sharp bounds hold. Each maximizing set is unique up to relabeling and symmetries of the square.

| n | Maximum in this class | Maximizer |
|---:|---:|---|
| 15 | 31/1485 | [45 by 33 grid](../evolution/rational.json) |
| 16 | 7/341 | [Beyleveld's 2006 arrangement](https://math.tejstead.com/heilbronn/square/16/) |

For 16 the bound matches the published construction. For 15 the unrestricted record is higher. The family allows real coordinates, but excludes area systems that are incommensurable or have minimum above five times the greatest common area unit. No conclusion of global optimality or priority follows.

## Reduction

Collinear triples are harmless for the upper bound. Otherwise take the largest common unit and put k equal to the minimum divided by this unit. Apply the [two-shear reduction](../modular/RESULT.md) for either size. Two adjacent edges have double contacts. After normalization the integer points satisfy y ≡ sx+b modulo m with unit slope, and W ≥ H ≥ max(m,7). Both sizes require at least eight distinct values on each axis. The minimum integer determinant is k m.

To match or exceed the benchmarks we need

    W H ≤ floor(1485 k m / 62)     for n = 15
    W H ≤ floor(341 k m / 14)      for n = 16.

Write L for the larger second bound. It suffices to enumerate m up to floor(341 k / 14) and heights through floor(sqrt(L)). For each slope and offset the first two possible points on the left and bottom must fit the corresponding maximum dimensions. The initial pool contains every point with y ≤ high and x max(y, low) ≤ L, with low and high bracketing the possible actual height. Oversized pools are split by disjoint height intervals. No candidates are silently truncated.

## Joint search

[scan.cpp](scan.cpp) orders the left edge first, then the rest of the bottom edge, then the interior and opposite edges. It uses increasing indices. The origin, if present, counts toward both contacts. No third point on a selected edge can survive. A pair whose combined bounding box is too large is discarded, and each selected pair masks all future thirds with determinant below k m. During recursion w and h are the largest coordinates selected so far. The eventual width is at least max(w,h) and the eventual height at least max(h,low). If their product exceeds the first bound, only 16 points can still work.

At intermediate depths, two lattice directions give extra capacity checks. Each parallel line can contribute at most two points in all. A line with one selected point can contribute at most one more, and with two selected points none of its remaining points survives the determinant masks. Count each line once and prune if even the optimistic capacity misses the target. No shortest-vector assumption is needed.

At 15 points the solver tests the smaller benchmark using the actual dimensions **and continues** toward 16, even if the current points fail the 15-point test. The next size is tested separately. The grouped search therefore covers both objectives.

## Exhaustion

| Threshold | Last modulus | Visited nodes | Hits for 15 | Hits for 16 |
|---:|---:|---:|---:|---:|
| 1 | 24 | 10,430 | 0 | 0 |
| 2 | 48 | 2,908,568 | 2 | 2 |
| 3 | 73 | 51,191,491 | 0 | 0 |
| 4 | 97 | 548,294,882 | 6 | 6 |
| 5 | 121 | 3,944,687,026 | 0 | 0 |

All hits have determinant minimum twice the actual determinant gcd and equal the appropriate benchmark after normalization. Threshold 4 yields redundant scalings. [check.py](check.py) compares coordinates with all eight symmetries and checks that no opposite contacts share a transverse coordinate. If either minimizing shear changed an equality case by a nonzero amount without reducing its range, the range would be constant along a shear interval. Some maximizing and minimizing pair would then have identical slopes and share a transverse coordinate at the endpoint. Undo the vertical shear first, then the horizontal one. The checked contact condition excludes both. This proves uniqueness in the stated class.
