# Independent check of the 16-point overlap question

[Shoal issue 100](https://shoal.club/bo/heilbronn-triangle/issues/100) requests an independent reproduction of [the claim in PR 99](https://shoal.club/bo/heilbronn-triangle/pull/99). The mathematical target is uniqueness of the 16-point set at score at least 7/341 when 11 or more original points are retained. The source also requests a replay against a specific external revision. A check of the mathematics with our code does not establish that the external code replays.

Start with the exact lattice points obtained from the published seed. Enumerate fixed subsets. Intersect with the union of the two closed exterior half-planes for every anchored edge, keeping segments and singletons. Bound products by vertex determinants. Close feasible neighborhoods by the exact local stress certificate. Any unresolved product prevents a conclusion. Test fewer anchors if feasible.

## Results

Let B be Beyleveld’s exact 16-point set. For **any** 16-point set X in the closed unit square, the following are computationally certified.

* If the minimum area is at least 7/341 and X contains at least nine points of B, then X = B as an unordered set.
* If the minimum area is strictly greater than 7/341, X contains at most six points of B. A strict improvement requires replacing at least ten points. This is necessary, with no assertion of sufficiency.

Both statements concern literal overlap after coordinates are put in the same frame. They apply equally after any symmetry of the square. No integrality, commensurability or infinitesimal motion condition is imposed. These are independent mathematical checks, not a replay of the Shoal contributor’s code or a review posted on that site.

## Proof procedure

Let B be the set in [witnesses.py](witnesses.py) and let m labels be removed. Fix the remaining 16−m anchors. Use the rectangle of width 31 and height 33, so the score threshold becomes absolute determinant at least 42. A candidate is an unordered set, and can never repeat a point at positive score.

1. For each pair of anchors, every new point must lie in the union of two **closed** half-planes, one for each orientation of the determinant. [overlap.py](overlap.py) intersects each current convex piece with each half-plane separately and keeps the union. Coordinates are homogeneous triples (x,y,z), representing (x/z,y/z) with z positive. At a cut crossing it combines endpoints with weights equal to the absolute line evaluations on the opposite endpoints. It retains equality vertices. Empty pieces disappear but singletons and segments survive.
2. On any product of convex pieces the signed determinant is separately affine in each point. Therefore the minimum and maximum occur among tuples of vertices. For two pieces to host points, every anchor needs some vertex pair reaching the threshold in absolute value. For three pieces some vertex triple must reach it. We may choose different vertices for different tests. This is a necessary condition only.
3. Split any piece which passes the pair test against itself, bisecting the longest coordinate range, until each piece can host at most one point. Shared cut boundaries cause no loss. Distinct feasible replacement points must belong to distinct final pieces. Enumerate every group of m such pieces passing the necessary pair and triple tests, in decreasing index order.
4. Subdivide a piece, checking all affected pairs and triples against each child. Retain both orientations throughout. Discard infeasible children. If each piece lies wholly inside an axis-aligned box of unit-square radius 1/158 around a different missing point, then all possible replacements in this product are within that radius of B after relabeling. Since 1/158 < 13/2046, [strict local maximality](LOCAL.md) rules out any different set there, including a tie. The test uses all vertices and checks the number of distinct matched labels. A resource limit causes an exception, never a proof.
5. The original B is feasible for every anchor choice. Requiring at least one matched leaf per choice guards against erroneously losing B. Every larger overlap includes a subset of the tested anchors.

## Receipts

[overlap.txt](overlap.txt) records the local radius, then the number of replacements, anchor choices, product nodes and locally certified leaves. A true solution can occur on a shared subdivision boundary, so counts of leaves are not counts of solutions.

| Replacements | Fixed subsets | Product nodes | Local leaves |
|---:|---:|---:|---:|
| 1 | 16 | 16 | 16 |
| 2 | 120 | 120 | 120 |
| 3 | 560 | 658 | 560 |
| 4 | 1,820 | 3,578 | 1,820 |
| 5 | 4,368 | 18,457 | 4,368 |
| 6 | 8,008 | 86,489 | 8,078 |
| 7 | 11,440 | 1,382,059 | 12,566 |

## Why a strict improvement requires changing ten points

If a better set retained seven original points, those seven could contain none of the 64 tight triples, since their areas would remain exactly 7/341. [strict.py](strict.py) checks all 11,440 seven-element subsets. Just 58 pass that test. For each of these 58, run the **closed** replacement check above with nine replacements. All 100,798 product nodes are resolved. Every surviving product lies within the certified neighborhood of the original set, which cannot improve. This also covers a better set retaining more than seven points by choosing any seven of them. The four surviving eight-element anchor choices are checked separately as a control.

[Strict run output](strict.txt) includes the retained zero-based labels for each case. With Python 3 and the standard library, run from this directory:

```bash
set -eo pipefail
python3 strict.py | cmp - strict.txt
python3 overlap.py 7 | cmp - overlap.txt
```

These commands check the mathematical claims using our implementation. We have no exclusion of all distinct equal-scoring sets retaining exactly seven or eight points. We have not proved that any better set exists.
