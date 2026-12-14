# How much of the grid can an improvement keep?

Let G be the [15-point configuration](../evolution/rational.json) scaled by 1/45 horizontally and 1/33 vertically. Among finite subsets of the closed unit square that contain at least k points of G and have every triangle area **strictly greater** than 31/1485, let M(k) be the largest cardinality. We may choose which points to retain. All new coordinates can be real.

**M(8) = 11 and M(7) = 12.** Consequently, any better 15-point configuration must replace at least nine points of G. We have not proved nine replacements sufficient. This addresses a question about G, not the global Heilbronn optimum.

## Lower bounds

[verify.py](verify.py) lists the retained zero-based indices and extra points as triples (x,y,z) representing (x/(45z), y/(33z)). It checks all distinct triples separately with rational arithmetic.

| Retained | Total | Exact smallest area |
|---:|---:|---:|
| 8 | 11 | 60321629 / 2880807930 |
| 7 | 12 | 62000809919 / 2970000000000 |

## Upper bounds

Work in the rectangle [0,45] × [0,33]. The absolute edge determinant of every triple must exceed 62. Any larger feasible set can be trimmed to the first excluded size while retaining the designated anchors, so it suffices to exclude 8+4 and 7+6.

1. Enumerate all subsets of k anchors from G. Testing anchor-only triples leaves 2 choices of eight and 26 choices of seven.
2. Each anchor pair excludes a closed strip for each new point. The two exterior half-planes are linear because the determinant is affine in the third point. Clip the rectangle successively, retaining the closures of both possible pieces. Discard a side if even its best vertex cannot satisfy the strict inequality. Thus every feasible point is covered. Extra boundary points cannot falsely exclude a solution.
3. For points varying in distinct or repeated convex polygons, each signed determinant is a convex combination of its values at vertex tuples, by separate affinity. If all vertex tuples have absolute determinant at most 62, that triple cannot work. Split a polygon until some anchor prevents two new points from occupying it by this test. Each split bisects the widest coordinate range. The two closed halves cover the original, including the cut.
4. Enumerate unordered groups of distinct polygons. A pair must pass the vertex test with every anchor. Every triple must pass it too. We allow different maximizing vertices in these tests. This weakens pruning and is safe. For eight anchors no four-polygon group survives. For seven anchors, 1,555 six-polygon groups remain.
5. [pack.py](pack.py) subdivides one polygon at a time and retests all affected pairs and triples. Floating-point calculations only prioritize a cut. Both children are checked with integer arithmetic. A feasible sample or an unresolved depth limit aborts verification. The run visits 25,416 nodes and uses the following local argument once.

### The residual equality case

In zero-based grid order fix (0,2,3,4,6,7,11). The six new points in this branch can be matched bijectively to (13,12,10,8,1,5), with each coordinate at distance at most 1/8 in rectangle units. [stress.py](stress.py) checks this on all vertices. Additional cuts taken along these box faces still cover both sides.

Write d for the twelve coordinate changes, r for their maximum absolute value. Orient every initially tight determinant to equal +62. Its gradient has absolute coordinate sum at most 3 × (45+33). Its quadratic remainder is bounded by 8r², since each edge change has both components bounded by 2r. The total change is less than 62 for r ≤ 1/8, so a sign reversal is impossible. Strict improvement forces each tight gradient applied to d to exceed −8r². Inward boundary normals applied to d are nonnegative.

For every signed coordinate unit vector, [stress.json](stress.json) supplies a nonnegative combination of these gradients and normals with weight sum at most 7/10 and sum of absolute coefficient errors at most 1/4. The verifier checks these inequalities using integers. Choose the signed unit vector with product −r against d. The combination has product at most −3r/4 and at least −5.6r². For positive r ≤ 1/8 these inequalities contradict each other. At zero the tight triangles still have determinant 62. This excludes the last branch.
