# Checks

The checker enumerates every deletion index combination, scores all 560 triangles in each archived candidate with Python integers, and rechecks both winners using the original rational scorer. It tests collinear points as a negative control. For the crossing run it checks a bijective matching to all eight square symmetries of the reference using exact inequalities. The 1/158 box is strictly inside the [local certificate](../extension/LOCAL.md). Solver progress logs or near-equal decimals are insufficient to claim a record.

Input files were retrieved from the [17](https://math.tejstead.com/heilbronn/square/17/), [18](https://math.tejstead.com/heilbronn/square/18/) and [19](https://math.tejstead.com/heilbronn/square/19/) point pages. Their decimal values seed the floating-point solver. No optimality claim is made for those inputs. The logs are a bounded experiment, with no independent proof of search completeness.
