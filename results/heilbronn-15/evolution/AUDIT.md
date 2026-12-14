# Campaign checks

The [replay script](../check_evolution.py) recomputes 455 integer determinants per row of [grids.jsonl](grids.jsonl) with unbounded Python integers. Divide each coordinate by 10¹⁵. The corresponding [log](campaign.json) lists generation, method, SHA-256 of the canonical order type, and minimum absolute determinant. Row indices are zero-based. The first generation of seeds is numbered 0, and 25 denotes the final sweep.

Each accepted configuration has nonzero determinants. From a convex hull vertex, the other points lie in an open semicircle, so the numbers of clockwise rays give an unambiguous ordering. We enumerate possible hull anchors and their reversals, compensate for reversed orientation and take the lexicographically smallest packed sign table. This identifies mirror images and permutations. Equal order types can include geometrically different solutions, so discarding repeats may skip good candidates. The search does not exhaust order types.

Replay checks uniqueness against the published type and all other retained types. It also checks 800 relabeling and symmetry transformations, the maximum per operator using a separate rational scorer, the exact snapped grid, and the six-point obstruction. Scientific claims rely on saved coordinates, not solver status. No assertion of optimality within a type is made. The log describes retained candidates only.

The 16-point input SHA-256 is 8e237097aa80cf8c94fbf1da1aac64412a2db5d8fc746198363ce72e01dc2240. Its source is linked in RESULT.md, with MIT license in the inputs directory.

An independent fresh-context reviewer confirmed all 1,001 scores, the 54 ties and area, and the distinct types using a separate hull and angular sort. The winning type matches deletion of zero-based point 4 or 5. The final replay script explicitly enforces 54 ties. The six-point enumeration was checked locally and was outside that review.
