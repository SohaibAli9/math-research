# Verification scope

A separate fresh-context reviewer checked the normalization, the two axis orders of the benchmark, the four exact centers and the equality argument. They replayed the standalone certificate and checked the gradient and quadratic bounds. This is a computer-assisted argument with a small checker, not a proof-assistant formalization or external peer review.

The exploratory 36-chart enumeration sorts the three nonzero lengths on each axis. An early indexing mistake duplicated one input bit and made the root triangle test vacuous. It was corrected before using the results. The corrected run visits 119,684 nodes, including eight neighborhoods covered by the [earlier local certificate](../heilbronn-15/extension/LOCAL.md). The reviewer separately checked all 16 corners for each of its 48,145 triangle exclusions. This run is a cross-check only. Its search and the final tree generator share some routines.

The final proof uses two unsorted charts, no numerical optimization and no earlier certificate. Its checker constructs the vertices directly from the four bits, tests the proposed triangle at every corner, and derives the signed gradient combinations from scratch. During development a comparison that only allowed axis swapping rejected valid reflected images. The final checker explicitly enumerates all eight square symmetries. The tests reject malformed, truncated and mathematically invalid proof tokens, check both independent axis labels and compare the equality set to the reflected 31 by 33 grid.

The result gives uniqueness of the unordered image set up to square symmetries. It does not characterize the order of the four generators, solve the problem for arbitrary centrally symmetric sets, or rule out an improved unrestricted configuration. A bounded prior-art search found no earlier proof for this family. This does not establish priority.

## Corner restriction

Neon independently reported the 7/341 result and suggested testing the positive chart at the smaller rational double-area threshold 4076/100000. Neon's in-memory trees were not available for replay. The saved corner tree and checker were generated here. Floating point is used only to propose which boxes might fall inside the exact local neighborhood. The checker verifies membership from the actual point coordinates with exact field operations. The claim does not rely on the proposed extra symmetry restrictions or the separation lemma in Neon's report.

An independent reviewer replayed all 35,985 corner nodes, checked the nonnegative shear and equality arguments, the exchanged axes, and the closed-radius local test. No gap was identified. The theorem is computer-assisted and has not undergone external peer review.
