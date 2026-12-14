# Verification scope

This is a computer-assisted argument with inspectable source, not a proof checked in Lean. The only external input is the earlier rational grid used to identify the equality case. Both searches use integer comparisons against 31/1485 and no stochastic choices.

## Checks

* The box search in scan.cpp enumerates the width and height directly. It stops after the first success per parameter tuple, so it only establishes the bound for thresholds 1 and 2. Its two hits both satisfy the area inequality with equality.
* The envelope search groups widths and heights, builds pair exclusions and checks every subset that survives. It enumerates all hits. The initial prototype with a fixed 127-point cap aborted on threshold 3. The final implementation partitions the possible heights before building masks, and all four runs finished. The largest initial candidate pool had 231 points. Mask operations involve at most 127. Coordinates are bounded by 95 and products fit in signed 32-bit integers. Counters use 64-bit arithmetic for node counts.
* The envelope runs visited 125,354, 21,987,400, 286,695,988 and 3,004,212,198 recursion nodes respectively. Nodes count partial choices, not distinct arrangements. The log column called cosets includes recursive subdivisions. Its eligible column counts pools that pass the initial filters.
* The independent fresh-context reviewer checked both algorithms, reproduced the first three thresholds of the grouped implementation and both box runs, and verified the uniqueness argument. Threshold 4 used the same grouped implementation. The reviewer independently checked the reduction of all six threshold 4 hits. No second full replay of that threshold is claimed.
* The Python checker scores the original and transposed witnesses, checks rejection of malformed controls and tests a collinear example. It verifies all emitted coordinates, the primitive grid after rescaling, and the absence of aligned opposite contacts used in the equality argument. It cannot infer completeness from counts alone.

A score above this value already exists outside the restricted family. Larger classes and incommensurable triangle areas remain outside this result. This computation does not establish priority.
