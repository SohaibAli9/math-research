# 16-point campaign, 14 December 2026

**Partial result. No new record.** Compare against Mark Beyleveld's 7/341. All coordinates in the two logs are integers divided by 10¹⁵. Area is the logged value divided by 2 × 10³⁰. Rows are indexed from zero.

| Search | Retained rows | Best minimum area |
|---|---:|---:|
| Remove one point from 17 | 17 | 0.0186410774598360 |
| Remove two from 18 | 153 | 0.0183062525434955 |
| Remove three from 19 | 969 | 0.0171862926993380 |
| Relocate points after deletion | 480 | 0.0184696632086526 |
| Cross a line, then optimize | 2,488 | 0.0205278592375228 |

The last row hides a return to the reference arrangement. Row 1423 of crossings.jsonl falls in a certified 1/158 box around the reference after symmetry and relabeling. The best outside those boxes is row 894, approximately 0.01908996482460384. A point outside the boxes can still share the same order type. The screening test is a geometric neighborhood test only.

To enter different regions of the search space, the second run reflects a point past the opposite edge line of a small triangle, with two overshoot factors. A local SLSQP solve then holds orientations fixed. The objective uses a subset of triangle constraints and adds violated ones. A candidate is retained based on its exact rescored coordinates. The optimizer is a generator and no optimality certificate is inferred from its status. The 4,107 rows need not be distinct up to symmetry. The global question remains open.
