# A rational alternative for 15 points

**Partial result.** The best alternative has minimum area 31/1485, about 0.02087542. It is 1.58% below [Sudermann-Merx's configuration](https://math.tejstead.com/heilbronn/square/15/). No record or priority claim.

## Construction and a restriction on improvements

Read each pair in [rational.json](rational.json) as (x/45, y/33). All 15 integer pairs satisfy y ≡ 26x modulo 31. Subtracting 26 times the first column from the second in any edge determinant shows that each determinant is a multiple of 31. Enumeration of the 455 triples excludes zero and absolute determinant 31. The minimum absolute determinant is 62, attained by 54 triples. Thus the least area is 62 / (2 × 45 × 33).

**Any strict improvement that starts with these coordinates must change at least seven points.** Every one of the 5,005 subsets of six indices leaves a minimum triangle disjoint from that subset. Its area stays unchanged however far those six points move. Every smaller subset extends to a six-point subset. The zero-based indices 4, 5, 6, 9, 10, 11, 12 hit all 54 triples. Seven is therefore the exact minimum to touch them all. This does not imply that moving seven points suffices to improve the score. The statement concerns this grid only, and allows moves anywhere in the square.

## How we got here

The winner was an initial seed after local optimization. We deleted a point from [Beyleveld's 16-point configuration](https://github.com/spiralulam/heilbronn/blob/21eb39efa94f36ec7019e63ee97e52d0110f839b/best-known-configurations/config_n16.json), optimized the remaining points and recognized small denominators in the result. The subsequent generations did not beat that seed. The best new offspring came from moving a point across an edge and optimizing again.

| Route | Distinct types retained | Best area before rational reconstruction |
|---|---:|---:|
| Deletion from 16 | 8 | 0.020875421 |
| Previous best | 1 | 0.020381048 |
| Uniform random | 12 | 0.008471150 |
| Matched crossover | 213 | 0.020034707 |
| Cross a line | 221 | 0.020841850 |
| Relocate a point | 307 | 0.020590100 |
| Gaussian perturbation | 123 | 0.017540156 |
| Target a single sign flip | 116 | 0.020350177 |

Seed 15122026. Each of 24 generations added 36 unseen types. Parent selection favors the top 20, with the published arrangement also available as a parent. Crossover aligns the second parent by minimum total squared assignment cost across the eight square symmetries. Each local search fixes determinant signs and adds violated constraints to smaller SLSQP subproblems. A final sweep targeted the 32 smallest triangles of the reference and six leading candidates. These are heuristic solves. We keep the original candidate when the attempted refinement fails or loses area.

The rational grid suggests searching modular constructions with different moduli and aspect ratios. The seven-point obstruction applies to final changes, not to the number of points perturbed before a joint optimizer moves all 15.
