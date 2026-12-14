# Neon Independent Heilbronn Search (n=16 and n=15)

[Exact reconstruction of the distinct 16-point candidate](QUADRATIC.md)

**Scope: negative record search (bounded single-worker CPU experiment, 210 s search budget).**
No configuration exceeding `7/341` for `n=16` or `0.02121054100549062830` (full `inputs/points.txt`) for `n=15` was found. No deletions from `n >= 17` were used anywhere in this search.

## Verified Results

The four verified files were polished with HiGHS TR-SLP + `mpmath` equal-area Gauss-Newton and independently verified from JSON decimal literals using Python's exact `fractions.Fraction` (zero float round-trip) over all `C(n, 3)` triangles.

| Target | Candidate | Exact Verified Area (30 sig. figs.) | Delta vs Benchmark | Tight (`<=1e-8`) | Boundary Pts | D4 RMS vs Record | Provenance / Notes |
|---:|---|---:|---:|---:|---:|---:|---|
| `n=16` (`7/341`) | [n16_best_overall_verified.json](n16_best_overall_verified.json) | `0.020527859237536656891495601173` | `-3.05e-41` | 64 | 8 | `2.78e-17` | Independently rediscovered Beyleveld (2006) in `0.50 s` from random 4D-cube scan (`cube4_C2`, zero reference seeding). |
| `n=16` (`7/341`) | [n16_best_distinct_verified.json](n16_best_distinct_verified.json) | `0.020381047588531043810599805855` | `-1.4681e-4` | 62 | 6 | `0.0624` | Distinct `C_2`-symmetric 4-cube projection in `Q(sqrt(53))` (uses corners `(0,0)` and `(1,1)`, `x = (-29 + 5*sqrt(53))/22`); found in `0.58 s` via `cube4_C2` and also reachable by growing `n=15 -> n=16`. |
| `n=16` (`7/341`) | [n16_elite3.json](n16_elite3.json) | `0.0196168238285012569819744951214` | `-9.1104e-4` | 31 | 6 | `0.0521` | Best other `n=16` basin found (`rrt_w2_para`). |
| `n=15` (`points.txt`) | [n15_best_overall_verified.json](n15_best_overall_verified.json) | `0.0212105410054906282998648191905` | `-4.35e-41` | 25 | 6 | `0.0` | Reproduced Sudermann-Merx (2026) via `rrt_w1_reloc2` at `66.78 s`. **Caveat:** Stage 2 allowed 25% 3-to-5-point ruin reseeds from `config_n15.json`, so this reproduction is not proven independent of the reference neighborhood. |
| `n=15` (`points.txt`) | [n15_best_distinct_verified.json](n15_best_distinct_verified.json) | `0.0208418504369357618800039071353` | `-3.6869e-4` | 52 | 6 | `0.0448` | Distinct asymmetric basin (`rrt_w1_reloc2`), matching the `0.020841850` line-crossing neighbor in `evolution/RESULT.md`, refined here to 40 digits. |
| `n=15` (`points.txt`) | [n15_elite3.json](n15_elite3.json) | `0.0206941592346884177332510770552` | `-5.1638e-4` | 24 | 6 | `0.0583` | Distinct asymmetric basin (`rrt_w1_para`). |

Note: In an unseeded 8-second pilot without reference ruin reseeding, `n=15` climbed from random starts to `0.020244678793` via `sym_RX -> ils_reloc2 -> ils_reloc1`.

## Strategy and Compute Budget

Implemented in [solver.cpp](solver.cpp) (C++20, single-threaded, `g++ -O3 -march=native`) and verified by [verify_and_refine.py](verify_and_refine.py):

1. **Continuous 4D-hypercube projection search (`n=16`)**: Performed 3,889,838 evaluations including refinements of random 4-generator projections `{e1*(1,0) + e2*(0,1) + e3*(a,b) + e4*(c,d)}`, mapped each to `[0,1]^2` via its numerical `O(h^2)` minimum-area enclosing parallelogram (`SL(2,R)` invariance), refined hits in `R^4`, then polished in `C_2` and broken-symmetry `R^32`.
2. **Smooth soft-min continuation (square and disk)**: Spectral Projected Gradient (Barzilai-Borwein) on `-(1/beta) log sum_t exp(-beta sqrt(det_t^2 + eps^2))` across 4 annealing stages, in `[0,1]^2` (`NONE`, `C2`, `C4`, `RX`, `RD`, `D2`) and in the unit disk (`C1`, `C2`, `C3`, `C5`, followed by numerical parallelogram embedding).
3. **Growing `n=15 -> n=16`**: Inserted a 16th point into the top 24 numerical 2D-LP cells of `inputs/config_n15.json`, followed by both direct TR-SLP and smooth reorganization + TR-SLP.
4. **Adaptive Trust-Region SLP**: Custom bounded-variable primal simplex solver in C++ (unit-tested against SciPy HiGHS with `5.2e-18` gap).
5. **Multi-walker Record-to-Record Travel (RRT) basin-hopping**: Six active walkers chaining 1-point and 2-point global LP relocations, `C_2`-pair relocations (`n=16`), multi-line crossings, random shear + top-4 parallelogram re-embeddings, and D4-aligned Hungarian crossover with smooth untangling.

### Run Telemetry ([campaign.log](campaign.log))

- **`n=16`** (`140.06 s`, seed `2026121401`, [n16_summary.json](n16_summary.json)): 3,889,838 4-cube evaluations, 5,223 smooth continuations, 29,224 TR-SLP solves, 2,021 1-pt relocations, 1,067 2-pt relocations, 708 `C_2`-pair relocations, 349 parallelogram shear jumps, 32 crossovers, 4,370 RRT steps (2,216 accepted).
- **`n=15`** (`70.05 s`, seed `2026121402`, [n15_summary.json](n15_summary.json)): 2,671 smooth continuations, 14,659 TR-SLP solves, 1,430 1-pt relocations, 561 2-pt relocations, 182 parallelogram shear jumps, 14 crossovers, 1,884 RRT steps (939 accepted).

## Reproducible Commands

Run from `/root/hobby/math-research`:

```bash
bash results/heilbronn-15/neon-search/replay.sh
```

To verify the saved polished witnesses only (no search, `< 1 s`):

```bash
D=results/heilbronn-15/neon-search
uv run --locked python "$D/verify_and_refine.py" verify "$D/n16_best_overall_verified.json"
uv run --locked python "$D/verify_and_refine.py" verify "$D/n16_best_distinct_verified.json"
uv run --locked python "$D/verify_and_refine.py" verify "$D/n15_best_overall_verified.json"
uv run --locked python "$D/verify_and_refine.py" verify "$D/n15_best_distinct_verified.json"
```

## Limitations

- **Heuristic, non-exhaustive search**: A 210-second single-core heuristic run provides zero proof of global optimality for either `n=15` or `n=16`.
- **Deep combinatorial barriers**: Even with RRT threshold acceptance (`delta_accept` up to `0.002`), escaping a rigid vertex like Beyleveld (`n=16`) or Sudermann-Merx (`n=15`) via 1-to-2-point moves faces steep multi-point barriers (cf. the 9-to-10-point replacement bounds in `extension/OVERLAP.md`). On `n=16`, there was a wide gap between the two 4-cube `C_2` basins (`0.020528`, `0.020381`) and the best non-4-cube basin reached (`0.019617`).
- **Reference-ruin contamination on `n=15` Stage 2**: Because Stage 2 re-seeding had a 25% chance to draw a 3-to-5-point ruin of `config_n15.json`, the `n=15` hits at `0.02121054` and `0.02084185` cannot be attributed to purely reference-free search. (On `n=16`, both `0.02052786` and `0.02038105` were found in `< 0.6 s` during the purely random Stage 1 4-cube scan without seeding the generators from the reference.)
- **Floating-point search trajectories**: `solver.cpp` uses `double` arithmetic and `-march=native`, so intermediate trajectories can differ slightly across CPUs/compilers; exactness rests strictly on `verify_and_refine.py` over the saved JSON coordinate literals.
