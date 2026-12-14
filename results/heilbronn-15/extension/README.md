# Two grid optima

The [Heilbronn table](https://math.tejstead.com/heilbronn/) asks us to “Place n points in a unit-area region such that the smallest triangle determined by any three points achieves the largest possible area, A(n).” Restrict to the unit square and the [area classes](../modular/RESULT.md) 1 to 5. Compare against 31/1485 for our 15-point subfamily and [Beyleveld's 7/341 for 16 points](https://math.tejstead.com/heilbronn/square/16/). The 15-point unrestricted record is higher. The previous scan covered 15 points through class four. No unrestricted optimum or publication priority is assumed.

Test Neon's proposed hypercube representation by integer arithmetic, extend the finite scan using the existing reduction, and seek independent exact local certificates. Every hit must be normalized and compared to the appropriate witness. Absence of hits requires rerunning the algorithm.

## Results and replay

* [Restricted optima](RESULT.md) for n = 15 and 16, through area class five.
* [Exact local certificates](LOCAL.md) for both rational arrangements.
* [Geometry](GEOMETRY.md) relating their coordinates and giving general bounds.
* [Continuous overlap problem](OVERLAP.md) for n = 16.
* [Independent checks and limitations](AUDIT.md).

From this directory use Python 3 without optimization. No Python dependencies are required for checking. Generating new weights with local.py --generate uses the root uv environment and overwrites the weight files.

```bash
python3 controls.py
python3 check.py
python3 overlap.py 7
python3 strict.py
bash replay.sh
```

The Python check of the C++ output tests witnesses and receipt completeness, not the absence of other solutions. The final command runs the full grid search again with GCC and libstdc++ on Linux. Both exhaustive computations can take several minutes. Search output rows are n, threshold k, modulus, slope, offset, width, height, then n coordinate pairs. Empty hits files correspond to completed thresholds with no solutions.
