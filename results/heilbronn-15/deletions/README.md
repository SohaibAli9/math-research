# Removing points from larger square configurations

Target the [16-point square](https://math.tejstead.com/heilbronn/square/16/) value 7/341. The [problem](https://math.tejstead.com/heilbronn/) asks us to “Place n points in a unit-area region such that the smallest triangle determined by any three points achieves the largest possible area, A(n).” The reference remains a lower bound. Our [overlap exclusion](../extension/OVERLAP.md) motivates changing many points. Use all subsets of size 16 from the table's n=17,18,19 point files, with source, credit and date retained in their headers. Polish the local minima of triangle area via a max-min optimization. Then try nonlocal point replacements and reoptimize. For each placement test all 560 triangles on a fixed integer grid. Independently check the best rational score with the original fraction scorer. A failed search is not an upper bound.

[Results](RESULT.md) and [checks](AUDIT.md). From the repository root, run the checker without any third-party packages. The two optional search commands overwrite the logs. The random relocation seed is 2026121402. Solver behavior may depend on the platform.

```bash
D=results/heilbronn-15/deletions
python3 "$D/verify.py"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 uv run --locked python "$D/search.py"
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 uv run --locked python "$D/crossing.py"
```
