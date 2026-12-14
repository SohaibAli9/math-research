# Modular search for H(15)

Branch of the [15-point screening](../README.md). The [original table](https://math.tejstead.com/heilbronn/) asks us to “Place n points in a unit-area region such that the smallest triangle determined by any three points achieves the largest possible area, A(n).” Use 15 points in the closed unit square. Checked the [n=15 reference](https://math.tejstead.com/heilbronn/square/15/), [Leaps in Bounds](https://leapsinbounds.org/constants/heilbronn-square-15/) and searched for the modular construction and 31/1485. No priority claim. Our control is [the previous grid](../evolution/RESULT.md). The target is a larger minimum, with any global record tested separately.

For modulus m, slope s and offset b take grid points satisfying y = sx+b modulo m. Normalize by width W and height H. Every absolute edge determinant is a multiple of m. Test thresholds k m for k = 1 and 2, where the corresponding area is k m / (2 W H). Enumerate subsets by forbidding third points that spoil a selected pair. Check promising witnesses independently with rational arithmetic. A negative result is limited to the explicit parameter ranges and contact hypotheses tested.

## Outcome

[Restricted optimum and reduction](RESULT.md) · [Audit and limits](AUDIT.md)

The first sweep covered thresholds 1 and 2. A second implementation checked both again and extended to 3 and 4. To check the saved witnesses run `python3 check.py` here. To rerun both exhaustive searches use `bash replay.sh` with GCC on Linux. No Python dependencies are required. The CPU runs are deterministic and single threaded.

The raw lines list threshold, modulus, slope, offset, width, height, then 15 integer coordinate pairs. The counts files for the first implementation and log files for the second give cumulative totals by modulus. Empty witness files correspond to completed runs with zero hits. The checker verifies witnesses and control examples. Replaying the enumeration is necessary to check negative results.
