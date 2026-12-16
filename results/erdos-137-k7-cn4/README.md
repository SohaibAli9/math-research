# Erdős Problem #137 (k = 3..7) and powerful C(n, 4)

**Status:** Conditional on the unrefereed December 14, 2026 Erdős-Mollin-Walsh (EMW) preprint (`openai/math`, family 385, Theorems 1.1 and 15.3). No external human peer review yet.

## Main statements

1. **Erdős Problem #137 for `k <= 7` (conditional on EMW Theorems 1.1 and 15.3):** No product of `k` consecutive positive integers is powerful for `k in {3, 4, 5, 6, 7}`.
2. **Powerful `C(n, 4)` (conditional on EMW Theorem 15.3 only):** For `n >= 4`, `C(n, 4)` is powerful if and only if `n = 4`.

The cases `k = 5` and `k = 7` follow from `k = 3..4` and `k = 3..6` by finite residue-class reduction with no search. The remaining cases (`k = 4` and `k = 6` / `C(n, 4)`) are reduced to imaginary quadratic ideal-lattice enumerations and certified individually (with a recursive Pocklington primality certificate fallback for large prime factors).

## Contents

- [paper.pdf](paper.pdf) ([paper.tex](paper.tex), [refs.bib](refs.bib), [results_macros.tex](results_macros.tex)): 9-page AMS LaTeX draft (`Sohaib Ali`, ORCID `0009-0008-1829-9027`).
- [results.json](results.json): completion and verification summary (`k = 4`: 2,729/2,729 jobs, 139.8 CPU-h, 187 hit rows; `k = 6` and `C(n, 4)`: 4,758/4,758 jobs, 75.5 CPU-h, 415 hit rows; all gates passed).
- [THEORY_AUDIT.md](THEORY_AUDIT.md): fresh-context independent audit of every residue class, height bound, and covering family.
- [CPP_SOLVER_AUDIT.md](CPP_SOLVER_AUDIT.md): line-by-line fresh-context audit of the C++ solvers (`35/35` differential match against an independent exact Python enumerator, `69/69` boundary checks, verdict `PASS WITH MINOR NOTES`).
- `src/search137k4.cpp`, `src/search_k6cn4.cpp`: audited C++ lattice solvers.
- `audit/`: independent Python audit scripts, Pocklington fallback certifier (`certify.py`), and differential/mutation check logs.
- `certificates/`: Pocklington fallback certificate JSON for the planted `C(n, 4)` candidate at `c ~ 2^120`.
- Companion `k = 3` archive: [../erdos-137-k3/](../erdos-137-k3/).

## Methodology and caveats

AI systems were used extensively for exploration, solver and verifier code, independent fresh-context audits, and manuscript preparation. Neither the arguments nor the computations have been reviewed by independent human experts, and both theorems remain conditional on the unrefereed EMW preprint. The author takes accountability for the content and any errors.
