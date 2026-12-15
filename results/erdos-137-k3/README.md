# Erdős Problem 137 (`k = 3`): `(N - 1) N (N + 1)` Is Never Powerful (Conditional on EMW)

**Status:** Settled for `k = 3` (`N >= 2`), conditional on Theorems 1.1 and 15.3 of OpenAI's December 14, 2026 Erdős-Mollin-Walsh (EMW) preprint (unrefereed). Unconditionally proves no odd `N` with `N * b^3 <= 2^132` (in particular every odd `N <= 2^66`) works.

## Overview

- **Even `N`:** Ruled out directly by EMW Theorem 1.1 (`d = 1`).
- **Odd `N`:** EMW Theorem 15.3 (`D = 1`, `v_2(N) = 0`, `C_2 = 15.625`) yields `N * b^3 < 2^131.28`, where `b` is the squarefree product of primes with odd exponent in `N` (`b <= 2^22`). Splitting by `b mod 8` (`S1`, `S2a`, `S2b`) and running an overflow-checked C++ lattice search across all `N * b^3 <= 2^132` (1,415 jobs, 9.5 CPU-hours) produces 54 distinct candidates `N`, and `N - 1` is proved non-powerful for every one (45 via a prime `< 54,121` dividing `N - 1` once; 9 via EMW's fifth-root test plus full factorization).

## Artifacts

- [`PROOF.md`](PROOF.md): Complete mathematical proof, prime-2 lattice reductions, and verification accounting.
- [`verify.py`](verify.py): Independent Python verification suite (`python3 verify.py all`).
- [`src/`](src/): Overflow-checked C++ lattice search (`search137.cpp`), independent brute-force cross-checker (`brute137.cpp`), and runner (`run.py`).
- [`witnesses-K132.json`](witnesses-K132.json): Complete refutation certificates for all 54 candidates.
- [`lean/Erdos137K3.lean`](lean/Erdos137K3.lean): Lean 4 (`v4.36.0`) formal reduction matching `FormalConjectures/ErdosProblems/137.lean` (`k = 3`), zero `sorry`, standard axioms only.
- [`LEAN_PLAN.md`](LEAN_PLAN.md) and [`NOTES.md`](NOTES.md): Formalization roadmap and sprint notes.
