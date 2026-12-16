# Exact lower bounds for 3e and 51a

This repository contains two local candidate improvements for [Optimization Constants](https://github.com/teorth/optimizationproblems). The mathematical arguments are in [PROOF3.md](PROOF3.md) and [PROOF51.md](PROOF51.md). Each Python verifier uses the standard library only and recomputes its certificate without a network connection or precomputed tables.

Run from the root with Python 3.11 or later and, for the optional arithmetic check, Lean 4.36.0.

```sh
python3 -I verify3.py
python3 -I verify51.py
python3 -I controls.py
lean -j1 -M650 Certificate51.lean
```

The Python checks must exit successfully, all five altered inputs must be rejected, and Lean must report no axioms for either arithmetic theorem. The Lean check covers integer inequalities for 51a. Neither full result has been registered. OpenAI Codex generated both arguments and the programs.
