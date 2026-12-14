#!/usr/bin/env bash
set -euo pipefail

# Run from repository root (/root/hobby/math-research)
D="results/heilbronn-15/neon-search"

OUT=$(mktemp -d)
echo "Replay directory $OUT"
g++ -O3 -march=native -std=c++20 -Wall -Wextra "$D/solver.cpp" -o "$OUT/solver"

# 1. Self-test geometry & bounded-variable simplex
"$OUT/solver" selftest results/heilbronn-15/inputs/config_n15.json results/heilbronn-15/inputs/config_n16.json

# 2. Single-worker bounded search campaign (140s on n=16, 70s on n=15)
{
  echo "=== CAMPAIGN N=16 (140s, seed=2026121401) ==="
  "$OUT/solver" search 16 140 2026121401 "$OUT" results/heilbronn-15/inputs/config_n15.json results/heilbronn-15/inputs/config_n16.json
  echo "=== CAMPAIGN N=15 (70s, seed=2026121402) ==="
  "$OUT/solver" search 15 70 2026121402 "$OUT" results/heilbronn-15/inputs/config_n15.json results/heilbronn-15/inputs/config_n16.json
} 2>&1 | tee "$OUT/campaign.log"

# 3. High-precision polishing and exact Fraction verification (zero float round-trip)
uv run --locked python "$D/verify_and_refine.py" polish "$OUT/n16_best_overall.json" "$OUT/n16_best_overall_verified.json"
uv run --locked python "$D/verify_and_refine.py" polish "$OUT/n16_best_distinct.json" "$OUT/n16_best_distinct_verified.json"
uv run --locked python "$D/verify_and_refine.py" polish "$OUT/n15_best_overall.json" "$OUT/n15_best_overall_verified.json"
uv run --locked python "$D/verify_and_refine.py" polish "$OUT/n15_best_distinct.json" "$OUT/n15_best_distinct_verified.json"
