#!/usr/bin/env bash
# Manual replay. Keep the environment, binaries, logs and large lists outside git.
set -euo pipefail
cd "$(dirname "$0")"
mode="${1:-quick}"
case "$mode" in
    quick|full) ;;
    *) printf 'usage: bash run.sh [quick|full]\n' >&2; exit 2 ;;
esac
data="${RECORDS_DATA:-/root/data/math-research/bonsai-records}"
mkdir -p "$data"
output=$(mktemp -d "$data/replay.XXXXXXXX")
printf 'Replay directory %s\n' "$output"
export UV_PROJECT_ENVIRONMENT="$data/verify-env"
export UV_CACHE_DIR="$data/uv-cache"
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
export RAYON_NUM_THREADS=1 UV_CONCURRENT_BUILDS=1 UV_CONCURRENT_INSTALLS=1
uv sync --frozen
python="$UV_PROJECT_ENVIRONMENT/bin/python"
"$python" -c 'import sys, flint; print(sys.version); print(flint.__version__, flint.__FLINT_VERSION__)'
"$python" verify.py
"$python" structural.py
"$python" three_levels.py
"$python" four_levels.py
for file in stream placements small_orders stems; do
    g++ -O3 -std=c++17 -Wall -Wextra -Wpedantic "$file.cpp" -o "$output/$file"
done
if [[ $mode == quick ]]; then
    components=11
    trees=12
    bases=11
    stems=11
else
    components=20
    trees=21
    bases=19
    stems=18
    "$python" verify.py --through 8
    "$python" factors.py --through 15
fi
"$output/small_orders" "$trees" | tee "$output/small_orders.log"
for ((m=2; m<=stems; m++)); do
    "$output/stream" "$((m+1))" only | "$output/stems" "$m"
done > "$output/stem-pairs.txt"
"$python" check_stems.py "$output/stem-pairs.txt"
for ((m=2; m<=bases; m++)); do
    "$output/stream" "$((m+1))" only | "$output/placements" "$m"
done > "$output/placement-pairs.txt"
"$python" check_placements.py "$output/placement-pairs.txt" | tee "$output/placements.log"
if [[ $mode == full ]]; then
    "$python" crosscheck.py --full --placements "$output/placement-pairs.txt"
    "$python" patterns.py | tee "$output/patterns.log"
    "$python" bounded.py | tee "$output/bounded.log"
    "$python" eleven.py --workdir "$output" | tee "$output/eleven.log"
else
    "$python" crosscheck.py --placements "$output/placement-pairs.txt"
    "$python" patterns.py --max-branch 5
    "$python" bounded.py --max-branch 5
fi
# A fresh folder forces all factorizations to be recomputed. The second test
# reuses digests of high factors and re-factors the low-degree columns.
"$python" stream_rank.py "$output/stream" --through "$components" \
    --checkpoints "$output/checkpoints" | tee "$output/rank.log"
"$python" mixed.py "$output/stream" --through "$components" \
    --checkpoints "$output/checkpoints" | tee "$output/mixed.log"
printf 'PASS %s replay in %s\n' "$mode" "$output"
