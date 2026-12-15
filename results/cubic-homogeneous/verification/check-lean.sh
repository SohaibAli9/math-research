#!/bin/bash
# Keep the olean files out of the source tree. Usage: check-lean.sh /path/to/build
set -euo pipefail
export LEAN_NUM_THREADS=1
here=$(cd "$(dirname "$0")" && pwd)
build=${1:?pass an external build directory}
mkdir -p "$build"
LEAN_PATH=$(cd "$build" && pwd)
export LEAN_PATH
cd "$here"
python3 certify.py
lean --version | tee "$LEAN_PATH/version.txt"
grep -q 'version 4.33.1,' "$LEAN_PATH/version.txt"
for module in Checker Graph Examples; do
    lean -j1 -M900 -DwarningAsError=true -R lean -o "$LEAN_PATH/$module.olean" "lean/$module.lean" | tee "$LEAN_PATH/$module.log"
done
cat "$LEAN_PATH/Checker.log" "$LEAN_PATH/Graph.log" "$LEAN_PATH/Examples.log" > "$LEAN_PATH/axioms.txt"
test "$(wc -l < "$LEAN_PATH/axioms.txt")" -eq 19
test "$(grep -cF 'depends on axioms: [propext, Quot.sound]' "$LEAN_PATH/axioms.txt")" -eq 18
grep -Fxq "'Homogeneous.two_iff' depends on axioms: [propext]" "$LEAN_PATH/axioms.txt"
cd "$LEAN_PATH"
leanchecker --fresh --verbose Examples
echo "PASS fresh kernel replay and axiom check"
