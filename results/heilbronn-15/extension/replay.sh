#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++20 -Wall -Wextra -O3 -march=native scan.cpp -o "$work/scan"
for k in 1 2 3 4 5; do
    echo "Testing threshold $k"
    "$work/scan" "$k" 1 "$((341*k/14))" > "$work/hits$k.txt" 2> "$work/log$k.txt"
done
python3 check.py "$work"
