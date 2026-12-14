#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
for engine in scan envelope; do
    g++ -std=c++20 -Wall -Wextra -O3 -march=native "$engine.cpp" -o "$work/$engine"
    if [[ $engine == scan ]]; then
        last=2; log=counts; hits=hits
    else
        last=4; log=log; hits=env
    fi
    for ((k=1;k<=last;k++)); do
        echo "Running $engine, k=$k"
        "$work/$engine" "$k" 1 "$((24*k-1))" > "$work/$hits$k.txt" 2> "$work/$log$k.txt"
    done
done
python3 check.py "$work"
