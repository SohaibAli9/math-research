#!/bin/bash
# Usage: build-filter.sh /path/to/snarkhunter-2.0b /path/to/output-dir [/path/to/Debian/usr] [census|vector]
set -euo pipefail
src=$1
out=$2
prefix=${3:-/usr}
solver=${4:-census}
case "$solver" in census|vector) ;; *) exit 2 ;; esac
here=$(cd "$(dirname "$0")" && pwd)
arch=$(gcc -print-multiarch)
mkdir -p "$out"
gcc -O3 -march=native -DWORDSIZE=32 -DMAXN=WORDSIZE -DPLUGIN='"filter.h"' \
    -I"$here" -I"$prefix/include/nauty" -I"$prefix/include" -I"$prefix/include/$arch" \
    -c "$src/snarkhunter.c" -o "$out/snarkhunter.o"
g++ -std=c++20 -Wall -Wextra -O3 -march=native -DSNARK_FILTER \
    "$here/$solver.cpp" "$out/snarkhunter.o" "$prefix/lib/$arch/libnautyW1.a" \
    -lm -o "$out/hunt"
