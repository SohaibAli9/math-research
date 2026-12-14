#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?pass the path to the clean Shoal checkout}"
test "$(git rev-parse HEAD)" = c60c16c5d8dd0852233b41d6ae53e2152d07cf19
test -z "$(git status --porcelain --ignored)"
route=routes/codex/wang296-n16-reinsert
sandbox(){
    bwrap --unshare-all --die-with-parent --clearenv --ro-bind /usr /usr \
        --symlink usr/lib /lib --symlink usr/lib64 /lib64 --ro-bind "$PWD" /src \
        --ro-bind "$here/probe.py" /probe.py --chdir /src --dev /dev --proc /proc \
        -- /usr/bin/python3 -B "$@"
}
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
sandbox "$route/complete.py" 2>"$work/partitions" | cmp - "$route/n16.txt"
cmp "$work/partitions" "$here/partitions.txt"
sandbox verify.py "$route" | cmp - "$here/project-check.txt"
sandbox /probe.py
