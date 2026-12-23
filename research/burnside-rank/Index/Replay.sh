#!/usr/bin/env bash
# codex-2f29. Use the same scanner and HWW table as the earlier affine checks.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -f "$tmp/test" "$tmp/test.cpp"; rmdir "$tmp"' EXIT
sed '/^int main(/,$d' ../AffineTurns.cpp > "$tmp/test.cpp"
cat Index.inc >> "$tmp/test.cpp"
c++ -O3 -std=c++17 -Wall -Wextra -Werror -Wno-unused-function \
    -I../../burnside-infinity/positive/Checks "$tmp/test.cpp" -o "$tmp/test"
"$tmp/test"
for cut in X Y; do
    "$tmp/test" "$cut" | python3 -B Cuts.py "$cut"
done
for radius in "$@"; do
    case "$radius" in 23|25) "$tmp/test" "$radius" ;; *) echo "Use 23 or 25" >&2; exit 1 ;; esac
done
