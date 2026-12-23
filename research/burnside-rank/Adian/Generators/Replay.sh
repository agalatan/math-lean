#!/bin/bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
cp "$here"/*.py .
c++ -O3 -std=c++17 -Wall -Wextra -Werror "$here/Linear.cpp" -o lin
python3 -B OrderD.py
python3 -B Export.py
python3 -B Big.py ./lin
python3 -B Ship.py
for name in Forest Swept Reps; do
    cmp "$name.lean" "$here/../Audit4/$name.lean"
done
python3 -B - <<'CHECK'
from hashlib import sha256
from pathlib import Path
assert sha256(Path('Bundle.lean').read_bytes()).hexdigest() == '56e770c108e99929b0316f268f2424aa7ad0c455902a17585bab755ea68ebbfd'
CHECK
if [[ -n ${1:-} ]]; then
    cp Bundle.lean "$1"
fi
echo 'The four certificate files match.'
