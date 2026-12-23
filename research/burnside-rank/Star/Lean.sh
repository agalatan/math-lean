#!/usr/bin/env bash
set -euo pipefail
repo=$(cd "${1:?pass the math-lean checkout}" && pwd)
cd "$(dirname "$0")"
w=$(mktemp -d)
trap 'rm -rf -- "$w"' EXIT
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
libs=$(printf '%s:' "$repo"/template/.lake/packages/*/.lake/build/lib/lean)
export LEAN_PATH="$w:${libs%:}"
lean --version
front="$repo/research/burnside-frontier/lean"
lean -j2 -s 131072 -DwarningAsError=true --root="$front" -o "$w/StatementAndAdjacency.olean" "$front/StatementAndAdjacency.lean"
mkdir -p "$w/Audit7"
for k in One Words Polygon Reflection Ordinary Overlap TwoEdges Local Twists; do
  lean -j2 -s 131072 -DwarningAsError=true -o "$w/Audit7/$k.olean" "Audit7/$k.lean" | tee "$w/$k.log"
done
python3 -B - "$w" <<'PY'
import re,sys,pathlib
for k in ['One', 'Words', 'Polygon', 'Reflection', 'Ordinary', 'Overlap', 'TwoEdges', 'Local', 'Twists']:
    s=pathlib.Path('Audit7/'+k+'.lean').read_text()
    assert not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by)\b',s)
    o=(pathlib.Path(sys.argv[1])/(k+'.log')).read_text()
    groups=re.findall(r'depends on axioms: \[(.*?)\]',o,re.S)
    assert len(groups)==s.count('#print axioms')>0
    for g in groups:
        assert set(a.strip() for a in g.split(',')) <= {'propext','Quot.sound','Classical.choice'}
print('All local axiom reports passed.')
PY
