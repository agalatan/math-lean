#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
base="$PWD"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 - <<'PY' > "$tmp/in.txt"
import json
for (j,i),h in json.load(open("../../../burnside-collision/checks/HWW.json")):print(i,j,len(h),*h)
PY
diff -u in.txt "$tmp/in.txt"
c++ -O3 -std=c++17 Check91.cpp -o "$tmp/check91"
"$tmp/check91" run0/group2.txt level2 cols | tee "$tmp/output"
diff -u Check91.expected "$tmp/output"
c++ -O3 -std=c++17 Load.cpp -o "$tmp/load"
"$tmp/load" run0/group2.txt > "$tmp/level2"
diff -u level2 "$tmp/level2"
python3 -B Verify.py hit20 > "$tmp/Verify.expected"
diff -u Verify.expected "$tmp/Verify.expected"
tail -1 "$tmp/Verify.expected"
c++ -O3 -std=c++17 Audit/auditpc.cpp -o "$tmp/pc"
"$tmp/pc" run0/group2.txt level2
(cd Audit && python3 -B verify.py)
c++ -O3 -std=c++17 Tower.cpp -o "$tmp/tower"
cp cols "$tmp/"
cd "$tmp"
./tower 2 8 > k8
cat k8
python3 -B "$base/Chart.py" coords1.txt Subsets.csv
diff -u "$base/Subsets.csv" Subsets.csv
grep -qx 'step 2 n 40 UV 232044' k8
./tower 1 9 > k9
cat k9
grep -qx 'after 9 remain 0' k9
./tower 2 0
diff -u "$base/run0/group2.txt" group2.txt
python3 -B "$base/../Positive9/Split.py" >split.expected
diff -u "$base/split.names" split.names
if [ "${FULL:-0}" = 1 ]; then
  c++ -O3 -std=c++17 "$base/All.cpp" -o main
  ./main 20 <split >hit
  sed 's/[[:space:]]*$//' hit | LC_ALL=C sort >s1
  LC_ALL=C sort "$base/hit20" >s2
  diff -u s2 s1
  c++ -O3 -std=c++17 "$base/Audit/allsecond.cpp" -o audit
  ./audit <split >allhits
  sed 's/[[:space:]]*$//' allhits | LC_ALL=C sort >a1
  LC_ALL=C sort "$base/Audit/allhits" >a2
  diff -u a2 a1
fi
echo "OK"
