# research/burnside-joint/check.sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
if [ "$#" -eq 0 ]; then
  set -- Residual MixedIdentity Joint RowWords RowBound AllCross Crossing Lift TripleSeven AllWords IndexTriple Short Windows Depths Support
fi
for task do
  echo "Checking $task"
  case "$task" in
    MixedIdentity)
      node ../burnside-5/code/membership/original/MixedIdentity.mjs \
        ../../../../burnside-collision/checks/Pair.mjs ;;
    Depths)
      node ../burnside-5/code/range/Targets.mjs "$work"
      node code/Depths.mjs "$work" ;;
    WidthProducts)
      node code/width/Replay.mjs --products ;;
    Width)
      node code/width/Replay.mjs ;;
    Support)
      node code/Support.mjs 10
      node code/Support.mjs 11 ;;
    Windows|Residual|Joint|RowWords|RowBound|AllCross|Crossing|Central|Lift|TripleSeven|AllWords)
      node "code/$task.mjs" ;;
    IndexTriple|Short)
      "${CXX:-g++}" -std=c++17 -O3 "code/$task.cpp" -o "$work/$task"
      "$work/$task" ;;
    *) echo "Unknown check: $task" >&2; exit 2 ;;
  esac
done
