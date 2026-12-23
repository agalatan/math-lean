# Two separate Lean checks

[Verify.py](Verify.py) checks 59 modules. There are two additional
checks that use some of those sources. The first uses only standard
Lean axioms. The second uses the upstream PC rank check for the
necessity direction at depth six. Its sufficiency direction does
not need that computation.

Use Lean 4.36.0, a matching Mathlib and an existing project build
through Burnside5.Core.EngelCriterion. In an environment with these
dependencies on LEAN_PATH, run from the package root

~~~sh
set -e
out=$(mktemp -d)
mkdir -p "$out/Audit7"
export LEAN_PATH="$out:$LEAN_PATH"
lean -j2 -s 131072 -DwarningAsError=true --root "$REPO/research/burnside-frontier/lean" \
  -o "$out/StatementAndAdjacency.olean" "$REPO/research/burnside-frontier/lean/StatementAndAdjacency.lean"
for f in Shear Criterion; do
  lean -j2 -s 131072 -DwarningAsError=true -o "$out/Audit7/$f.olean" "Audit7/$f.lean"
done
for f in SplitProjection EngelSixMirror; do
  lean -j2 -s 131072 -DwarningAsError=true "Extras/$f.lean" > "$out/$f.check"
  diff -u "Extras/$f.check" "$out/$f.check"
done
~~~

Compare [SplitProjection](Extras/SplitProjection.check) and
[EngelSixMirror](Extras/EngelSixMirror.check).
