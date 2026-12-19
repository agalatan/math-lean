#!/usr/bin/env bash
# Give a project of this checkout its Lean packages (Mathlib and its dependencies) without one copy per worktree.
#
#   scripts/packages.sh [--seed DIR] <project> [<project> ...]
#   scripts/packages.sh --all
#
# Mathlib with its compiled files is several GB. Lake puts the dependencies of a package in `<project>/.lake/packages`,
# so every project of every worktree would get its own copy. Instead this links `<project>/.lake/packages` to a store
# shared by all checkouts whose pins agree:
#
#   $MATH_LEAN_PACKAGES/packages-<key>      key = first 16 hex digits of sha256(lean-toolchain + the name and
#                                           revision of every package in lake-manifest.json)
#   default MATH_LEAN_PACKAGES: the directory `math-lean-packages` beside the main checkout
#
# Two projects with the same toolchain and the same Mathlib share one store, in every worktree; a project that
# moves to another Mathlib gets another store, and nothing moves under a running build. Then the compiled Mathlib is
# fetched once per store (`lake exe cache get`), unless the store's stamp says that it was.
#
# - `<project>/.lake/packages` missing or a symlink: (re)linked to the store of the project's current pins.
# - a real directory there: the project's private packages; left alone.
# - --seed DIR: fill a new store with a copy-on-write clone of an existing packages tree at the same revisions
#   (macOS APFS `cp -c`: instant, no extra disk), for example the store of another repository. The revisions are
#   checked afterwards.
# Run it once after creating a worktree, and again after a change of `lake-manifest.json` or `lean-toolchain`,
# before the first `lake` command. Never delete a store that another checkout links to.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
common=$(git -C "$root" rev-parse --path-format=absolute --git-common-dir)
store_root=${MATH_LEAN_PACKAGES:-$(dirname "$(dirname "$common")")/math-lean-packages}
seed=
if [ "${1:-}" = --seed ]; then seed=$2; shift 2; fi
[ $# -ge 1 ] || { sed -n '2,6p' "$0"; exit 2; }
if [ "$1" = --all ]; then set -- $(python3 "$root/scripts/projects.py" list); fi

pins() {  # name and revision of every Git package of a manifest, sorted
  python3 - "$1" <<'PY'
import json, sys
for p in sorted(json.load(open(sys.argv[1]))["packages"], key=lambda p: p["name"]):
    if p.get("type", "git") == "git":
        print(p["name"], p["rev"])
PY
}

check_pins() {  # every checkout present in the store is at the revision the manifest pins
  local dir=$1 manifest=$2 name rev have
  while read -r name rev; do
    [ -e "$dir/$name/.git" ] || continue
    have=$(git -C "$dir/$name" rev-parse --verify HEAD 2>/dev/null || echo unreadable)
    [ "$have" = "$rev" ] || { echo "package store $dir: $name is at $have, the manifest pins $rev" >&2; return 1; }
  done < <(pins "$manifest")
}

for project in "$@"; do
  project=${project%/}; dir="$root/$project"
  [ -f "$dir/lake-manifest.json" ] || { echo "$project: no lake-manifest.json" >&2; exit 2; }
  key=$( { cat "$dir/lean-toolchain"; pins "$dir/lake-manifest.json"; } | shasum -a 256 | cut -c1-16)
  store="$store_root/packages-$key"
  link="$dir/.lake/packages"
  if [ -d "$link" ] && [ ! -L "$link" ]; then
    echo "$project: .lake/packages is a real directory (private packages); left alone"; continue
  fi
  mkdir -p "$store_root" "$dir/.lake"
  lock="$store.lock"
  until mkdir "$lock" 2>/dev/null; do echo "waiting for $lock (another setup of this store)"; sleep 5; done
  trap 'rmdir "$lock" 2>/dev/null || true' EXIT
  if [ ! -d "$store" ]; then
    if [ -n "$seed" ]; then
      echo "$project: cloning $seed into $store"
      cp -c -R "$seed" "$store" 2>/dev/null || cp -R "$seed" "$store"
      rm -f "$store/.cache-stamp"
    else
      mkdir "$store"
    fi
  fi
  ln -sfn "$store" "$link"
  check_pins "$store" "$dir/lake-manifest.json"
  if [ ! -f "$store/.cache-stamp" ]; then
    if grep -q '"name": "mathlib"' "$dir/lake-manifest.json"; then
      echo "$project: fetching the compiled Mathlib into $store"
      (cd "$dir" && lake exe cache get)
    fi   # without Mathlib there is nothing to fetch: Lake clones the pinned packages at the first build
    check_pins "$store" "$dir/lake-manifest.json"
    date -u +%Y-%m-%dT%H:%M:%SZ > "$store/.cache-stamp"
  fi
  rmdir "$lock"; trap - EXIT
  echo "$project: .lake/packages -> $store"
done
