#!/bin/bash
# codex-2f29
set -eu
cd "$(dirname "$0")"
repo="${1:-$PWD/../../../..}"
node "$repo/research/burnside-joint/code/Central.mjs"
{
  cat "$repo/research/burnside-widths/checks/engel-lie/lie/check.mjs"
  echo
  cat Dimensions.mjs
} | node --input-type=module
