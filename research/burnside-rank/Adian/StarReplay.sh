#!/bin/sh
set -eu
d=$(mktemp -d)
trap 'rm -f "$d/labels" "$d/dir"; rmdir "$d"' EXIT
c++ -std=c++17 -O3 -I"$1/research/burnside-star/code" StarLabels.cpp -o "$d/labels"
"$d/labels"
c++ -std=c++17 -O3 -I"$1/research/burnside-star/code" StarDirection.cpp -o "$d/dir"
for k in 0 1 2 3 4 5 6
do "$d/dir" "$k"
done
