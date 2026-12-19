# Search.sh
# Run with bash Search.sh. It keeps the original traces untouched.
set -eu
mkdir -p rerun
node Expand.mjs > rerun/expand.log
node Midpoint.mjs
g++ -O3 -std=c++17 Beam.cpp -o rerun/beam
node -e "for(let {u} of require('./start.json').slice(0,6))console.log(u)" >rerun/initial
for n in 1 2 3 4 5 6; do
  sed -n "${n}p" rerun/initial | rerun/beam 120 32 15 3 0 >rerun/raw$n
  sed -n "${n}p" rerun/initial | rerun/beam 1100 55 15 7 0 >rerun/large$n
done
for n in 1 2 3 4; do
  sed -n "${n}p" mid.txt | rerun/beam 350 42 15 4 0 >rerun/mid$n
done
