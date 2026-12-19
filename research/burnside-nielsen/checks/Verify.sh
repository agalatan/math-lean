# Burnside-Nielsen/Verify.sh
set -eu
node Nielsen.mjs
node ExactAngle.mjs
node Mode.mjs
node Overlap.mjs
node Trace6.mjs
python3 Check.py
g++ -std=c++17 -O3 -march=native -ffast-math Seven.cpp -o Seven
./Seven
node Extremes.mjs
node Vector.mjs
node Thresholds.mjs
g++ -std=c++17 -O3 -march=native -ffast-math Eight.cpp -o Eight
./Eight
