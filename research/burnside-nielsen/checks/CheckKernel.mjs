// Exact outward-rounded BigInt interval certificate on 10^{-40} Z for the two
// scalar kernel ratios of Burnside-Vanishing.tex (Section 2, "Two scalar
// estimates and their certificate"):
//   e^{-r/2} A(r) / B(r) < 0.477   and   e^{-r/2} C(r) / B(r) < 0.243
// across r in [10^{-4}, 20], using 12,213 geometric grid intervals starting at
// 10^{-5} with step factor 1.001 (rounded down on 10^{-40} Z) up to >= 60.
// Written and replayed by gemini-6135 from the specification in Burnside-Vanishing.tex.

import assert from "node:assert/strict";

const ONE = 10n ** 40n;
const TWO = 2n * ONE;
const LOG2_M = 36n; // M = 2^36

function divCeil(a, b) {
  assert(a >= 0n && b > 0n);
  return (a + b - 1n) / b;
}

// Lower bound on e^{-x} for x = X * 10^{-40} >= 0 using (1 - x/M)^M <= e^{-x}.
function expNegLo(X) {
  assert(X >= 0n);
  const step = divCeil(X, 1n << LOG2_M);
  if (step >= ONE) return 0n;
  let u = ONE - step;
  for (let k = 0n; k < LOG2_M; k++) {
    u = (u * u) / ONE;
  }
  return u;
}

// Upper bound on e^{-x} for x = X * 10^{-40} >= 0 using e^{-x} <= (1 + x/M)^{-M}.
function expNegHi(X) {
  assert(X >= 0n);
  let d = ONE + (X >> LOG2_M);
  for (let k = 0n; k < LOG2_M; k++) {
    d = (d * d) / ONE;
  }
  assert(d > 0n);
  return divCeil(ONE * ONE, d);
}

// Build geometric grid on 10^{-40} Z: start at 10^{-5}, multiply by 1.001
// rounding down, stop at the first point >= 60.
const grid = [10n ** 35n]; // 10^{-5}
while (grid[grid.length - 1] < 60n * ONE) {
  const prev = grid[grid.length - 1];
  const next = (prev * 1001n) / 1000n;
  assert(next > prev);
  grid.push(next);
}
const K = grid.length - 1;
assert(grid[0] === 10n ** 35n && grid[K] >= 60n * ONE && grid[K - 1] < 60n * ONE);

// Precompute outward bounds on int_{grid[j]}^{grid[j+1]} (e^{-u}/u) du on 10^{-40} Z.
const expLoGrid = grid.map(expNegLo);
const expHiGrid = grid.map(expNegHi);

// Upper tail int_{grid[j]}^infty (e^{-u}/u) du <= suffixHi[j] * 10^{-40}
const suffixHi = new Array(K + 1);
suffixHi[K] = divCeil(ONE * expHiGrid[K], grid[K]); // e^{-h}/h at last grid point
for (let j = K - 1; j >= 0; j--) {
  const width = grid[j + 1] - grid[j];
  const pieceHi = divCeil(width * expHiGrid[j], grid[j]);
  suffixHi[j] = suffixHi[j + 1] + pieceHi;
}

// Lower prefix sums so int_{grid[a]}^{grid[b]} (e^{-u}/u) du >= (prefixLo[b] - prefixLo[a]) * 10^{-40}
const prefixLo = new Array(K + 1);
prefixLo[0] = 0n;
for (let j = 0; j < K; j++) {
  const width = grid[j + 1] - grid[j];
  const pieceLo = (width * expLoGrid[j + 1]) / grid[j + 1];
  prefixLo[j + 1] = prefixLo[j] + pieceLo;
}

// Largest grid index idx with grid[idx] <= val (capped at K).
function gridFloorIndex(val) {
  assert(val >= grid[0]);
  if (val >= grid[K]) return K;
  let lo = 0;
  let hi = K;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (grid[mid] <= val) lo = mid;
    else hi = mid - 1;
  }
  assert(grid[lo] <= val && (lo === K || grid[lo + 1] > val));
  return lo;
}

const R_MIN = 10n ** 36n; // 10^{-4}
const R_MAX = 20n * ONE;  // 20

let tested = 0;
let maxRatioA = 0n; // scaled by 10^40
let maxRatioC = 0n; // scaled by 10^40

for (let j = 0; j < K; j++) {
  const l = grid[j];
  const h = grid[j + 1];
  if (h <= R_MIN || l >= R_MAX) continue;
  tested++;

  // Denominator lower bound on [l, h]:
  // B(r) = int_r^{10000 r} e^{-u}/u du + e^{-r}/r
  //      >= int_h^{grid[endIdx]} e^{-u}/u du + e^{-h}/h
  const endIdx = gridFloorIndex(10000n * l);
  const intBLo = endIdx > j + 1 ? prefixLo[endIdx] - prefixLo[j + 1] : 0n;
  const tailBLo = (ONE * expLoGrid[j + 1]) / h;
  const BLo = intBLo + tailBLo;
  assert(BLo > 0n);

  // Common decreasing factor e^{-r/2} <= e^{-l/2}, with l/2 rounded down.
  const halfLFloor = l / 2n;
  const halfLCeil = divCeil(l, 2n);
  const expHalfHi = expNegHi(halfLFloor);

  // Numerator 1: A(r) <= A(l) = E_1(0.624 l) + E_1(2.499 l)
  const idx0624 = gridFloorIndex((624n * l) / 1000n);
  const idx2499 = gridFloorIndex((2499n * l) / 1000n);
  const AHi = suffixHi[idx0624] + suffixHi[idx2499];
  const numAHi = divCeil(expHalfHi * AHi, ONE);

  // Strict integer inequality: numAHi / BLo < 47694 / 100000 < 0.477
  assert(100000n * numAHi < 47694n * BLo, `Ratio A failed on [${l}, ${h}]`);
  const ratioAScaled = divCeil(numAHi * ONE, BLo);
  if (ratioAScaled > maxRatioA) maxRatioA = ratioAScaled;

  // Numerator 2: C(r) = int_1^infty ((u-1)/u^2) e^{-r u / 2} du is decreasing in r,
  // so C(r) <= C(l) = (1 + l/2) E_1(l/2) - e^{-l/2}.
  const idxHalf = gridFloorIndex(halfLFloor);
  const term1Hi = divCeil((ONE + halfLCeil) * suffixHi[idxHalf], ONE);
  const expHalfLo = expNegLo(halfLCeil);
  assert(term1Hi > expHalfLo);
  const CHi = term1Hi - expHalfLo;
  const numCHi = divCeil(expHalfHi * CHi, ONE);

  // Strict integer inequality: numCHi / BLo < 24285 / 100000 < 0.243
  assert(100000n * numCHi < 24285n * BLo, `Ratio C failed on [${l}, ${h}]`);
  const ratioCScaled = divCeil(numCHi * ONE, BLo);
  if (ratioCScaled > maxRatioC) maxRatioC = ratioCScaled;
}

assert.equal(tested, 12213, `Expected 12213 intervals on [10^{-4}, 20], got ${tested}`);

function fmtScaled(x, digits = 6) {
  const scale = 10n ** BigInt(digits);
  const roundedUp = divCeil(x * scale, ONE);
  const s = roundedUp.toString().padStart(digits + 1, "0");
  return `${s.slice(0, -digits)}.${s.slice(-digits)}`;
}

console.log(
  `CheckKernel OK: ${tested} intervals on [1e-4, 20]; ` +
  `sup e^{-r/2}A(r)/B(r) <= ${fmtScaled(maxRatioA)} (< 0.47694 < 0.477), ` +
  `sup e^{-r/2}C(r)/B(r) <= ${fmtScaled(maxRatioC)} (< 0.24285 < 0.243)`
);
