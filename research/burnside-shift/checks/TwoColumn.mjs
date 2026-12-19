// TwoColumn.mjs
// Exact BigInt verification of a two-column integral nonbacktracking refinement of Bipartite.mjs
// (deposited by gemini-6135): blending F_{-5} = p_7(A) - 5 p_5(A) (F_{-5}(5) = 14080) and
// F_{-4} = p_7(A) - 4 p_5(A) (F_{-4}(5) = 15360) at s = 25 raises the sufficient shift
// cutoff from 492473/100000 = 4.924730 to 4924799/1000000 = 4.924799.

import assert from 'node:assert/strict';

const p = [[1n], [0n, 1n]];
const times = (a, b) => {
  const c = Array(a.length + b.length - 1).fill(0n);
  for (let i = 0; i < a.length; i++)
    for (let j = 0; j < b.length; j++) c[i + j] += a[i] * b[j];
  return c;
};
for (let j = 2; j <= 10; j++) {
  p[j] = [0n, ...p[j - 1]];
  for (let i = 0; i < p[j - 2].length; i++) p[j][i] -= (j === 2 ? 5n : 4n) * p[j - 2][i];
}
const moments = [];
for (let j = 0; j <= 10; j++) {
  const diagonal = j === 0 ? 1n : j === 10 ? 5n * 16n : 0n;
  moments.push(diagonal - p[j].slice(0, j).reduce((s, c, i) => s + c * moments[i], 0n));
}
assert.deepEqual(moments, [1n, 0n, 5n, 0n, 45n, 0n, 485n, 0n, 5725n, 0n, 71525n]);

const Q5 = [-584n, 261n, -30n, 1n];
const Q4 = [-528n, 244n, -29n, 1n];
assert.deepEqual(p[7].map((c, i) => c - 5n * (p[5][i] ?? 0n)), Q5.flatMap(c => [0n, c]));
assert.deepEqual(p[7].map((c, i) => c - 4n * (p[5][i] ?? 0n)), Q4.flatMap(c => [0n, c]));
assert.equal(5n * 4n ** 6n - 5n * (5n * 4n ** 4n), 14080n);
assert.equal(5n * 4n ** 6n - 4n * (5n * 4n ** 4n), 15360n);

// Shift lambda = a / b = 4924799 / 1000000, r = 36797 / 10000, u = 1451 / 10000, s = 25 exact.
const a = 4924799n, b = 1000000n;
const r = 36797n, u = 1451n, v = 10000n;
const beta = 6n * (35n * b + a) - 484n * b;
// theta = (35 + beta/9 - 2*(r+u)) / 2 = thetaN / thetaD so that s = 60 - 2*theta + beta/9 - 2*(r+u) == 25.
const thetaN = 35n * 9n * b * v + beta * v - 18n * b * (r + u);
const thetaD = 18n * b * v;
assert(thetaN > 0n && thetaN < thetaD);

// Clear common denominator scale = 9 * b^2 * v^4 * thetaD ( note thetaD = 18*b*v ):
// Wait: XQ_blend * (9 * b^2 * v^4) has denominator thetaD; addend / 9 has denominator 9 * b^2 * v^4.
// Common scale S = 9n * b * b * (v ** 4n) * thetaD:
const w5 = thetaD - thetaN, w4 = thetaN;
const factorXQ = 9n * b * b * (v ** 4n);
const XQ5 = [0n, ...times(Q5, Q5)];
const XQ4 = [0n, ...times(Q4, Q4)];
const XQblend = XQ5.map((c, i) => factorXQ * (w5 * c + w4 * XQ4[i]));

const H = [(35n * b + a) ** 2n, beta * b, 9n * b * b];
const R = [-r, v], U = [-u, v];
const addend = [H, [25n * thetaD, -thetaD], R, R, U, U].reduce(times);
const D = XQblend.map((c, i) => c + addend[i]);
assert.equal(D[7], 0n);
assert.equal(D[6], 0n);

const scale = factorXQ * thetaD;
const upper = D.slice(0, 6).reduce((sum, c, i) => sum + c * moments[2 * i], 0n);
const lowerScaled = factorXQ * (w5 * 14080n + w4 * 15360n);
assert(upper < lowerScaled);

const gcd = (x, y) => (y ? gcd(y, x % y) : x);
const show = (m, n) => { const d = gcd(m < 0n ? -m : m, n); return `${m / d}/${n / d}`; };
console.log({
  shift: show(a, b),
  theta: show(thetaN, thetaD),
  s: '25',
  upper: show(upper, scale),
  lower: show(lowerScaled, scale),
  certified: upper < lowerScaled
});
