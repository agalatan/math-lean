// recent/engel12-check.mjs
// Run with Node.js >= 20. No dependencies or network. All arithmetic is exact.
import assert from "node:assert/strict";

const N = 12;
const size = (n) => 2 ** (n + 1) - 1;
const dim = size(N);
const zero = () => new Uint8Array(dim);
const one = zero();
one[0] = 1;
const x = one.slice(), y = one.slice();
x[1] = y[2] = 1;
const mod = (a) => ((a % 5) + 5) % 5;

function plus(a, b, scale = 1) {
  const c = zero();
  for (let i = 0; i < dim; ++i) c[i] = mod(a[i] + scale * b[i]);
  return c;
}

// The index of a word is its binary code 1word minus one, X=0 and Y=1.
function times(a, b) {
  const c = zero();
  for (let i = 0; i < dim; ++i) {
    if (a[i] === 0) continue;
    const di = 31 - Math.clz32(i + 1);
    for (let j = 0; j < size(N - di); ++j) {
      if (b[j] === 0) continue;
      const k = (i << (31 - Math.clz32(j + 1))) + j;
      c[k] = (c[k] + a[i] * b[j]) % 5;
    }
  }
  return c;
}

function pow(a, n) {
  let z = one;
  for (let i = 0; i < n; ++i) z = times(z, a);
  return z;
}
function inverse(a) {
  const z = plus(one, a, -1);
  let b = one;
  for (let i = 0; i < N; ++i) b = plus(one, times(z, b));
  assert.deepEqual(times(a, b), one);
  return b;
}
const comm = (a, b) => times(times(a, b), times(inverse(a), inverse(b)));
const P = (a) => pow(plus(a, one, -1), 5);

function rank(rows, degree, pivots = new Map()) {
  const end = size(degree);

  for (const row of rows) {
    const v = row.slice(0, end);
    for (let i = 0; i < end; i++) {
      if (v[i] === 0) continue;
      const u = pivots.get(i);
      if (u) {
        const f = 5 - v[i];
        for (let j = i; j < end; j++) v[j] = (v[j] + f * u[j]) % 5;
      } else {
        const f = [0, 1, 3, 2, 4][v[i]];
        for (let j = i; j < end; j++) v[j] = (v[j] * f) % 5;
        pivots.set(i, v);
        break;
      }
    }
  }
  return pivots.size;
}

let engel = x;
for (let i = 0; i < 6; i++) engel = comm(y, engel);
const target = plus(engel, one, -1);

const lines = [0, 1, 2, 3, 4, 5]; // 5 denotes the Y line.
const base = lines.map((r) => (r === 5 ? y : times(x, pow(y, r))));
const c = comm(x, y);
const b = comm(x, c), d = comm(y, c);
const low = base.map((z) => {
  const A = P(z);
  const T = plus(P(times(z, c)), A, -1);
  const Q = plus(zero(), plus(plus(P(times(z, pow(c, 2))), A, -1), T, -2), 3);
  return [A, plus(T, Q, -1), Q, plus(P(times(z, b)), A, -1),
    plus(P(times(z, d)), A, -1)];
});
assert.deepEqual(plus(target, low[5][4]).slice(0, size(7)), zero().slice(0, size(7)));

const variables = [];
let layer = [c];
for (let n = 2; n <= 8; n++) {
  for (const v of layer) variables.push({ v, cost: n - 1 });
  if (n < 8) layer = layer.flatMap((v) => [comm(x, v), comm(y, v)]);
}
variables.push({ v: pow(x, 5), cost: 4 }, { v: pow(y, 5), cost: 4 });

// Enumerate the lower interpolation grid. We need the span, not the
// individual coefficients, so evaluate directly at every grid point.
function grid(z, active = true) {
  const out = [];
  function visit(u, start, repeats, budget) {
    out.push(P(u));
    for (let i = start; i < variables.length; i++) {
      const { v, cost } = variables[i];
      if (cost - (active ? 0 : 1) > budget || (i === start && repeats === 4)) continue;
      visit(times(u, v), i, i === start ? repeats + 1 : 1, budget - cost + (active ? 0 : 1));
    }
  }
  if (active) visit(z, 0, 0, 7);
  else visit(z, 1, 0, 2);
  return out;
}

const samples = base.map((u) => grid(u));
const inactive = [1,2,3,4].flatMap((t) => grid(pow(c, t), false));
console.log("Grid sizes", samples[0].length, inactive.length);
const weights = [0,1,2,2,2];
for (const ix of [[0,1,5],[0,2,5],[0,1,2,5]]) {
  const pairs = [];
  for (const i of ix) for (const j of ix) {
    for (let a = 0; a < 5; a++) for (let b = 0; b < 5; b++) {
      if (weights[a] + weights[b] <= 2) pairs.push(times(low[i][a], low[j][b]));
    }
  }
  const pivots = new Map();
  const r = rank([...ix.flatMap((i) => samples[i]), ...pairs], 12, pivots);
  const a = rank([target], 12, new Map(pivots));
  const s = rank(inactive, 12, pivots);
  const b = rank([target], 12, new Map(pivots));
  assert.equal(pairs.length, 10 * ix.length ** 2);
  if (ix.length === 4) assert.equal(s, b);
  else assert.deepEqual([r, a, s, b], [686, 687, 687, 688]);
  console.log(ix, "Passed. Ranks with inactive roots", s, b);
}
