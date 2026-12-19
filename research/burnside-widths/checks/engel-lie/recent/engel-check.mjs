// recent/engel-check.mjs
// Run with Node.js >= 20. No dependencies or network. All arithmetic is exact.
import assert from "node:assert/strict";

const N = 10;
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

function rank(rows, degree) {
  const end = size(degree);
  const pivots = new Map();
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
for (let n = 2; n <= 6; n++) {
  for (const v of layer) variables.push({ v, cost: n - 1 });
  if (n < 6) layer = layer.flatMap((v) => [comm(x, v), comm(y, v)]);
}
variables.push({ v: pow(x, 5), cost: 4 }, { v: pow(y, 5), cost: 4 });

// Enumerate the lower interpolation grid. We need the span, not the
// individual coefficients, so evaluate directly at every grid point.
function grid(z, fixedT) {
  const out = [];
  function visit(u, start, repeats, budget) {
    out.push(P(u));
    for (let i = start; i < variables.length; i++) {
      const { v, cost } = variables[i];
      if (cost > budget || (i === start && repeats === 4)) continue;
      visit(times(u, v), i, i === start ? repeats + 1 : 1, budget - cost);
    }
  }
  if (fixedT === undefined) visit(z, 0, 0, 5);
  else visit(times(z, pow(c, fixedT)), 1, 0, 5);
  return out;
}

const ordinary = base.slice(0, 5).map((z) => grid(z));
const fixed = lines.slice(0, 5).map((t) => grid(y, t));
let lowCount = 0, highCount = 0;
for (let i = 0; i < 6; ++i) {
  for (let j = i + 1; j < 6; ++j) {
    for (let k = j + 1; k < 6; ++k) {
      const indices = [i, j, k];
      const rows = indices.flatMap((r) => low[r]);
      assert.equal(rank(rows, 7), 15);
      assert.equal(rank([...rows, target], 7), k === 5 ? 15 : 16);
      lowCount++;
      if (k !== 5) continue;
      const extra = [P(c)];
      for (const a of indices) for (const b of indices)
        extra.push(times(low[a][0], low[b][0]));
      for (let t = 0; t < 5; ++t) {
        const columns = [...ordinary[i], ...ordinary[j], ...fixed[t], ...extra];
        assert.equal(rank(columns, 10), 143);
        assert.equal(rank([...columns, target], 10), 144);
        highCount++;
      }
    }
  }
}
console.log("Grid sizes", ordinary[0].length, fixed[0].length);
console.log("Passed", lowCount, "degree-7 and", highCount, "degree-10 tests.");

// Additional checks for the affine obstruction.
const low8 = base.map((z) => {
  const values = [one, c, pow(c, 2), pow(c, 3), b, d, times(c,b), times(c,d),
    comm(x,b), comm(y,b), comm(y,d)];
  return values.map((v) => P(times(z,v)));
});
assert.deepEqual(plus(plus(target, low8[5][5]), low8[5][10], -1)
  .slice(0, size(8)), zero().slice(0, size(8)));
let eights = 0, fours = 0;
for (let i = 0; i < 6; i++) {
  for (let j = i + 1; j < 6; j++) {
    for (let k = j + 1; k < 6; k++) {
      const trio = [i,j,k];
      assert.equal(rank(trio.flatMap((r) => low8[r]), 8), 33);
      eights++;
      for (let l = k+1; l < 6; l++) {
        const rows = [...trio,l].flatMap((r) => low[r]);
        assert.equal(rank(rows, 7), 20);
        assert.equal(rank([...rows, target], 7), l === 5 ? 20 : 21);
        fours++;
      }
    }
  }
}
console.log("Passed", eights, "degree-8 and", fours, "four-line tests.");

// Fix the second coordinate on Y and on one other active line.
let tests=0;
for(let i=0;i<5;i++){
  const fixedI = lines.slice(0,5).map(t=>grid(base[i],t));
  for(let j=i+1;j<5;j++)for(let k=j+1;k<5;k++) {
    const ix=[i,j,k,5];
    const extra=[P(c),...ix.flatMap(a=>ix.map(b=>times(low[a][0],low[b][0])))];
    for(let t=0;t<5;t++)for(let u=0;u<5;u++){
      const rows=[...fixedI[u],...ordinary[j],...ordinary[k],...fixed[t],...extra];
      assert.equal(rows.length,255);
      assert.equal(rank(rows,10),173);
      assert.equal(rank([...rows,target],10),174);
      tests++;
    }
  }
}
assert.equal(tests,250);
console.log("Passed",tests,"degree-10 four-line obstructions.");
