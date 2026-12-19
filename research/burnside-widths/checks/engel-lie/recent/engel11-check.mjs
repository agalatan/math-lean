// recent/engel11-check.mjs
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
function grid(z, fixedT, fixedP) {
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
  else if (fixedP === undefined) visit(times(z, pow(c, fixedT)), 1, 0, 5);
  else visit(times(times(z, pow(c, fixedT)), pow(b, fixedP)), 2, 0, 5);
  return out;
}

const diff = (a,b) => plus(a,b,-1);
const same = (v, w, n) => assert.deepEqual(v.slice(0,size(n)),w.slice(0,size(n)));
const sum = (vs) => vs.reduce((a,b) => plus(a,b),zero());
const scaled = (v,t) => plus(zero(),v,t);
const delta = (a, v) => diff(P(times(a,v)), P(a));
const U = base.map((z) => [comm(x,b),comm(y,b),comm(y,d)].map((v) => delta(z,v)));
const J = base.map((z) => [b,d].map((v) => diff(delta(times(z,c),v),delta(z,v))));
const K = diff(diff(delta(y,pow(c,3)),scaled(low[5][1],3)),scaled(low[5][2],9));
// K is 3(3-1)(3-2) times the t^3 coefficient; 6=1 in F_5.
same(target, diff(U[5][2],low[5][4]), 8);
const finite = lines.slice(0,5);
for (const omitted of lines) {
  const ix = lines.filter(i => i !== omitted);
  assert.equal(rank(ix.map(i => low[i][1]),6),5);
  assert.equal(rank(ix.flatMap(i => low[i].slice(3)),7),10);
  if (omitted === 5) {
    const R = ix.map(i => J[i][1]);
    const L = ix.flatMap(i => U[i]);
    assert.equal(rank([...L,...R],8),19);
    same(sum(R),zero(),8);
    const rhs = sum(ix.flatMap(i => [
      low[i][4], scaled(R[i],2*i), scaled(U[i][1],2), scaled(U[i][2],2*i+2)
    ]));
    same(target, rhs,8);
  } else {
    assert.equal(rank([...ix.flatMap(i => U[i]), J[5][1]],8),16);
  }
}
console.log("Passed all five-line checks.");

const unrestricted = finite.map(r=>grid(base[r]));
const fixedCells = finite.map(r=>finite.map(t=>grid(base[r],t)));
const yCells = finite.map(t=>finite.map(p=>grid(y,t,p)));
function roots(t,p,m) {
  return finite.filter(j => mod((j-t)**2 + m + 2*p + t - t*t) === 0);
}
function survives(s) {
  return finite.every(m => {
    const A = new Set(s.flatMap(([t,p]) => roots(t,p,m)));
    const B = finite.filter(j => mod(j*j+m) !== 0);
    const missing = B.filter(j => !A.has(j)).length;
    return missing < 3 || (missing === 3 && new Set([...A,...B]).size === 5);
  });
}
const survivors = [];
for (const t of finite) for (const u of finite) if (t < u) {
  for (const p of finite) for (const q of finite) {
    const s = [[t,p],[u,q]];
    if (survives(s)) survivors.push(s);
  }
}
assert.equal(survivors.length,8);
console.log("Quadratic phase survivors", JSON.stringify(survivors));
let tests = 0;
for (const i of finite) for (const j of finite) for (const k of finite) if (i<j && j<k) {
  const ix = [i,j,k,5];
  assert.equal(rank([...ix.flatMap(i => U[i]), ...J[5], K],8),15);
  const products = ix.flatMap(r => ix.map(s => times(low[r][0],low[s][0])));
  for (const t of finite) {
    const shared = [...unrestricted[j], ...unrestricted[k], ...fixedCells[i][t], ...products];
    for (const s of survivors) {
      const M = [...shared, ...s.flatMap(([a,p]) => yCells[a][p])];
      assert.equal(rank(M,10),177);
      assert.equal(rank([...M,target],10),178);
      tests++;
    }
  }
}
console.log("Cell sizes", unrestricted[0].length, fixedCells[0][0].length, yCells[0][0].length);
console.log("Passed",tests,"degree-10 four-line checks.");
