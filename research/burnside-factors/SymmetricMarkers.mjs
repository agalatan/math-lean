// research/burnside-factors/SymmetricMarkers.mjs
// Exact HWW symmetry-fixed centralizers and small chain-level controls.
import assert from 'node:assert/strict';
import {
  size, one, basis, a, h, mul, pow, inv, bracket, first,
  extend, apply, checkImages,
} from '../burnside-pentagon/collect.mjs';

const inverse = [0, 1, 3, 2, 4];
function kernel(B, fn) {
  // At step i, fn on the current group has image in the i-th tail
  // and its i-th coordinate is a homomorphism to F5.
  for (let i = 1; i <= size; ++i) {
    const values = B.map(b => {
      const c = fn(b);
      assert(c.slice(1, i).every(k => k === 0));
      return c[i];
    });
    const k = values.findLastIndex(v => v !== 0);
    if (k < 0) continue;
    const t = pow(B[k], inverse[values[k]]);
    assert.equal(fn(t)[i], 1);
    B = B.flatMap((b, j) => {
      if (j === k) return [];
      const c = mul(b, inv(pow(t, values[j])));
      assert.equal(first(c), first(b));
      assert(fn(c).slice(1, i + 1).every(k => k === 0));
      return [c];
    });
    assert(B.every((b, j) => j === 0 || first(B[j - 1]) < first(b)));
  }
  for (const b of B) assert.deepEqual(fn(b), one);
  return B;
}
const C = kernel(Array.from({ length: size }, (_, i) => basis(i + 1)),
  b => bracket(b, h));
assert.equal(C.length, 9);
const expected = [
  [390625, 125, 125, 78125],
  [25, 5, 5, 5],
  [25, 5, 5, 5],
  [625, 125, 125, 125],
];
const fixed = new Map();
for (let u = 1; u <= 4; ++u) {
  for (let v = 1; v <= 4; ++v) {
    const images = extend(pow(a, u), pow(h, v));
    checkImages(images);
    for (let i = 1; i <= size; ++i) {
      let b = basis(i);
      for (let j = 0; j < 4; ++j) b = apply(images, b);
      assert.deepEqual(b, basis(i));
    }
    const F = kernel(C, b => mul(inv(b), apply(images, b)));
    for (const b of F) assert.deepEqual(bracket(b, h), one);
    const fixedCosets = 5 ** F.length / (v === 1 ? 5 : 1);
    assert.equal(fixedCosets, expected[u - 1][v - 1]);
    fixed.set(u + ',' + v, F);
    console.log(JSON.stringify({ u, v, pivots: F.map(first), fixedCosets }));
  }
}
assert.deepEqual(fixed.get('2,2').map(first), [34]);
const beta = extend(a, pow(h, 2));
assert.equal(kernel(fixed.get('2,1'), b => mul(inv(b), apply(beta, b))).length, 0);

// Small exact modular control: two y- and theta-fixed vertices,
// five parallel edges joining them, and all ordered difference cells.
// Optional reverse edge orbit and a fixed cell with nonzero boundary.
// This tests the norm-image asymmetry and the fixed-cell extension,
// not a presentation of an exponent-five group.
const mod = n => (n % 5 + 5) % 5;
const vec = (n, entries = []) => {
  const b = Array(n).fill(0);
  for (const [i, x] of entries) b[i] = mod(b[i] + x);
  return b;
};
const add = (a, b, t = 1) => a.map((x, i) => mod(x + t * b[i]));
function eliminate(rows, n) {
  const R = rows.map(b => [...b]), piv = [];
  for (let c = 0; c < n; ++c) {
    const j = R.findIndex((b, i) => i >= piv.length && b[c]);
    if (j < 0) continue;
    const i = piv.length;
    [R[i], R[j]] = [R[j], R[i]];
    R[i] = R[i].map(x => mod(x * inverse[R[i][c]]));
    for (let k = 0; k < R.length; ++k)
      if (k !== i && R[k][c]) R[k] = add(R[k], R[i], -R[k][c]);
    piv.push(c);
  }
  return { R, piv };
}
const rank = (rows, n) => eliminate(rows, n).piv.length;
function nullspace(rows, n) {
  const { R, piv } = eliminate(rows, n);
  return Array.from({ length: n }, (_, j) => j).filter(j => !piv.includes(j))
    .map(j => vec(n, [[j, 1], ...piv.map((i, k) => [i, -R[k][j]])]));
}
function permute(a, p) {
  const b = Array(a.length).fill(0);
  for (let i = 0; i < a.length; ++i) b[p[i]] = a[i];
  return b;
}
function control(extra) {
  const nE = extra ? 10 : 5, boundaries = [], Y = [], T = [];
  for (let k = 1; k <= 4; ++k)
    for (let j = 0; j < 5; ++j) {
      boundaries.push(vec(nE, [[(j + k) % 5, 1], [j, -1]]));
      Y.push(5 * (k - 1) + (j + 1) % 5);
      T.push(5 * ((2 * k % 5) - 1) + 2 * j % 5);
    }
  if (extra) {
    for (let j = 0; j < 5; ++j) {
      boundaries.push(vec(nE, [[j, 1], [5 + j, 1]]));
      Y.push(20 + (j + 1) % 5);
      T.push(20 + 2 * j % 5);
    }
    boundaries.push(Array(nE).fill(1)); Y.push(25); T.push(25);
  }
  const m = boundaries.length;
  const edgeY = Array.from({ length: nE }, (_, j) => 5 * Math.floor(j / 5) + (j + 1) % 5);
  const edgeT = Array.from({ length: nE }, (_, j) => 5 * Math.floor(j / 5) + 2 * j % 5);
  for (let j = 0; j < m; ++j) {
    assert.deepEqual(permute(boundaries[j], edgeY), boundaries[Y[j]]);
    assert.deepEqual(permute(boundaries[j], edgeT), boundaries[T[j]]);
    assert.equal(T[Y[j]], Y[Y[T[j]]]);
  }
  const d = Array.from({ length: nE }, (_, j) => boundaries.map(b => b[j]));
  assert.equal(rank(d, m), nE - 1);
  const Z = nullspace(d, m);
  const invariantEquations = Array.from({ length: m }, (_, j) =>
    vec(m, [[Y.indexOf(j), 1], [j, -1]]));
  const V = nullspace([...d, ...invariantEquations], m);
  const N = z => {
    let b = vec(m), a = z;
    for (let j = 0; j < 5; ++j) { b = add(b, a); a = permute(a, Y); }
    return b;
  };
  const W = Z.map(N);
  const weightRanks = rows => [1, 2, 3, 4].map(t => rank(rows.map(b => {
    let c = vec(m), a = b;
    for (let j = 0; j < 4; ++j) {
      c = add(c, a, inverse[t] ** j); a = permute(a, T);
    }
    return c;
  }), m));
  const w = weightRanks(W), v = weightRanks(V);
  const quotient = v.map((x, i) => x - w[i]);
  const imageDelta = boundaries.map((b, j) => add(boundaries[Y[j]], b, -1));
  const edgeWeights = [1, 2, 3, 4].map(t => rank(imageDelta.map(b => {
    let c = vec(nE), a = b;
    for (let j = 0; j < 4; ++j) {
      c = add(c, a, inverse[t] ** j); a = permute(a, edgeT);
    }
    return c;
  }), nE));
  assert.equal(edgeWeights[2] - edgeWeights[1], 1);
  assert.equal(w[2] - w[1], 1);
  assert.deepEqual(quotient, extra ? [1, 1, 0, 0] : [0, 1, 0, 0]);
  console.log(JSON.stringify({ extra, cells: m, invariantWeights: v,
    normImageWeights: w, quotientWeights: quotient, deltaCycleWeights: edgeWeights }));
}
control(false);
control(true);
