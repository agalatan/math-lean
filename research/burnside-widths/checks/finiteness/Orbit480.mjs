// Orbit480.mjs
// Independent check of the finite icosahedral argument. Run with node Orbit480.mjs.
import assert from 'node:assert/strict';

const mod = n => (n % 5 + 5) % 5;
const norm = (x, y) => {
  x = mod(x);
  y = mod(y);
  return x > 2 || (x === 0 && y > 2) ? mod(-x) * 5 + mod(-y) : x * 5 + y;
};
const codes = Array.from({length: 24}, (_, i) => i + 1)
  .filter(c => norm(Math.floor(c / 5), c % 5) === c);
const V = codes.map(c => [Math.floor(c / 5), c % 5]);
const id = (x, y) => codes.indexOf(norm(x, y));
const R = V.map(([x, y]) => id(-y, x - y));
const dist = V.map(([a, b]) => V.map(([c, d]) => {
  const x = mod(a * d - b * c);
  return Math.min(x, 5 - x);
}));
const N = V.map(([x, y], i) => {
  const [a, b] = V[dist[i].indexOf(1)];
  return Array.from({length: 5}, (_, j) => id(a + j * x, b + j * y));
});
assert.equal(V.length, 12);
for (let i = 0; i < 12; ++i) {
  assert.notEqual(i, R[i]);
  assert.equal(R[R[R[i]]], i);
  assert.equal(new Set(N[i]).size, 5);
  for (let j = 0; j < 5; ++j) {
    assert.equal(dist[i][N[i][j]], 1);
    assert.equal(dist[N[i][j]][N[i][(j + 1) % 5]], 1);
    assert.equal(dist[N[i][j]][N[i][(j + 2) % 5]], 2);
  }
  for (let j = 0; j < i; ++j) {
    assert.equal(dist[R[i]][R[j]], dist[i][j]);
    assert.equal(N[i].filter(k => N[j].includes(k)).length, dist[i][j] ? 2 : 0);
  }
}

const C = Array(12).fill(0);
let count = 0, symmetric = 0;
const outcomes = new Set();
function check() {
  count++;
  // Arbitrary colorings apply to weight three. At weight one the stabilizer
  // has order three. All order-three subgroups are conjugate by Sylow.
  let d = 0, e = 0, fixed = true;
  for (let i = 0; i < 12; ++i) {
    for (let j = 0; j < i; ++j) {
      const diff = C[i] !== C[j];
      if (diff !== (C[R[i]] !== C[R[j]])) fixed = false;
      if (diff && dist[i][j] === 1) d++;
      if (diff && dist[i][j] === 2) e++;
    }
  }
  const u = d + e;
  if (u && u <= 16) assert.equal(u, 10);
  if (!fixed) return;
  symmetric++;
  if (!u) return;
  assert.ok(u >= 24);
  let balance = 0, full = 0;
  for (let i = 0; i < 12; ++i) {
    const same = N[i].filter(j => C[j] === C[i]);
    if (same.length === 2) balance += dist[same[0]][same[1]] === 1 ? 1 : -1;
    if (same.length === 5) full++;
  }
  if (u === 24) {
    assert.ok((d === 9 && balance === 3) || (d === 15 && balance === 0));
    outcomes.add(JSON.stringify({u, d, balance}));
  }
  if (u === 48) {
    assert.equal(full, 0);
    outcomes.add(JSON.stringify({u, d, full}));
  }
}
function visit(i, max) {
  if (i === C.length) return check();
  // Restricted growth strings give every partition exactly once.
  for (let k = 0; k <= max + 1; ++k) {
    C[i] = k;
    visit(i + 1, Math.max(k, max));
  }
}
visit(0, -1);
assert.equal(count, 4213597);
assert.equal(80 % 32, 16);
console.log({partitions: count, orderThreeInvariant: symmetric});
for (const state of [...outcomes].sort()) console.log(state);
console.log("All graph checks passed.");
