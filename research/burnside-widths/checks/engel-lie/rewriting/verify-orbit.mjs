// rewriting/verify-orbit.mjs
// Run with Node.js 20+.  Letters i+1 stand for x_i, signs indicate inverses.
import assert from "node:assert/strict";
const inv = w => [...w].reverse().map(d => -d);
const reduce = w => {
  const r = [];
  for (const d of w) {
    if (r.at(-1) === -d) r.pop();
    else r.push(d);
  }
  return r;
};
const power = (w, n) => Array(Math.abs(n)).fill(n < 0 ? inv(w) : w).flat();
const conj = (w, h) => reduce([...inv(h), ...w, ...h]);
const sub = (w, basis) => reduce(w.flatMap(d => power(basis[Math.abs(d) - 1], Math.sign(d))));
const [a, b, u, d, w] = [[1], [2], [3], [4], [5]];
const c = [...inv(a), ...b], D = conj(c, a);
const T = reduce([...inv(c), ...conj(c, D)]);
const reflect = v => conj(sub(v, [b, a, w, d, u]), D);
const invert = v => conj(v.map(j => -j), [...a, ...a, ...c, ...D]);
function shear(v, m) {
  return sub(v, [
    a, b, conj(u, power(b, m)),
    conj(d, [...power(u, m), ...power(b, m)]), conj(w, power(a, -m))
  ]);
}
assert.deepEqual(reflect(T), T);
assert.deepEqual(invert(T), inv(T));
const g = [-2, 3, -2, 1];
const seeds = [T];
for (const v of [g, reflect(g)]) for (const m of [0, 1, -1, 2, -2]) {
  const r = shear(v, m);
  seeds.push(r, invert(r));
}

// Relations from the exponent law. All cyclic rotations are also valid.
const rels = [];
function norm(word, k) {
  const r = [];
  for (let i = 0; i < 5; i++) for (const e of word) {
    r.push(Math.sign(e) * (1 + (Math.abs(e) - 1 + i * k) % 5));
  }
  for (let i = 0; i < r.length; i++) rels.push([...r.slice(i), ...r.slice(0, i)]);
}
for (const i of [1, 2, 3, 4, 5]) norm([i], 0);
for (let k = 1; k < 5; k++) for (const v of [[1], [1, 1]]) norm(v, k);
for (let k = 0; k < 5; k++) for (let j = 2; j < 6; j++) {
  for (const d of [j, -j]) norm([1, d], k);
}
for (let i = 2; i < 6; i++) for (let j = i + 1; j < 6; j++) {
  norm([i, j], 0);
  norm([i, -j], 0);
}

// A row represents a right coset. Distinct names may represent the same coset.
// Edges and identifications are added only by valid right-action deductions.
const parents = [], edges = [];
const newRow = () => {
  assert(parents.length < 500);
  parents.push(parents.length);
  return parents.length - 1;
};
const root = i => parents[i] === i ? i : (parents[i] = root(parents[i]));
function merge(i, j) {
  i = root(i);
  j = root(j);
  parents[Math.max(i, j)] = Math.min(i, j);
}
function connect(i, e, j) {
  edges.push([i, e, j], [j, -e, i]);
}
const base = newRow();
for (const seed of seeds) {
  let i = base;
  for (let l = 0; l < seed.length; l++) {
    const j = l + 1 === seed.length ? base : newRow();
    connect(i, seed[l], j);
    i = j;
  }
}
function table() {
  // Fold both forward and inverse edges until each letter acts by a partial bijection.
  for (;;) {
    let changed = false;
    const rows = new Map();
    for (let i = 0; i < parents.length; i++) if (i === root(i)) rows.set(i, new Map());
    for (const [i, e, j] of edges) {
      const row = rows.get(root(i));
      if (row.has(e) && root(row.get(e)) !== root(j)) {
        merge(row.get(e), j);
        changed = true;
      } else row.set(e, root(j));
    }
    if (!changed) return rows;
  }
}
const letters = [1, -1, 2, -2, 3, -3, 4, -4, 5, -5];
for (;;) {
  const rows = table();
  let changed = false;
  for (const h of rows.keys()) for (const r of rels) {
    let i = h, j = h, l = 0, k = r.length - 1;
    while (l <= k && rows.get(i).has(r[l])) i = rows.get(i).get(r[l++]);
    if (l > k) {
      if (root(i) !== root(h)) {
        merge(i, h);
        changed = true;
      }
      continue;
    }
    while (k > l && rows.get(j).has(-r[k])) j = rows.get(j).get(-r[k--]);
    if (l === k) {
      connect(i, r[l], j);
      rows.get(i).set(r[l], j);
      rows.get(j).set(-r[l], i);
      changed = true;
    }
  }
  if (changed) continue;
  const open = [...rows].find(([, row]) => row.size < 10);
  if (!open) {
    assert.equal(rows.size, 25);
    console.log("Closed with", rows.size, "rows from", parents.length, "names.");
    console.log("Verified [K:P] <= 25.");
    break;
  }
  const [i, row] = open;
  connect(i, letters.find(e => !row.has(e)), newRow());
}
