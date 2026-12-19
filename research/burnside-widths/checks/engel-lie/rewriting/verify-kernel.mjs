// rewriting/verify-kernel.mjs
// Run with Node.js 20+.  All computations are exact over F_5 or on finite sets.
import assert from "node:assert/strict";

const vertexCount = 625;
const edgeCount = 5 * vertexCount;
const letters = [1, 2, 3, 4, 5, -1, -2, -3, -4, -5];
const vertices = Array.from({ length: vertexCount }, (_, i) => i);
// Letter i+1 denotes x_i.  Coordinate 0 is the least significant digit.
const digits = h => [1, 5, 25, 125].map(p => Math.floor(h / p) % 5);
const add = (a, b) => a.map((v, i) => (v + b[i]) % 5).reduceRight((p, v) => 5 * p + v, 0);
const next = vertices.map(h => [1, 5, 25, 125, 624].map(j => add(digits(h), digits(j))));
const prev = vertices.map(() => Array(5));
for (const h of vertices) for (let j = 0; j < 5; j++) prev[next[h][j]][j] = h;
const step = (h, d) => d > 0 ? next[h][d - 1] : prev[h][-1 - d];
const edge = (h, d) => (d > 0 ? h : step(h, d)) * 5 + Math.abs(d) - 1;

// A rooted spanning tree fixes the words p_h used in every Schreier generator.
const path = Array(vertexCount);
path[0] = [];
const tree = [], queue = [0];
for (const h of queue) {
  for (const d of letters) {
    const j = step(h, d);
    if (path[j] !== undefined) continue;
    tree.push(edge(h, d));
    path[j] = path[h].concat(d);
    queue.push(j);
  }
}
assert.equal(tree.length, vertexCount - 1);
const seeds = [625, 151, 126, 2622, 3122, 2504, 2502, 157,
               781, 2629, 154, 125, 22, 775, 780, 907];
for (const e of seeds) {
  const h = Math.floor(e / 5), d = 1 + e % 5, j = step(h, d);
  const word = [...path[h], d, ...path[j].slice().reverse().map(v => -v)];
  assert(word.length <= 6);
  assert.equal(word.reduce(step, 0), 0);
  console.log(e, word.join(" "));
}

// For w in K, the five-term norm with step k is 1 because
// w (w^{y^k}) ... (w^{y^{4k}}) = (w y^{-k})^5 y^{5k}.
// Include k=0, which simply gives w^5.  No further relations are used.
const rels = [], deps = Array.from({ length: edgeCount }, () => []);
function norm(w, k) {
  const letters = [];
  for (let i = 0; i < 5; i++) {
    for (const d of w) letters.push(Math.sign(d) * (1 + (Math.abs(d) - 1 + i * k) % 5));
  }
  for (const base of vertices) {
    let h = base;
    const r = [];
    for (const d of letters) {
      const e = edge(h, d);
      r.push(e);
      deps[e].push(rels.length); // retain multiplicities
      h = step(h, d);
    }
    assert.equal(h, base);
    rels.push(r);
  }
}
for (let i = 1; i <= 5; i++) norm([i], 0);
for (let k = 1; k < 5; k++) for (const w of [[1], [1, 1]]) norm(w, k);
for (let k = 0; k < 5; k++) for (let i = 2; i <= 5; i++) for (const u of [i, -i]) {
  norm([1, u], k);
  for (let j = 1; j <= 5; j++) for (const v of [j, -j]) norm([1, u, v], k);
}
for (let i = 2; i <= 5; i++) for (let j = i + 1; j <= 5; j++) {
  for (const v of [j, -j]) norm([i, v], 0);
}

// A relation with just one unknown occurrence expresses its edge generator
// in the subgroup of the known generators, independent of edge orientation.
const remaining = new Uint8Array(rels.map(r => r.length));
const known = new Set([...tree, ...seeds]);
assert.equal(known.size, tree.length + seeds.length);
for (const e of known) {
  for (const i of deps[e]) {
    if (--remaining[i] !== 1) continue;
    const unknown = rels[i].filter(f => !known.has(f));
    if (unknown.length === 1) known.add(unknown[0]);
  }
}
assert.equal(known.size, edgeCount);
console.log("Verified", seeds.length, "generators using", rels.length, "closed walks.");
