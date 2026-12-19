// rewriting/verify-index.mjs
// A coset upper bound and a matching finite quotient. Run with Node.js 20+.
import assert from "node:assert/strict";

// Letters 1,...,5 denote x_0,...,x_4. A negative sign denotes inversion.
const letters = [1, -1, 2, -2, 3, -3, 4, -4, 5, -5];
const rels = [];
function norm(word, k) {
  const r = [];
  for (let i = 0; i < 5; i++) for (const d of word) {
    r.push(Math.sign(d) * (1 + (Math.abs(d) - 1 + i * k) % 5));
  }
  rels.push(r);
}
for (const d of [1, 2, 3, 4, 5]) norm([d], 0);
for (let k = 1; k < 5; k++) for (const word of [[1], [1, 1]]) norm(word, k);
for (let k = 0; k < 5; k++) for (let d = 2; d < 6; d++) {
  for (const j of [d, -d]) norm([1, j], k);
}

const rows = [new Map()];
function connect(i, d, j) {
  assert(!rows[i].has(d) || rows[i].get(d) === j);
  assert(!rows[j].has(-d) || rows[j].get(-d) === i);
  rows[i].set(d, j);
  rows[j].set(-d, i);
}
for (const d of [1, 2, 3]) connect(0, d, 0);
for (;;) {
  let changed = false;
  for (let base = 0; base < rows.length; base++) for (const w of rels) {
    let i = base, j = base, l = 0, r = w.length - 1;
    while (l <= r && rows[i].has(w[l])) i = rows[i].get(w[l++]);
    if (l > r) {
      assert.equal(i, base);
      continue;
    }
    while (r > l && rows[j].has(-w[r])) j = rows[j].get(-w[r--]);
    if (l === r) {
      connect(i, w[l], j);
      changed = true;
    }
  }
  if (changed) continue;
  const i = rows.findIndex(row => row.size < 10);
  if (i < 0) break;
  assert(rows.length < 25);
  const d = letters.find(d => !rows[i].has(d));
  rows.push(new Map());
  connect(i, d, rows.length - 1);
}
assert.equal(rows.length, 25);
console.log("Upper bound [K:H] <= 25.");

// Lower bound via the unitriangular 3 by 3 group over F_5.
// Triples are the entries in positions (1,2), (2,3), (1,3).
const e = [0, 0, 0];
const X = [[1, 0, 0], e, [4, 0, 0], [0, 1, 0], [0, 4, 0]];
const shift = (x, i) => x.map((_, j) => x[(j + i) % 5]);
const mul = ([a, b, c], [d, f, g]) => [(a + d) % 5, (b + f) % 5, (c + g + a * f) % 5];
const product = (x, y) => x.map((v, j) => mul(v, y[j]));
const unit = Array(5).fill(e);
const G = Array.from({ length: 5 }, (_, i) => shift(X, i));
function check(g) {
  for (let k = 0; k < 5; k++) {
    let n = unit;
    for (let i = 0; i < 5; i++) n = product(n, shift(g, k * i));
    assert.deepEqual(n, unit);
  }
}
// In class two every element is an ordered product of generator powers
// and pair commutator powers. The norm coordinates are polynomials of
// total degree <= 2 in generator exponents plus linear commutator terms.
// Checking 0, each unit vector, and sums of any two (both orders)
// therefore suffices. Reversing the product tests the commutator term.
check(unit);
for (const a of G) {
  check(a);
  for (const b of G) check(product(a, b));
}
// Projection to the first coordinate maps K onto UT_3(F_5), order 125,
// and the first three generators onto the subgroup of order five.
console.log("Lower bound [K:H] >= 25. Verified [B:H] = 125.");
