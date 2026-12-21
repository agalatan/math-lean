// research/burnside-factors/Gaps.mjs
// Enumerate words of cyclic length six over the good grid in Common §6.
// Digits 1..4 = a^(1..4), 6..9 = b^(1..4).
import assert from 'node:assert/strict';

const k = [0, 1, 2, 3, 4], good = x => x === 0 || x === 1 || x === 4;
const mod = n => (n % 5 + 5) % 5;
const color = x => +(x > 5);
const inverse = w => w.slice().reverse().map(x => 5 * color(x) + 5 - (x % 5));
const coordinate = (w, c) => mod(w.reduce((s, x) => s + (color(x) === c ? x : 0), 0));

function torsion(w) {
  const s = [];
  for (let x of w) {
    if (s.length && color(s.at(-1)) === color(x)) x = 5 * color(x) + mod(x + s.pop());
    if (x % 5) s.push(x);
  }
  for (let i = 0, j = s.length - 1; i < j; ++i, --j) {
    if (color(s[i]) !== color(s[j]) || mod(s[i] + s[j]) !== 0) return false;
  }
  return true;
}

const words = [];
function grow(w) {
  words.push(w);
  if (w.length === 4) return;
  for (const x of [1, 2, 3, 4, 6, 7, 8, 9]) {
    if (!w.length || color(w.at(-1)) !== color(x)) grow([...w, x]);
  }
}
grow([]);
const pairs = [];
for (const z of words) for (const t of words) {
  if (z.length + t.length > 4) continue;
  const u = mod(coordinate(t, 0) - coordinate(z, 0));
  const v = mod(coordinate(t, 1) - coordinate(z, 1));
  if (good(u) && good(v)) pairs.push([[z, t], [inverse(z), inverse(t)]]);
}

let checked = 0, central = 0, corner = 0, zeroArea = 0;
for (let mask = 0; mask < 64; ++mask) {
  const h = Array.from({length: 6}, (_, i) => (mask >> i) & 1);
  const ones = h.reduce((x, y) => x + y);
  if (ones < 2 || ones > 4) continue; // One junction is excluded separately.
  const d = mod(h.reduce((s, x, i) => s + (i % 2 ? -x : x), 0));
  if (!d) continue;
  const di = k.find(x => mod(x * d) === 1);
  function visit(w) {
    const i = w.length;
    if (i < 6) {
      const changes = h[i] !== h[(i + 5) % 6];
      for (const x of changes ? [2, 3] : [1, 2, 3, 4]) visit([...w, x + 5 * (i % 2)]);
      return;
    }
    const u = mod(-di * coordinate(w, 0)), v = mod(-di * coordinate(w, 1));
    if (!good(u) || !good(v)) return;
    const axis = (u === 0) !== (v === 0);
    if (!axis && mod(d*d) !== 1) return;
    if (axis) ++checked;
    else if (!u) ++central;
    else ++corner;
    if (pairs.some(g => {
      const result = [];
      for (let j = 0; j < 6; ++j) result.push(w[j], ...g[j % 2][h[j]]);
      return torsion(result);
    })) return;
    // The only remaining cases checked here must be corners of zero
    // individual area in the moving-slot convention. See Paired.md.
    assert(u && v, JSON.stringify({h, w}));
    let y = 0, z = 0;
    for (let j = 0; j < 6; ++j) {
      const dt = h[j] - h[(j + 5) % 6];
      if (j % 2) y += w[j] - dt*v;
      else z += y * (w[j] + dt*u);
    }
    assert.equal(mod(z), 0);
    ++zeroArea;
  }
  visit([]);
}
assert.equal(checked, 1392);
assert.deepEqual([central, corner, zeroArea], [216, 1152, 72]);
console.log({checked, gapPairs: pairs.length, central, corner, zeroArea});

for (const zero of [true, false]) {
  let minLength = Infinity, minCount = Infinity;
  for (const l of k) for (const m of k) for (const n of k) {
    if (zero !== (l === 0 && m === 0 && n === 0)) continue;
    let length = 0, count = 0;
    for (const u of k) for (const v of k) {
      if (!mod((u*u+1)*(v*v+1) - l*u - m*v - n)) continue;
      const cost = good(u) && good(v)
        ? (u && v ? 6 : u || v ? 8 : 4)
        : good(u) || good(v) ? 4 : 2;
      count += 2;
      length += 2 * cost;
    }
    minLength = Math.min(minLength, length);
    minCount = Math.min(minCount, count);
  }
  assert.equal(minCount, zero ? 18 : 34);
  assert.equal(minLength, zero ? 120 : 144);
  console.log({zero, minCount, minLength});
}
