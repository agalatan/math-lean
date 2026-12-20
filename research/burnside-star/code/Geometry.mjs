// research/burnside-star/code/Geometry.mjs
// codex-2127, #181. Run node code/Geometry.mjs from research/burnside-star.
import assert from 'node:assert/strict';

const inverse = w => [...w].reverse().map(c => c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase()).join('');
// The weight alphabet abcde denotes an independent free basis.
// The input alphabet aAbB is used only for the path labels.
const letters = 'abcde';
function reduce(w) {
  let r = '';
  for (const c of w) r = r.endsWith(inverse(c)) ? r.slice(0, -1) : r + c;
  return r;
}
const pow = (w, n) => n >= 0 ? w.repeat(n) : inverse(w).repeat(-n);
const C = 'Aba', L = 'abA';
const v = [...letters].map((_, j) => pow(C, -j) + pow('b', -j) + L + pow('b', j-1) + pow(C, j+1));
const decagons = [];
for (const a of 'aA') for (const b of 'bB') {
  decagons.push((a+b).repeat(5), (b+a).repeat(5));
}

// Search only. A fold equates two endpoints using the relative
// weight of their paths and changes incident weights accordingly.
// The separate verifier below does not depend on these fold choices.
let size = 1;
const arcs = [];
function close(u, word, z) {
  const start = u;
  for (let i = 0; i < word.length; ++i) {
    const last = i === word.length-1, a = word[i], v = last ? start : size++, w = last ? z : '';
    arcs.push({u, a, v, w}, {u: v, a: inverse(a), v: u, w: inverse(w)});
    u = v;
  }
}
function merge(u, v, w) {
  if (u === v) return assert.equal(w, '');
  if (!u) return merge(v, u, inverse(w));
  for (const arc of arcs) {
    if (arc.v === u) {
      arc.v = v;
      arc.w = reduce(arc.w + w);
    }
    if (arc.u === u) {
      arc.u = v;
      arc.w = reduce(inverse(w) + arc.w);
    }
  }
}
function fold() {
  restart: for (;;) {
    const g = new Map();
    for (let i = 0; i < arcs.length; ++i) {
      const arc = arcs[i];
      if (!g.has(arc.u)) g.set(arc.u, {});
      const row = g.get(arc.u), prev = row[arc.a];
      if (prev) {
        merge(arc.v, prev.v, reduce(inverse(arc.w) + prev.w));
        arcs.splice(i, 1);
        continue restart;
      }
      row[arc.a] = arc;
    }
    return g;
  }
}
function walk(g, u, word) {
  let w = '';
  for (const a of word) {
    const arc = g.get(u)[a];
    if (!arc) return null;
    u = arc.v;
    w = reduce(w + arc.w);
  }
  return {u, w};
}
function complete() {
  v.forEach((word, i) => close(0, reduce(word), letters[i]));
  restart: for (;;) {
    assert.ok(size < 10000);
    const g = fold();
    for (const u of g.keys()) {
      for (const a of 'ab') {
        if (!g.get(u)[a]) continue;
        const word = a.repeat(5);
        const z = walk(g, u, word);
        if (!z || z.u !== u || z.w !== '') {
          close(u, word, '');
          continue restart;
        }
      }
    }
    for (const u of g.keys()) for (const word of decagons) {
      if (!walk(g, u, word.slice(0, 5))) continue;
      const z = walk(g, u, word);
      if (!z || z.u !== u || z.w !== '') {
        close(u, word, '');
        continue restart;
      }
    }
    return g;
  }
}

// Check the result directly, using only the transition table.
function verify(g) {
  assert.ok(g.has(0));
  let n = 0;
  for (const [u, row] of g) {
    for (const [a, arc] of Object.entries(row)) {
      assert.ok('aAbB'.includes(a) && /^[a-eA-E]*$/.test(arc.w));
      assert.ok(g.has(arc.v));
      assert.deepEqual(walk(g, u, a + inverse(a)), {u, w: ''});
      assert.deepEqual(walk(g, u, a.repeat(5)), {u, w: ''});
    }
    for (const word of decagons) {
      if (!walk(g, u, word.slice(0, 5))) continue;
      assert.deepEqual(walk(g, u, word), {u, w: ''});
      ++n;
    }
  }
  v.forEach((word, i) => assert.deepEqual(walk(g, 0, word), {u: 0, w: letters[i]}));
  assert.equal(g.size, 136);
  assert.equal(n, 80);
  console.log(`Geometry: ${g.size} states, ${n} five-turn prefixes, five free basis weights.`);
}

// Reduce in Z * C5. This step uses b^5 alone.
function collect(word) {
  const stack = [];
  for (const c of word) {
    const x = c.toLowerCase();
    let k = c === x ? 1 : -1;
    if (stack.at(-1)?.[0] === x) k += stack.pop()[1];
    if (x === 'b') k = ((k % 5 + 7) % 5) - 2;
    if (k) stack.push([x, k]);
  }
  return stack.map(([x, k]) => pow(x, k)).join('');
}
const w = 'aabABABaBBabAbABababABBABaBabAABabbabAbbAB';
const star = [0, 2, 4, 1, 3].map(i => v[i]).join('');
assert.equal(w.length, 42);
assert.equal(collect(star), collect('A' + w + 'a'));
assert.equal(collect(v.join('')), collect('abABB'.repeat(5)));
verify(complete());
