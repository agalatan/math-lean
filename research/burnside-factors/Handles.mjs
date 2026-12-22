// research/burnside-factors/Handles.mjs
// codex-2127 · #628. Check the three topological edge surgeries.
import assert from "node:assert/strict";

function* partitions(n, min = 2) {
  if (!n) yield [];
  for (let k = min; k <= n; k++)
    for (const tail of partitions(n - k, k)) yield [k, ...tail];
}

function* matchings(darts, a = []) {
  if (!darts.length) yield a;
  const [i, ...rest] = darts;
  for (const j of rest) {
    a[i] = j;
    a[j] = i;
    yield* matchings(rest.filter(x => x !== j), a);
  }
}

// A fixed rotation at each vertex, paired darts and facial permutation s a.
function inspect(s, a) {
  const component = [], face = [];
  let c = 0, f = 0;
  for (let i = 0; i < s.length; i++) {
    if (s[i] === -1) continue;
    if (component[i] === undefined) {
      const stack = [i];
      while (stack.length) {
        const d = stack.pop();
        if (component[d] !== undefined) continue;
        component[d] = c;
        stack.push(s[d], a[d]);
      }
      ++c;
    }
    if (face[i] === undefined) {
      let d = i;
      do {
        face[d] = f;
        d = s[a[d]];
      } while (d !== i);
      ++f;
    }
  }
  return { c, f, face };
}

function check(edges) {
  const darts = Array.from({ length: 2 * edges }, (_, i) => i);
  let maps = 0, joins = 0, handles = 0, bridges = 0;
  for (const parts of partitions(darts.length)) {
    const s = [];
    for (const k of parts) {
      const start = s.length;
      for (let j = 0; j < k; ++j) s.push(start + (j + 1) % k);
    }
    for (const a of matchings(darts)) {
      if (darts.some(i => s[a[i]] === i)) continue; // monogons
      const { c, f, face } = inspect(s, a);
      if (c !== 1) continue;
      ++maps;
      const genus = (2 - parts.length + edges - f) / 2;
      assert(Number.isInteger(genus) && genus >= 0);
      for (const i of darts) {
        const j = a[i];
        if (j < i) continue;
        const t = s.map((x, d) => d === i || d === j ? -1 :
          x === i || x === j ? s[x] : x);
        const r = inspect(t, a);
        const after = (2 * r.c - parts.length + edges - 1 - r.f) / 2;
        if (face[i] !== face[j]) {
          assert(r.c === 1 && r.f === f - 1 && after === genus);
          ++joins;
        } else if (r.c === 1) {
          assert(r.f === f + 1 && after === genus - 1 && genus >= 1);
          ++handles;
        } else {
          assert(r.c === 2 && r.f === f + 1 && after === genus);
          ++bridges;
        }
      }
    }
  }
  assert.equal(joins + handles + bridges, edges * maps);
  console.log({ edges, maps, joins, handles, bridges });
}

for (let edges = 2; edges <= 6; ++edges) check(edges);

// Free check for the inverse-pair example, with an intervening word.
function inv(w) {
  return [...w].reverse().map(c => c === c.toUpperCase()
    ? c.toLowerCase() : c.toUpperCase()).join("");
}
function reduce(w) {
  const stack = [];
  for (const c of w) {
    if (stack.at(-1) === inv(c)) stack.pop();
    else stack.push(c);
  }
  return stack.join("");
}
const conjugate = (u, w) => u + w + inv(u);
const comm = (u, v) => conjugate(u, v) + inv(v);
for (const d of [1, 2, 5, 11]) {
  const w = "v".repeat(5 * d);
  const lhs = conjugate("p", w) + "z" + conjugate("q", inv(w));
  const rhs = conjugate("p", comm(w, "Pzq")) + "z";
  assert.equal(reduce(lhs + inv(rhs)), "");
}
console.log("Inverse pair with arbitrary intervening word checked");
