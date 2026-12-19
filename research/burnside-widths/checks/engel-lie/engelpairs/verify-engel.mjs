// engelpairs/verify-engel.mjs
// Run with Node.js 20+, with no dependency installation.
// Upper bound on [P:A], where P has the listed relators and
// A = <x,[x^y,x]> by default. With --adjacent A = <x,x^y>.
// The proof invariant is explained in the companion note.
import assert from "node:assert/strict";

const alphabet = "xXyY";
const inv = w => [...w].reverse().map(c => alphabet[alphabet.indexOf(c) ^ 1]).join("");
const comm = (u, v) => inv(u) + inv(v) + u + v;
const e3 = t => comm(comm(comm(t, "x"), "x"), "x");
const adjacent = process.argv.includes("--adjacent");
const subgroup = ["x", adjacent ? "Yxy" : comm("Yxy", "x")];
const roots = ["x", "y", "xy", "xY", "xxy", "xxY", "xyy", "xYY"];
const relators = [...roots.map(w => w.repeat(5)), e3("y"), e3(adjacent ? "Y" : "yy")];

// Scan cyclic conjugates in both orientations. No cancellation needed.
const rotated = new Set();
for (const r of relators) for (const w of [r, inv(r)])
  for (let i = 0; i < w.length; ++i) rotated.add(w.slice(i) + w.slice(0, i));
const words = [...rotated].map(w => [...w].map(c => alphabet.indexOf(c)));
const byLetter = Array.from({length: 4}, (_, c) => words.filter(w => w[0] === c));

// An edge u --c--> v means that the assigned right cosets satisfy u.c=v.
// Vertex 0 is the undefined edge marker. Vertex 1 represents A.
const parent = [0], edges = [null], scans = [], merges = [];
function newVertex() {
  const u = parent.length;
  assert(u < 500000, "increase enumeration limit");
  parent.push(u);
  edges.push([0, 0, 0, 0]);
  return u;
}
function root(u) {
  while (parent[u] !== u) u = parent[u] = parent[parent[u]];
  return u;
}
function go(u, c) {
  return root(edges[root(u)][c]);
}
function record(u, c, v) {
  const old = go(u, c);
  if (!old) {
    edges[root(u)][c] = root(v);
    scans.push(root(u) * 4 + c);
  } else if (old !== root(v)) merges.push(old, root(v));
}
function link(u, c, v) {
  record(u, c, v);
  record(v, c ^ 1, u);
  closeMerges();
}
function closeMerges() {
  while (merges.length) {
    let a = root(merges.pop()), b = root(merges.pop());
    if (a === b) continue;
    if (a > b) [a, b] = [b, a];
    parent[b] = a;
    for (let d = 0; d < 4; ++d)
      if (edges[b][d]) record(a, d, root(edges[b][d]));
  }
}
function deduce() {
  while (scans.length) {
    const item = scans.pop(), start = item >> 2, c = item & 3;
    for (const w of byLetter[c]) {
      // The path w is a loop. A unique missing edge has forced endpoints.
      let a = root(start), b = a, i = 0, j = w.length;
      while (i < j && go(a, w[i])) a = go(a, w[i++]);
      while (i < j && go(b, w[j-1] ^ 1)) b = go(b, w[--j] ^ 1);
      if (j === i + 1) link(a, w[i], b);
      else if (i === j && a !== b) {
        merges.push(a, b);
        closeMerges();
      }
    }
  }
}

assert.equal(newVertex(), 1);
for (const w of subgroup) {
  let a = 1;
  for (let i = 0; i < w.length; ++i) {
    const c = alphabet.indexOf(w[i]);
    const b = i+1 === w.length ? 1 : go(a, c) || newVertex();
    link(a, c, b);
    a = root(b);
  }
}
deduce();
for (let u = 1; u < parent.length; ++u) {
  for (let c = 0; c < 4 && u === root(u); ++c) {
    if (go(u, c)) continue;
    link(u, c, newVertex());
    deduce();
  }
}

const walk = (u, w) => [...w].reduce((a,c) => go(a, alphabet.indexOf(c)), u);
for (const w of subgroup) assert.equal(walk(1, w), 1);
let count = 0;
for (let u = 1; u < parent.length; ++u) if (root(u) === u) {
  ++count;
  for (let c = 0; c < 4; ++c) {
    const v = go(u, c);
    assert(v !== 0 && go(v, c ^ 1) === u);
  }
  for (const w of relators) assert.equal(walk(u, w), u);
}
assert.equal(count, 5 ** 7);
console.log({allocated: parent.length-1, cosets: count, orderUpperBound: count * (adjacent ? 125 : 25)});
