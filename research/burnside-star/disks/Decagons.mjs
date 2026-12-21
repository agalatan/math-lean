// research/burnside-star/disks/Decagons.mjs
// codex-2127. Exact boundary potential for the presentation in Decagons.md.
import assert from 'node:assert/strict';

const mod = x => (x % 5 + 5) % 5;
const k = [0, 1, 2, 3, 4], units = k.slice(1);
const graph = new Map();
function add(name, aCycle, aPos, bCycle, bPos) {
  graph.set(name, {a: [aCycle, mod(aPos)], b: [bCycle, mod(bPos)]});
}
for (const i of k) {
  const B = j => 'P' + i + mod(j);
  for (const j of new Set([0, mod(-i), mod(2-i)])) add(B(j), B(j), 0, 'B'+i, j);
  add('Q'+i, B(0), -1, 'Q', -i);
  add('R'+i, B(-i), 1, 'E'+i, 0);
  add('S'+i, 'P'+mod(i+1)+mod(1-i), 1, 'E'+i, 1);
}
assert.equal(graph.size, 28);
for (const a of 'ab') {
  const ar = [...graph.values()].map(q => q[a].join(':'));
  assert.equal(new Set(ar).size, graph.size);
  assert.equal(new Set(ar.map(x => x.split(':')[0])).size, a === 'a' ? 13 : 11);
}

const nodes = new Map();
const key = (q, a, x, y) => [q, a, x, y].join(':');
for (const q of graph.keys()) for (const a of 'ab') {
  for (const x of units) for (const y of units) {
    nodes.set(key(q, a, x, y), {q, a, x, y, value: 0});
  }
}
assert.equal(nodes.size, 896);
const edges = [];
for (const source of nodes.values()) {
  const {q, a, x, y} = source, b = a === 'a' ? 'b' : 'a';
  const [cycle, from] = graph.get(q)[a];
  for (const [r, record] of graph) {
    const [targetCycle, to] = record[a];
    if (cycle !== targetCycle || from === to) continue;
    const z = mod(to-from);
    const step = (u, v, cost) => {
      const target = nodes.get(key(r, b, v, u));
      assert.ok(target);
      edges.push([source, target, 1-cost]);
    };
    if (z === x) step(x, y, 0);
    for (const u of units) for (const v of units) {
      step(u, v, z !== mod(x+u) ? 6 : mod(y+v) ? 4 : 3);
    }
  }
}
for (let i = 0; i < nodes.size; ++i) {
  let changed = false;
  for (const [s,t,w] of edges) {
    if (s.value+w <= t.value) continue;
    t.value = s.value+w;
    changed = true;
  }
  if (!changed) break;
}
for (const [s,t,w] of edges) assert.ok(t.value >= s.value+w);
const values = [...nodes.values()].map(q => q.value);
assert.equal(Math.min(...values), 0);
assert.equal(Math.max(...values), 5);
console.log('Decagons:', nodes.size, 'states,', edges.length, 'transitions, potential range 0..5');

// The two potentials in Paths.md. The transition (s,t,w) names x,y at s
// and v,u at t. Keep tight steps for the first potential only.
const tight = edges.filter(([s,t,w]) => s.value+w === t.value);
const exceptional = (s,t,w) => (w === -3 && s.x === t.y) || (w === -5 && s.y === t.x);
assert.equal(tight.length,786);
assert.equal(tight.filter(([s,t,w])=>w === -3 && s.x === t.y && s.y !== t.x).length,42);
const free = (s,t,w) => w === 1 || (w === -2 && s.x !== t.y);
for (const q of nodes.values()) {q.h = 0; q.run = 0;}
for (let i=0; i<nodes.size; ++i) {
  let changed = false;
  for (const [s,t,w] of tight) {
    const h = s.h + Number(exceptional(s,t,w));
    if (t.h < h) {t.h = h; changed = true;}
    if (free(s,t,w) && t.run < s.run+1) {t.run = s.run+1; changed = true;}
  }
  if (!changed) break;
}
for (const [s,t,w] of tight) {
  assert.ok(t.h >= s.h + Number(exceptional(s,t,w)));
  if (free(s,t,w)) assert.ok(t.run >= s.run+1);
}
assert.equal(Math.max(...Array.from(nodes.values(),q=>q.h)), 1);
assert.equal(Math.max(...Array.from(nodes.values(),q=>q.run)), 13);
console.log('Tight transitions:',tight.length,'exceptional steps <= 1, consecutive free steps <= 13');
