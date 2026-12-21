// research/burnside-star/disks/PowerFour.mjs
// codex-2127. Exact boundary potential for the presentation in PowerFour.md.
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

// One unit is 1/4 of an edge on a decagon. Turn labels use signed representatives.
// f = [x, y, u, v] means current turn x and previous turn y, with signs
// multiplying by u and v respectively every second step.
const signed = [-2,-1,1,2];
const faces = [];
for (const x of signed) for (const y of signed) faces.push([x,y,1,1]);
for (const x of signed) for (const y of signed) faces.push([x,y,-1,1],[x,y,1,-1]);
const decagon = f => f[2] === 1 && f[3] === 1;
const weight = f => decagon(f) ? 4 : 2;
const step = ([x,y,u,v]) => [v*y,x,v,u];
const back = ([x,y,u,v]) => [y,u*x,v,u];
const reverse = ([x,y,u,v]) => [x,v*y,u,v];
const chargeUp = (f,g,n) => {
  if (mod(f[0]-2*g[0])) return false;
  if (n===1 && f[1]===g[1] && decagon(g)) {
    if (decagon(f)) return 2;
    if (f[2]===-1) return 3;
  }
  if (n===2 && f[2]===-1 && g[3]===-1) return 2;
  return 0;
};
const plus = (f,g,n) => chargeUp(f,g,n) || chargeUp(reverse(g),reverse(f),n);
const value = (f,g,n,F,G) => {
  const half = (40 - n*(weight(f)+weight(g)))/2;
  return half + plus(f,g,n) - plus(G,F,n);
};
// An arc points out from the corner, along f and against g.
const count = faces.length, indices = faces.map((_,i) => i);
const arc = faces.map(f => faces.map(g => {
  let F = f, G = g, h = Infinity;
  for (let n=1; n<=4; ++n) {
    F = step(F);
    G = back(G);
    if (n>2 && decagon(f) && decagon(g)) break;
    const w = value(f,g,n,F,G);
    assert.ok(w >= 8 && w <= 24);
    assert.equal(w + value(G,F,n,g,f), 40 - n*(weight(f)+weight(g)));
    h = Math.min(h,w);
    if (F[0]+G[0] !== 0) break;
  }
  return h;
}));
for (const i of indices) for (const j of indices) for (const m of indices) {
  const total = faces[i][0]+faces[j][0]+faces[m][0], cost = arc[i][j]+arc[j][m];
  if (!mod(total)) assert.ok(cost+arc[m][i]>=40);
  for (const n of indices) {
    if (!mod(total+faces[n][0])) assert.ok(cost+arc[m][n]+arc[n][i]>=40);
  }
}

// A lower bound for the charge for an interior chain between two boundary faces.
// More than three interior arcs cost at least 32 quarter units.
const lower = indices.map(i => indices.map(j => k.map(z => {
  let cost = 32;
  if (i===j && !mod(z-faces[i][0])) cost = 0;
  const left = mod(z-faces[i][0]-faces[j][0]);
  if (!left) cost = Math.min(cost,arc[i][j]);
  for (const r of indices) {
    if (!mod(left-faces[r][0])) cost = Math.min(cost,arc[i][r]+arc[r][j]);
    for (const t of indices) {
      if (!mod(left-faces[r][0]-faces[t][0])) {
        cost = Math.min(cost,arc[i][r]+arc[r][t]+arc[t][j]);
      }
    }
  }
  return cost;
})));
const next = faces.map(f => faces.findIndex(g => step(f).every((x,i) => x === g[i])));
assert.ok(next.every(i => i>=0));
const nodes = new Map(), edges = [];
const key = (q,a,i) => [q,a,i].join(':');
for (const q of graph.keys()) for (const a of 'ab') for (const i of indices) {
  nodes.set(key(q,a,i), {q,a,i,value:0});
}
for (const source of nodes.values()) {
  const {q,a,i} = source, b = a === 'a' ? 'b' : 'a';
  const [cycle, from] = graph.get(q)[a];
  for (const [r, record] of graph) {
    const [targetCycle, to] = record[a];
    if (cycle !== targetCycle || from === to) continue;
    const z = mod(to-from);
    for (const j of indices) {
      const target = nodes.get(key(r,b,next[j]));
      assert.ok(target);
      edges.push([source, target, weight(faces[i])-lower[i][j][z]]);
    }
  }
}
for (let i=0; i<nodes.size; ++i) {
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
assert.equal(Math.max(...values), 21);
console.log('PowerFour:', nodes.size, 'states,', edges.length, 'transitions, potential max', Math.max(...values));
