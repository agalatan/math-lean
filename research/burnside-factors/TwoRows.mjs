// codex-8e3d, #329. Right coset enumeration adapted from threeShifts.mjs.
// The first five positive letters are u_i, the next five v_i.
import assert from 'node:assert/strict';

const letters = Array.from({length: 20}, (_, i) => i);
const five = [0, 1, 2, 3, 4];
const inv = w => w.slice().reverse().map(x => x ^ 1);
const shift = (w, i) => w.map(x => (x + 50 + 2*i) % 10 + (x >= 10 ? 10 : 0));
const pow = (w, r) => r < 0 ? pow(inv(w), -r) : Array(r).fill(w).flat();
const cm = (x, y) => [...inv(x), ...inv(y), ...x, ...y];

function index(rels,loops) {
  const starts=letters.map(()=>[]);
  for(const w of rels) for(const z of [w,inv(w)]) {
    const n=z.every(x=>x===z[0]) ? 1 : z.length;
    for(let i=0;i<n;i++)starts[z[i]].push(z.slice(i+1).concat(z.slice(0,i)));
  }
  const empty=()=>letters.map(()=>0);
  const parent=[0], graph=[empty()];
  let count=0;
  function fresh() {
    const n=parent.length;
    if(n>10000)throw Error('Coset name limit');
    parent.push(n);
    graph.push(empty());
    count++;
    return n;
  }
  function root(a) {
    while(a!==parent[a])a=parent[a]=parent[parent[a]];
    return a;
  }
  const step=(a,x)=>root(graph[root(a)][x]);
  const pending=[], toMerge=[];
  function connect(a,x,b) {
    const f=step(a,x), r=step(b,x^1);
    if(f) {if(f!==b)toMerge.push(f,b); return}
    if(r) {if(r!==a)toMerge.push(r,a); return}
    graph[a][x]=b;
    graph[b][x^1]=a;
    pending.push(a,x,b);
  }
  function identify() {
    while(toMerge.length) {
      let a=root(toMerge.pop()),b=root(toMerge.pop());
      if(a===b)continue;
      if(a>b)[a,b]=[b,a];
      parent[b]=a;
      count--;
      for(const x of letters) {
        const c=root(graph[b][x]);
        if(!c)continue;
        const f=step(a,x);
        if(f) {if(f!==c)toMerge.push(f,c)}
        else {graph[a][x]=c; pending.push(a,x,c)}
        const r=step(c,x^1);
        if(r) {if(r!==a)toMerge.push(r,a)}
        else {graph[c][x^1]=a;pending.push(c,x^1,a)}
      }
    }
  }
  // For a known edge a --x--> b scan a cyclic relator xw from b back to a.
  function scan(a,b,w) {
    let i=0,j=w.length-1,z;
    while(i<=j&&(z=step(b,w[i]))) {b=z;i++}
    if(i>j) {if(a!==b)toMerge.push(a,b);return}
    while(i<j&&(z=step(a,w[j]^1))) {a=z;j--}
    if(i===j)connect(b,w[i],a);
  }
  function propagate() {
    while(pending.length) {
      const b=pending.pop(),x=pending.pop(),a=pending.pop();
      for(const w of starts[x]) {
        scan(root(a),root(b),w);
        identify();
      }
    }
  }
  const base=fresh();
  // Introduce each subgroup loop by following a path with fresh names.
  // Its endpoints represent the same coset, even if the table is incomplete.
  for(const w of loops){
    let a=base;
    for(const x of w){
      if(!step(a,x))connect(a,x,fresh());
      a=step(a,x);
    }
    toMerge.push(a,base);
    identify();
    propagate();
  }
  for(let a=1;a<parent.length;a++) if(root(a)===a)
    for(const x of letters) if(!step(a,x)) {connect(root(a),x,fresh()); propagate()}
  let survivors=0;
  for(let a=1;a<parent.length;a++) if(root(a)===a) {
    survivors++;
    for(const x of letters) {
      assert(step(a,x)>0);
      assert.equal(step(step(a,x),x^1),a);
    }
    for(const w of rels)assert.equal(w.reduce(step,a),a);
  }
  for(const w of loops)assert.equal(w.reduce(step,base),base);
  assert.equal(survivors,count);
  const live=parent.map((_,i)=>i).filter(i=>i>0&&root(i)===i);
  return [parent.length-1,live.length];
}

function canonical(w) {
  // Rotations, inversion and free cancellation suffice here.
  const a = [];
  for (const x of w) {
    if (a.at(-1) === (x ^ 1)) a.pop();
    else a.push(x);
  }
  while (a.length && a[0] === (a.at(-1) ^ 1)) {
    a.pop();
    a.shift();
  }
  if (!a.length) return '';
  const variants = [];
  for (const b of [a, inv(a)]) {
    for (let j = 0; j < b.length; j++)
      variants.push(b.slice(j).concat(b.slice(0, j)).join(','));
  }
  return variants.sort()[0];
}

const u = [0], v = [10], g = [...u, ...v];
const rels = [cm(u, shift(u, 1)), cm(u, shift(u, 2)),
              cm(v, shift(v, 1)), cm(v, shift(v, 2)), cm(u, v)];
for (const w of [u, v, ...[1,-1,2,-2].map(r => [...u, ...pow(v,r)])])
  for (const d of five) rels.push(five.flatMap(i => shift(w, d*i)));

// With k=-2, l=-1, use u=(g^k A)^(-1), v=g^l A and A=u v^2.
rels.push([...pow(u, 2), ...pow(v, -2), ...inv(shift(g, 1)),
           ...inv(shift(g, 3)), ...inv(shift(g, 4)), ...g, ...shift(g, 3)]);
const keys = new Set(rels.flatMap(w => five.map(i => canonical(shift(w, i)))));
keys.delete('');
const rows = [...keys].map(s => s.split(',').map(Number));
const loops = [shift(u, 1), shift(u, 2), v, shift(v, -1)];
const [names, live] = index(rows, loops);
console.log('relators', rows.length, 'names', names, 'survivors', live);
assert(live <= 5);
