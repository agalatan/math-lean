// codex-8e3d, #685. S149, exact coset deductions adapted from shiftedCosets.mjs.
import assert from 'node:assert/strict';

const inv = w => w.slice().reverse().map(x => x ^ 1);
const power = (w,k) => k < 0 ? power(inv(w),-k) : Array(k).fill(w).flat();
const cj = (w,t) => [...inv(t), ...w, ...t];
const unit = [1,-1,2,-2], five = [0,1,2,3,4];
const mod = i => (i % 5 + 5) % 5;
const cycle = f => [1,2,3,4,5].flatMap(f);

function index(nletters,rels,loops) {
  const letters = Array.from({length: 2*nletters}, (_,i) => i);
  for (const w of [...rels, ...loops]) assert(w.length && w.every(x => letters.includes(x)));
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
    if(n>200000)throw Error('Coset name limit');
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
  return [survivors,parent.length-1];
}


// The normal closure of x in the quotient by q. Even letters are x_i.
const p = (i,k=1) => power([2*mod(i)],k);
const rows = [];
for (const k of unit) for (const d of [1,2])
  rows.push(cycle(j => p(j*d,k)));
for (const i of five) rows.push(p(i,5));
for (const i of five) rows.push([...p(i,2), ...p(i+1), ...p(i+3), ...p(i+1)]);
const size = index(5,rows,[p(0)]);
assert.equal(size[0],125);
console.log('index over a cyclic subgroup, names', size);

// In the shear extension use x,y,s. All extra laws are in the base.
const x = [0], y = [2], s = [4];
const laws = [power(x,5), power(y,5), power(s,5),
  [...cj(y,s),...inv(y)], [...cj(x,s),...inv([...x,...y])]];
for (const r of [1,2]) for (const m of unit)
  laws.push(power([...power(x,r),...power(y,m)],5));
for (const k of unit) for (const d of [1,2]) {
  laws.push(five.flatMap(j => cj(power(x,k),power(y,j*d))));
  for (const l of [1,2]) for (const v of unit) {
    const w = [...power(x,k), ...power(cj(x,power(y,l)),v)];
    laws.push(power(w,5),five.flatMap(j => cj(w,power(y,j*d))));
  }
}
const skip = (l,i) => (l===0 && (i===1 || i===3)) || (l===4 && i===1);
let passes = 0;
for (const l of [0,2,3,4]) {
  const names = [];
  for (const i of five) {
    if (skip(l,i)) { names.push(null); continue; }
    const b = cj([...power(s,l), ...x],power(y,i));
    const [bound,count] = index(3,laws,[[...s,...x], b]);
    assert.equal(bound,1);
    names.push(count);
    passes++;
  }
  console.log('second stride', l, 'names', names);
}
assert.equal(passes,17);

// Labels (k,r,t) in the note. The extra letter y has no exceptions.
function skipPair([k,r,t],[l,u,v]) {
  if (!k && l) return skipPair([l,u,v],[k,r,t]);
  if (!k || k===l || r!==u) return false;
  const h = five.find(j => mod(j*k)===1);
  return skip(mod(h*l),mod(h*(v-t)));
}
const grid = five.flatMap(k => five.flatMap(r => five.map(t => [k,r,t])));
let tested = grid.length, untested = 0;
for (const [j,a] of grid.entries()) for (const b of grid.slice(0,j)) {
  assert.equal(skipPair(a,b),skipPair(b,a));
  if (skipPair(a,b)) untested++;
  else tested++;
}
assert.deepEqual([grid.length+1,tested,untested],[126,7625,250]);
console.log('labels, covered pairs, omitted pairs', grid.length+1,tested,untested);

const norms = grid.filter(([k,,t]) => k && !t);
const factors = grid.filter(([k,,t]) => !k && !t);
let direct = 0, fixed = 0;
for (const [j,a] of norms.entries()) {
  for (const b of [...norms.slice(0,j),...factors]) {
    assert(!skipPair(a,b));
    direct++;
  }
  const [k,r] = a, i = mod(k-r);
  if (mod(2*i)===mod(k-1)) {
    assert.equal(mod(k-1-i),i);
    for (const t of five) if (t!==i) {
      assert.notEqual(mod(k-1-t),t);
      fixed++;
    }
  }
}
assert.deepEqual([direct,fixed],[290,16]);
console.log('direct tests, reflected commutators',direct,fixed);

// Short spelling for i=3, k=2, with x=a and y=[a,b].
const inverse = w => [...w].reverse().map(c =>
  c === c.toUpperCase() ? c.toLowerCase() : c.toUpperCase()).join('');
const repeat = (w,i) => mod(i)<=2 ? w.repeat(mod(i)) : inverse(w).repeat(5-mod(i));
function free(w) {
  let out = '';
  for (const c of w) out = out.endsWith(inverse(c)) ? out.slice(0,-1) : out+c;
  return out;
}
const marked = (i,k) => free(five.map(j => 'a'+repeat('ABab',-i-j*k)).join(''));
const u = marked(3,2), v = marked(4,2);
assert.equal(u,'BabABabaaBAbaBAbaBabaBAba');
assert.equal(v,'BabaBAbaBabABabaaBAbaBAba');
function cyclic(w) {
  const runs = [];
  for (const c of w) {
    const letter = c.toLowerCase();
    const z = (letter===c ? 1 : -1) +
      (runs.at(-1)?.[0]===letter ? runs.pop()[1] : 0);
    if (mod(z)) runs.push([letter,z]);
  }
  while (runs.length > 1 && runs[0][0] === runs.at(-1)[0]) {
    runs[0][1] += runs.pop()[1];
    if (!mod(runs[0][1])) runs.shift();
  }
  return runs.map(([c,i]) => repeat(c,i));
}
const rotate = (r,i) => [...r.slice(i), ...r.slice(0,i)];
function canonical(r) {
  const words = r.map((_,j) => rotate(r,j).join(''));
  return cyclic([...words,...words.map(inverse)].sort()[0]);
}
let row = cyclic(inverse(u)+inverse(v)+u+v);
assert.equal(row.join('').length,82);
for (const [j,root,n] of [[1,'bABa',81],[19,'baBAbaBa',71],[1,'BAba',76],[49,'BAbaa',70]]) {
  assert(j < row.length);
  row = canonical(cyclic(inverse(root).repeat(5)+rotate(row,j).join('')));
  assert.equal(row.join('').length,n);
}
assert.equal(row.join(''),'AABAbaBAbaBabABabaBabABabABAAbAABAbaaBAbaBabaBAbaBaabaBabAABabABAbaBAb');
console.log('cyclic target',row.join(''));
