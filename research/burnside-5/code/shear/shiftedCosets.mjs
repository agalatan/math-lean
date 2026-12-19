// codex-8e3d, #138. Upper bounds in the ordinary group, no HWW input.
// Coset deductions adapted from alternating.mjs. Even letters are g_i,
// the conjugates of g by n^i. Odd letters are their inverses.
import assert from 'node:assert/strict';

const letters=Array.from({length:10},(_,i)=>i);
const inv=w=>w.slice().reverse().map(x=>x^1);
const pow=(i,k=1)=>Array(Math.abs(k)).fill(2*((i+10)%5)+(k<0?1:0));
const cm=(a,b)=>[...inv(a),...inv(b),...a,...b];
const norm=f=>[1,2,3,4,5].flatMap(f);
const units=[1,-1,2,-2];
const common=[];
for(const k of units)for(const d of [1,2])
  common.push(norm(j=>pow(j*d,k)));
for(let i=0;i<5;i++)common.push(pow(i,5));
for(const r of units)for(const s of units)for(const d of [1,2])for(const l of [1,2])
  common.push(norm(j=>[...pow(j*d,r),...pow(j*d+l,s)]));
assert.equal(common.length,77);

// Cyclic reduction of a relator in the free product of five copies of C5.
function reduce(w){
  const u=[];
  for(const x of w){
    if(u.length&&u.at(-1)===(x^1))u.pop();
    else if(u.length>=2&&u.at(-1)===x&&u.at(-2)===x)u.splice(-2,2,x^1,x^1);
    else u.push(x);
  }
  if(u.length>=2&&(u[0]>>1)===(u.at(-1)>>1)){
    if(u[0]!==u.at(-1))return reduce(u.slice(1,-1));
    if(u.length>=3&&(u[1]===u[0]||u.at(-2)===u[0])){
      const j=u[1]===u[0]?u.length-1:1;
      return reduce([...u.slice(j),...u.slice(0,j)]);
    }
  }
  return u;
}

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

const A=i=>[...pow(i,-1),...pow(i+3,-1),...pow(i,-1),...pow(i+4),...pow(i+3),...pow(i+1)];
// Under the simultaneous inverse followed by conjugation by n^2,
// g_j goes to the inverse of g_{-j}. Shift by i after applying this map.
const B=i=>A(0).map(x=>2*((i+5-(x>>1))%5)+((x^1)&1));
function run(test,j){
  const rels=common.slice();
  for(let i=0;i<5;i++){
    if(test==='A'){
      rels.push(reduce([...A(i),...pow(i,-j)]));
    }else{
      // [A,g]=1 and A B^{-1}=g^j imply [B,g]=1.
      rels.push(reduce(cm(pow(i),A(i))),reduce(cm(pow(i),B(i))));
      rels.push(reduce([...A(i),...inv(B(i)),...pow(i,-j)]));
    }
  }
  const loops=test==='A'?[pow(0)]:[pow(0),A(0).slice(1),B(0).slice(1)];
  const [cosets,names]=index(rels,loops);
  console.log({test,j,cosets,names});
  assert.equal(cosets,test==='A-B'&&j===0?125:1);
}
for(const j of units)run('A',j);
for(const j of [0,...units])run('A-B',j);
