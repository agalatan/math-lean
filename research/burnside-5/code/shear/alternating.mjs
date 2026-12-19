// codex-8e3d, #131. Adapted from burnside-collision/checks/Syllable8.mjs.
// Upper bound on the number of right cosets of <U> in <A_0,...,A_4>.
// Positive generators A_0,...,A_4,U have even labels, inverses odd.
import assert from 'node:assert/strict';

const letters=Array.from({length:12},(_,i)=>i);
const inv=w=>w.slice().reverse().map(x=>x^1);
const A=i=>2*(i%5), U=10;
const norm=f=>[1,2,3,4,5].flatMap(f);
const rels=[];
for(let i=0;i<5;i++){
  const a=A(i), b=A(i+1);
  rels.push([a^1,b^1,a,b,U^1]);
}
for(const k of [1,2,-2,-1])for(const d of [1,2])
  rels.push(norm(j=>Array(Math.abs(k)).fill(A(j*d)^(k<0?1:0))));
for(const i of [1,2])for(const d of [1,2,3,4])
  rels.push(norm(j=>[A(j*d),A(i+j*d)]));
for(let a=0;a<=U;a+=2)rels.push(Array(5).fill(a));
assert.equal(rels.length,27);

function index() {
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
  connect(base,U,base);
  propagate();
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
  assert.equal(step(base,U),base);
  assert.equal(survivors,count);
  return [survivors,parent.length-1];
}

const [survivors,names]=index();
assert.equal(survivors,3125);
console.log({survivors,names,pairOrderAtMost:5*5*survivors});
