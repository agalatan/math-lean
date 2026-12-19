// codex-8e3d, #141. A finite action proving the three-shift implication.
// Right actions throughout. The only group relators needed for the
// 25-point row cover are step norms for words of at most two letters.
import assert from 'node:assert/strict';
// Coset deductions adapted from shiftedCosets.mjs.
const letters=Array.from({length:10},(_,i)=>i);
const inv=w=>w.slice().reverse().map(x=>x^1);
const five=[0,1,2,3,4];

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
  const live=parent.map((_,i)=>i).filter(i=>i>0&&root(i)===i);
  assert.equal(live.length,25);
  console.log('triple cover',parent.length-1,live.length);
  return live.map(i=>letters.map(x=>live.indexOf(step(i,x))));
}


const rels=[];
for(const w of [...letters.map(i=>[i]),...letters.flatMap(i=>letters.map(j=>[i,j]))]){
  for(const d of five)rels.push(five.flatMap(j=>w.map(x=>(x+2*d*j)%10)));
}
const tbl=index(rels,[[0],[2],[8]]);
// A point (i,j) represents T w_i y^j. Right multiplication by x
// appends x_{-j} to the row representative, right multiplication by y
// increments j. The permutations cover the actual triple action.
const id=Array.from({length:125},(_,i)=>i);
const X=id.map(k=>5*tbl[Math.floor(k/5)][2*((5-k%5)%5)]+k%5);
const Y=id.map(k=>k-k%5+(k+1)%5);
const key=g=>String.fromCharCode(...g);
const mul=(a,b)=>a.map(i=>b[i]);
const rev=a=>{const b=[];a.forEach((v,i)=>{b[v]=i});return b};
const cj=(a,b)=>mul(mul(rev(b),a),b);
const cm=(a,b)=>mul(rev(a),cj(a,b));
const power=(a,n)=>Array(n).fill(a).reduce(mul,id);
const gens=[X,Y];
for(const a of gens){
  assert.deepEqual(a.slice().sort((i,j)=>i-j),id);
  assert.deepEqual(power(a,5),id);
}
let simple=gens;
for(let length=2;length<=7;length++)simple=simple.flatMap(a=>gens.map(b=>cm(a,b)));
for(const w of simple)assert.deepEqual(w,id);

const S=[id], seen=new Set([key(id)]);
const X1=cj(X,Y);
for(const s of S)for(const a of [X,X1]){
  const t=mul(s,a);
  if(seen.has(key(t)))continue;
  seen.add(key(t)); S.push(t);
}
assert.equal(S.length,125);
// Canonical right coset S p. Compare s p and t p at the first
// point where s and t differ, since p is a permutation.
const diff=S.map(s=>S.map(t=>s.findIndex((v,i)=>v!==t[i])));
function canonical(p){
  let k=0;
  for(let i=1;i<S.length;i++){
    const j=diff[k][i];
    if(p[S[i][j]]<p[S[k][j]])k=i;
  }
  return key(mul(S[k],p));
}
const paths=[],cosets=[],table=[],dictionary=new Map();
function insert(p,w){
  const k=canonical(p);
  if(!dictionary.has(k)){
    dictionary.set(k,cosets.length);cosets.push(p);paths.push(w);
  }
  return dictionary.get(k);
}
insert(id,[]);
for(let j=0;j<cosets.length;j++)
  table.push(gens.map((g,i)=>insert(mul(cosets[j],g),[...paths[j],i])));
assert.equal(cosets.length,15625);
console.log('subgroup and index',S.length,cosets.length);

const run=(a,p)=>p.reduce((t,i)=>table[t][i],a);
const W=five.map(i=>Array(i).fill(1));
const d1=[1,1,1,1,0,1]; // x^y
const lines=W.map(w=>run(0,w));
const hit=new Set(lines);
// Right S-multiplication preserves commutation. Take one representative
// of each left multiplier s needed for the power rule on S p.
let stabilizers=[[]];
for(const wd of [[0],d1,[0,0,0,0,1,1,1,1,0,0,0,0,1,0,...d1]])
  stabilizers=stabilizers.flatMap(z=>W.map(k=>[...z,...k.flatMap(()=>wd)]));
const maps=stabilizers.map(w=>table.map((_,j)=>run(j,w)));
for(const j of hit){
  hit.add(table[j][0]);hit.add(run(j,d1));
  for(const map of maps){
    let a=j;
    for(let i=2;i<=4;i++){a=run(map[a],paths[j]);hit.add(a)}
  }
}
console.log('after powers',hit.size);
for(let j=0;j<table.length;j++)if(!hit.has(j)){
  const row=lines.map(k=>run(k,paths[j]));
  assert(row.slice(1).every(t=>hit.has(t)));
  hit.add(j);
}
assert.equal(hit.size,cosets.length);
console.log('after norms',hit.size);
