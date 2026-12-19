// Burnside-Collision/Search.mjs
// A partial coset enumeration of D in X. The letters a,...,e now mean x_i.
import assert from 'node:assert/strict'
import {alphabet, inv as flip, inverse, norm} from './Index25.mjs'
const code=w=>[...w].map(c=>2*(alphabet.indexOf(c)%5)+Number(c<'a'))
const letters=Array.from({length:10},(_,i)=>i), inv=w=>w.slice().reverse().map(x=>x^1)
function free(w) {
  const s=[]
  for(const z of w){
    if(s.at(-1)===flip(z))s.pop()
    else if(s.at(-1)===z&&s.at(-2)===z){s.pop();s.pop();s.push(flip(z),flip(z))}
    else s.push(z)
  }
  return s.join('')
}
const q=free(inverse('Ba')+'A'+'Ba'+'a'),r=free(inverse(q)+'A'+q+'a')
function probes(g){
  const pair=['AA'+g+'aa','aa'+g+'AA'].map(free)
  const out=[[]]
  function rec(w,i,k){
    if(k===0)return
    for(let j of [1,-1,2,-2]){
      const z=free(w+(j<0?inverse(pair[i]):pair[i]).repeat(Math.abs(j)))
      out.push(code(z));rec(z,1-i,k-1)
    }
  }
  rec('',0,4);rec('',1,4)
  assert.equal(out.length,681)
  return out
}
const relStrings=new Set()
function fill(w,n){
  if(w)for(let k=0;k<5;k++){
    let t=free(norm(w,k))
    while(t.length>1&&t[0]===flip(t.at(-1)))t=t.slice(1,-1)
    if(!t)continue
    const orbit=[t,inverse(t)].flatMap(s=>[...s].map((_,i)=>s.slice(i)+s.slice(0,i)))
    relStrings.add(orbit.sort()[0])
  }
  if(n)for(let c of alphabet)if(w.at(-1)!==flip(c))fill(w+c,n-1)
}
fill('',Number(process.argv[2]??2))
const rels=[...relStrings].map(code)
  const starts=letters.map(()=>[]);
  for(const w of rels) for(const z of [w,inv(w)])
    for(let i=0;i<z.length;i++)starts[z[i]].push(z.slice(i+1).concat(z.slice(0,i)));
  const parent=[0], graph=[[0,0,0,0]];
  let count=0;
  function fresh() {
    const n=parent.length;
    if(n>200000)throw Error('Limit reached');
    parent.push(n);
    graph.push(Array(10).fill(0));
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

connect(base,4,base);connect(base,6,base);propagate()
function namePath(w){
  let a=base
  for(const x of w){
    if(!step(a,x)){connect(root(a),x,fresh());propagate()}
    a=step(a,x)
  }
  return a
}
const qProbe=probes(q).map(namePath),rProbe=probes(r).map(namePath)
function result(){
  const qN=new Set(qProbe.map(root)).size,rN=new Set(rProbe.map(root)).size
  console.log({rels:rels.length,named:parent.length-1,alive:count,qN,rN})
  if(qN<681||rN<681)throw Error('Potential collision. Extract and verify the proof independently.')
}
result()
const limit=Number(process.argv[3]??30000)
for(let i=1;i<parent.length&&parent.length<=limit;i++)if(i===root(i)){
  for(const x of letters)if(!step(i,x)){connect(root(i),x,fresh());propagate()}
}
for(let i=1;i<parent.length;i++)for(let x of letters)if(step(i,x))assert.equal(step(step(i,x),x^1),root(i))
result()
