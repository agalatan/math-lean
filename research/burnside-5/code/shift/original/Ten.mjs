// Burnside-Shift/Ten.mjs
// Test length-10 nonpower relations mapping trivially to the marked UT3(5) pair.
// Assumes exponent five.
// A digit string encodes alternating powers of a,b, starting with a.
// The quotient satisfying the relation is finite if coset scans on <a>
// close with a finite table. The construction proves an upper bound.
import assert from 'node:assert/strict';

function canonical(t) {
  const candidates = [];
  for (const q of [t,t.slice().reverse()]) {
    for(let i=0;i<q.length;i++) {
      const row = q.slice(i).concat(q.slice(0,i));
      const scale = row.slice(0,2).map(d=>[0,1,3,2,4][d]);
      candidates.push(row.map((v,j)=>v*scale[j%2]%5).join(''));
    }
  }
  return candidates.sort()[0];
}
function allCases(n) {
  const ks=new Set();
  for(let i=0;i<4**(n-2);i++)
    ks.add(canonical([1,1,...Array.from({length:n-2},(_,j)=>1+(i>>2*j&3))]));
  return [...ks].sort();
}
const letters=[0,1,2,3], inv=w=>w.slice().reverse().map(x=>x^1);
const fifth=w=>Array(5).fill(w).flat();
const decode=row=>Array.from(row,(q,i)=>Array(q>2?5-q:+q).fill(2*(i%2)+(q>2?1:0))).flat();


const powers=[fifth([0]),fifth([2])];
for(let i=1;i<=2;i++) for(let j=1;j<=4;j++)powers.push(fifth(decode(''+i+j)));
for(let i=0;i<256;i++){
  const t=Array.from({length:4},(_,j)=>1+(i>>2*j&3));
  if(t.join('')!==canonicalNoScale(t))continue;
  if(t[0]===t[2]&&t[1]===t[3])continue;
  powers.push(fifth(decode(t.join(''))));
}
function canonicalNoScale([a,b,c,d]){
  return [[a,b,c,d],[c,d,a,b],[5-c,5-b,5-a,5-d],[5-a,5-d,5-c,5-b]]
    .map(t=>t.join('')).sort()[0];
}
function index(row) {
  const rels=[decode(row),...powers];
  const starts=letters.map(()=>[]);
  for(let j=0;j<rels.length;j++)for(const z of [rels[j],inv(rels[j])])
    for(let i=0;i<z.length/(j>=1?5:1);i++)starts[z[i]].push(z.slice(i+1).concat(z.slice(0,i)));
  const limit=600000;
  const parent=new Uint32Array(limit+3),graph=new Uint32Array((limit+3)*4);
  let count=0,last=0;
  function fresh() {
    const n=++last;
    if(n>limit)throw Error('Limit reached at '+row);
    parent[n]=n;
    count++;
    return n;
  }
  function root(a) {
    while(a!==parent[a])a=parent[a]=parent[parent[a]];
    return a;
  }
  const step=(a,x)=>root(graph[4*root(a)+x]);
  const pending=[], toMerge=[];
  function connect(a,x,b) {
    const f=step(a,x), r=step(b,x^1);
    if(f) {if(f!==b)toMerge.push(f,b); return}
    if(r) {if(r!==a)toMerge.push(r,a); return}
    graph[4*a+x]=b;
    graph[4*b+(x^1)]=a;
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
        const c=root(graph[4*b+x]);
        if(!c)continue;
        const f=step(a,x);
        if(f) {if(f!==c)toMerge.push(f,c)}
        else {graph[4*a+x]=c; pending.push(a,x,c)}
        const r=step(c,x^1);
        if(r) {if(r!==a)toMerge.push(r,a)}
        else {graph[4*c+(x^1)]=a;pending.push(c,x^1,a)}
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
        if(toMerge.length)identify();
      }
    }
  }
  const base=fresh();
  connect(base,0,base);
  propagate();
  for(let a=1;a<=last;a++) if(root(a)===a)
    for(const x of letters) if(!step(a,x)) {connect(root(a),x,fresh()); propagate()}
  let survivors=0;
  for(let a=1;a<=last;a++) if(root(a)===a) {
    survivors++;
    for(const x of letters) {
      assert(step(a,x)>0);
      assert.equal(step(step(a,x),x^1),a);
    }
    for(const w of rels)assert.equal(w.reduce(step,a),a);
  }
  assert.equal(step(base,0),base);
  assert.equal(survivors,count);
  return [survivors,last];
}


function vanishes(t) {
  let a=0,b=0,z=0;
  for(let j=0;j<t.length;j++) {
    if(j%2){b+=+t[j];z+=a*t[j]}
    else a+=+t[j];
  }
  return !(a%5||b%5||z%5);
}
const rows=allCases(10).filter(t=>t!=='1111111111'&&vanishes(t));
assert.equal(rows.length,31);
let cases=0,max=0;
const counts={};
for(const t of rows) {
  // Replace the second generator by a power to speed up one enumeration.
  const k=t==='1122132143'?2:1;
  const row=Array.from(t,(a,j)=>a*(j%2?k:1)%5).join('');
  const [bound,allocated]=index(row);
  console.log(t,row,bound,allocated);
  assert(bound<=15625);
  counts[bound]=(counts[bound]??0)+1;
  cases++;max=Math.max(max,allocated);
}
console.log({classes:rows.length,cases,max,counts});
