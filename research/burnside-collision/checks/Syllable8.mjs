// Burnside-Collision/Syllable8.mjs
// Test every nonempty cyclically alternating relation of <=8 syllables.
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

function powers(extra) {
  const roots=[[0],[2]];
  for(let i=1;i<=2;i++) for(let j=1;j<=4;j++)roots.push(decode(''+i+j));
  if(extra) {
    // All cyclically reduced roots involving <=4 ordinary letters,
    // up to cyclic shift and inversion. Repetitions are harmless.
    function extend(w) {
      if(w.length>1 && w[0]!== (w.at(-1)^1)) {
        const orbit=[];
        for(const z of [w,inv(w)])for(let t=0;t<z.length;t++)
          orbit.push(z.slice(t).concat(z.slice(0,t)).join(''));
        if(w.join('')===orbit.sort()[0]) roots.push(w);
      }
      if(w.length<4) for(const g of letters) if(!w.length||g!==(w.at(-1)^1)) extend([...w,g]);
    }
    extend([]);
  }
  return roots.map(fifth);
}
const basic=powers(false), extended=powers(true);

function index(row,extra) {
  const rels=[decode(row),...(extra?extended:basic)];
  const starts=letters.map(()=>[]);
  for(const w of rels) for(const z of [w,inv(w)])
    for(let i=0;i<z.length;i++)starts[z[i]].push(z.slice(i+1).concat(z.slice(0,i)));
  const parent=[0], graph=[[0,0,0,0]];
  let count=0;
  function fresh() {
    const n=parent.length;
    if(n>200000)throw Error('Limit reached at '+row);
    parent.push(n);
    graph.push([0,0,0,0]);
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
  connect(base,0,base);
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
  assert.equal(step(base,0),base);
  assert.equal(survivors,count);
  return [survivors,parent.length-1];
}

for(const n of [2,4,6,8]) {
  const rows=allCases(n), counts={};
  let max=0;
  for(let r of rows) {
    const hard=['11221324','11223143','11224433'].includes(r);
    const original=r;
    // A square can be removed since g^5=g²=1 implies g=1.
    while(r.length%4===0&&r.slice(0,r.length/2)===r.slice(r.length/2))r=r.slice(0,r.length/2);
    const [bound,allocated]=index(r,hard);
    if(hard)console.log({original,bound,allocated});
    if(n<=4)assert(bound<=5);
    assert(bound<=15625);
    counts[bound]=(counts[bound]??0)+1;
    max=Math.max(max,allocated);
  }
  console.log({syllables:n,rows:rows.length,counts,max});
}
