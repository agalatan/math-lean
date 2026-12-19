// minimal/axes.mjs
// Exact coset upper bound for <x> in the one-relator quotients.
// Node.js 20+, no external packages. Only force a missing edge when it is
// the last gap in a relator, and only identify endpoints forced equal.
import assert from 'node:assert/strict';

const alphabet='xXyY';
const inverse=w=>[...w].reverse().map(c=>alphabet[alphabet.indexOf(c)^1]).join('');
// Use the powers x^5=y^5=1 to shorten runs before scanning.
function simplify(s) {
  let stack=[];
  for(const c of s) {
    const t=alphabet.indexOf(c), last=stack.at(-1);
    if(last && last[0]===(t>>1)) {
      last[1]=(last[1]+(t&1?4:1))%5;
      if(last[1]===0) stack.pop();
    } else stack.push([t>>1,t&1?4:1]);
  }
  return stack.map(([i,m])=>alphabet[2*i+(m>=3?1:0)].repeat(Math.min(m,5-m))).join('');
}
function certify(relators) {
  // Inverses and cyclic rotations of a relation are again relations.
  const words=new Set();
  function include(s) {
    for(const z of [s,inverse(s)]) for(let k=0;k<z.length;k++)
      words.add(z.slice(k)+z.slice(0,k));
  }
  function powers(s) {
    if(s && s[0]!==inverse(s.at(-1))) include(s.repeat(5));
    if(s.length<4) for(const c of alphabet)
      if(!s || inverse(c)!==s.at(-1)) powers(s+c);
  }
  powers('');
  for(const s of relators) include(simplify(s));
  const indexed=[[],[],[],[]];
  for(const s of [...words].sort()) {
    const v=[...s].map(c=>alphabet.indexOf(c));
    indexed[v[0]].push(v);
  }

  const cap=200000, parent=new Int32Array(cap);
  const edge=Array.from({length:4},()=>new Int32Array(cap));
  const scans=[], conflicts=[];
  let count=0, merges=0;
  function fresh() {
    assert(++count<cap);
    return parent[count]=count;
  }
  function root(a) {
    while(a!==parent[a]) { parent[a]=parent[parent[a]]; a=parent[a]; }
    return a;
  }
  function link(a,c,b) {
    const t=edge[c][a], v=edge[c^1][b];
    if(t) { if(t!==b) conflicts.push(t,b); return; }
    if(v) { conflicts.push(v,a); return; }
    edge[c][a]=b; edge[c^1][b]=a;
    scans.push(a,c);
  }
  // If an edge collides with an already present one, its endpoints must
  // represent the same coset. Move the edges onto the smaller representative.
  function merge() {
    while(conflicts.length) {
      let a=root(conflicts.pop()), b=root(conflicts.pop());
      if(a===b) continue;
      if(a>b) [a,b]=[b,a];
      parent[b]=a; ++merges;
      for(let c=0;c<4;c++) {
        const t=edge[c][b];
        if(!t) continue;
        assert.equal(edge[c^1][t],b);
        edge[c^1][t]=edge[c][b]=0;
        link(a,c,root(t));
      }
    }
  }
  function scan() {
    while(scans.length) {
      const c=scans.pop(), a=scans.pop();
      if(root(a)!==a) continue;
      for(const word of indexed[c]) {
        if(root(a)!==a || !edge[c][a]) break;
        // Read the relator around the known edge in both directions.
        let b=a, d=a, i=0, j=word.length;
        while(i<j && edge[word[i]][b]) b=edge[word[i++]][b];
        while(i<j && edge[word[j-1]^1][d]) d=edge[word[--j]^1][d];
        if(i+1===j) link(b,word[i],d);
        if(i===j && b!==d) conflicts.push(b,d);
        merge();
      }
    }
  }

  fresh();
  link(1,0,1); // <x> x = <x>
  for(let a=1;a<=count;) {
    scan();
    if(root(a)!==a) { ++a; continue; }
    const c=edge.findIndex(row=>!row[a]);
    if(c<0) { ++a; continue; }
    // The target is a name for the coset represented by traversing the edge.
    // We make no assumption that this coset differs from an existing one.
    link(a,c,fresh());
  }
  scan();
  let survivors=0;
  for(let a=1;a<=count;a++) if(root(a)===a) {
    ++survivors;
    for(let c=0;c<4;c++) {
      const b=edge[c][a];
      assert(b && root(b)===b && edge[c^1][b]===a);
    }
    for(const r of relators) {
      let b=a;
      for(const t of r) b=edge[alphabet.indexOf(t)][b];
      assert.equal(b,a);
    }
  }
  assert.equal(survivors,count-merges);
  assert.equal(survivors,5**6);
  console.log({relations:relators.map(simplify),count,merges,survivors,orderBound:survivors*5});
}
certify(["xxyxYYXXYXyy"]);
certify(["xyxyXyXYXYxY"]);

// Enumerate freely reduced words with runs at most two.
// Truncated Magnus coefficients in F5, encoded by binary indices:
// 1 is the empty monomial, i -> 2*i or 2*i+1 appends x or y.
function magnusStep(v,c) {
  const u=v.slice(), letter=c>>1;
  if(c&1) {
    // Multiplication by (1+t)^(-1): u*(1+t)=v.
    for(let i=1;i<16;++i) {
      const j=2*i+letter;
      u[j]=(v[j]+5-u[i])%5;
    }
  } else {
    for(let i=1;i<16;++i) {
      const j=2*i+letter;
      u[j]=(v[j]+v[i])%5;
    }
  }
  return u;
}
function orbit(s) {
  const all=new Set();
  for(let sw=0;sw<=1;++sw) for(let m=0;m<4;++m) {
    const t=[...s].map(c=>{
      const a=alphabet.indexOf(c);
      return alphabet[a^(sw*2)^((m>>(a>>1))&1)];
    }).join('');
    for(const z of [t,inverse(t)]) for(let i=0;i<z.length;++i)
      all.add(z.slice(i)+z.slice(0,i));
  }
  return all;
}
const targets=["xxyxYYXXYXyy","xyxyXyXYXYxY"];
const expected=new Set(targets.flatMap(s=>[...orbit(s)]));
const hits=new Set(), vanish=new Set();
let tested=0;
function visit(s,v) {
  if(s) {
    ++tested;
    if(v.subarray(2).every(x=>x===0)) vanish.add(s);
    if(v.subarray(2,16).every(x=>x===0) && v.subarray(16).some(x=>x!==0)) {
      hits.add(s);
      assert.equal(s.length,12);
      assert(v.subarray(16).some(x=>x!==0));
    }
  }
  if(s.length===12) return;
  for(let c=0;c<4;++c) {
    if(s.at(-1)===alphabet[c^1] || s.endsWith(alphabet[c].repeat(2))) continue;
    visit(s+alphabet[c],magnusStep(v,c));
  }
}
const unit=new Uint8Array(32); unit[1]=1;
visit('',unit);
assert.deepEqual(hits,expected);
const relatorWords=new Set();
for(const q of orbit("xy".repeat(5))) {
  relatorWords.add(q);
  for(const z of alphabet) relatorWords.add(simplify(z+q+inverse(z)));
}
assert.deepEqual(vanish,relatorWords);
console.log({tested,vanishing:vanish.size,hits:hits.size,orbitSizes:targets.map(s=>orbit(s).size)});
