// checks/Cyclic.mjs
// A cyclic image of the orbit H forces ambient order at most 5^5.
// Node.js 20+, no external packages. Only force a missing edge when it is
// the last gap in a relator, and only identify endpoints forced equal.
import assert from 'node:assert/strict';

const alphabet='aAbBcCdDeE';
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
function certify(degree,maxLength,relators,subgroup,expected) {
  const letters=alphabet.slice(0,degree);
  // Inverses and cyclic rotations of a relation are again relations.
  const words=new Set();
  function include(s) {
    for(const z of [s,inverse(s)]) for(let k=0;k<z.length;k++)
      words.add(z.slice(k)+z.slice(0,k));
  }
  function powers(s) {
    if(s && s[0]!==inverse(s.at(-1))) include(s.repeat(5));
    if(s.length<maxLength) for(const c of letters)
      if(!s || inverse(c)!==s.at(-1)) powers(s+c);
  }
  powers('');
  for(const s of relators) include(simplify(s));
  const indexed=Array.from(letters,()=>[]);
  for(const s of [...words].sort()) {
    const v=[...s].map(c=>alphabet.indexOf(c));
    indexed[v[0]].push(v);
  }

  const cap=80000, parent=new Int32Array(cap);
  const edge=Array.from(letters,()=>new Int32Array(cap));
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
      for(let c=0;c<degree;c++) {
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
  for(const s of subgroup) {
    // Following this subgroup word must end at the root.
    let a=1;
    for(let i=0;i<s.length;++i) {
      const c=alphabet.indexOf(s[i]);
      assert(c>=0 && c<degree);
      if(i+1===s.length) link(a,c,1);
      else {
        if(!edge[c][a]) link(a,c,fresh());
        a=edge[c][a];
      }
    }
    merge();
  }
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
    for(let c=0;c<degree;c++) {
      const b=edge[c][a];
      assert(b && root(b)===b && edge[c^1][b]===a);
    }
    for(const r of words) {
      let b=a;
      for(const t of r) b=edge[alphabet.indexOf(t)][b];
      assert.equal(b,a);
    }
  }
  assert.equal(survivors,count-merges);
  assert.equal(survivors,expected);
  for(const s of subgroup) {
    let a=1;
    for(const c of s) a=edge[alphabet.indexOf(c)][a];
    assert.equal(a,1);
  }
  console.log("bound",survivors);
  console.log({degree,maxLength,subgroupWords:subgroup.length,count,merges,survivors});
}

// The five letters a,b,c,d,e denote y^{x^{i-1}}, i=0,...,4.
const I=[0,1,2,3,4],p=i=>'abcde'[(i+5)%5]
const rel=[]
for(const i of I){
  const q=p(i)+inverse(p(i+1)), w=p(i+1)+p(i+2)
  rel.push(q+w+inverse(q)+inverse(w))
}
for(const step of [1,2,3,4]) for(const r of [1,2])
  rel.push(I.map(i=>p(i*step).repeat(r)).join(''))
certify(10,2,rel,['aB','bc'],25)
