// lie/check.mjs
// Run with Node.js 20+. All arithmetic in F_5. No dependencies.
import assert from "node:assert/strict";
const { log } = console;
const range = n => Array.from({length:n}, (_, i) => i);
const vector = n => new Int32Array(n);
function unit(n, i) { const v = vector(n); v[i] = 1; return v; }
function add(v, w, scalar=1) {
  for (let i=0; i<v.length; ++i) v[i] = (v[i]+scalar*w[i])%5;
  return v;
}
// Sparse vectors as alternating column and coefficient, increasing columns.
function sparse(v, last=v.length-1, scale=1) {
  const row = [];
  for (let i=0; i<=last; ++i) if (v[i]%5) row.push(i, (v[i]*scale)%5);
  return row;
}
function axpy(v, row, scale) {
  for (let j=0; j<row.length; j+=2) v[row[j]] += scale*row[j+1];
}
function echelon(n) {
  const rows = new Array(n);
  const pivots = [];
  // Inputs are mutable. A pivot is a genuine relation, with nothing discarded.
  function sweep(v, insert, last=n-1) {
    for (let i=last; i>=0; --i) {
      const t = v[i]%5;
      if (!t) { v[i]=0; continue; }
      if (rows[i]) { axpy(v, rows[i], 5-t); v[i]=0; }
      else if (insert) {
        rows[i] = sparse(v, i, [0,1,3,2,4][t]);
        pivots.push(i);
        return true;
      } else v[i]=t;
    }
    return false;
  }
  return {rows, pivots, insert:(v,last)=>sweep(v,true,last),
          reduce(v) {sweep(v,false);return v;}};
}
function runs(w) { return (w.match(/x+|y+/g) || []).length; }
const words = [];
function generate(w) {
  if (runs(w)>8 || /xxxx|yyyy/.test(w)) return;
  words.push(w);
  generate(w+'x'); generate(w+'y');
}
generate('');
words.sort((v,w)=>runs(v)-runs(w) || v.length-w.length || (v>w)-(v<w));
const n = words.length;
assert.equal(n,19681);
const index = new Map(words.map((w,i)=>[w,i]));
const length = words.map(runs);
const weight = words.map(w=>{
  const dx = (w.match(/x/g)||[]).length;
  return 4*(dx%4)+(w.length-dx)%4;
});
// If a product requires nine runs it must not be used, even as a zero term.
const next = ['x','y','x','y'].map((letter,d)=>words.map(w=>{
  const z = d<2 ? w+letter : letter+w;
  if (/xxxx|yyyy/.test(z)) return -1;
  return index.get(z) ?? -2;
}));
function multiply(row,d) {
  const v = vector(n);
  let last=-1;
  for(let j=0;j<row.length;j+=2) {
    const k=next[d][row[j]];
    assert.notEqual(k,-2);
    if(k>=0) {v[k]+=row[j+1];last=Math.max(last,k);}
  }
  return {v,last};
}
const relations = echelon(n);
// E(r x) = 1+r x+3 r^2 x^2+r^3 x^3. Compute sum g^e, -2 <= e <= 2.
function norm(r,start) {
  const v = vector(n);
  for (let e=-2;e<=2;e++) {
    let a=unit(n,0);
    for(let j=0;j<r.length*Math.abs(e);++j) {
      const k=e>0 ? j%r.length : r.length-1-(j%r.length);
      const t=e>0 ? r[k] : 5-r[k];
      const b=vector(n);
      const coeff=[1,t,3*t*t%5,t*t*t%5];
      for(let i=0;i<n;++i) if(a[i]) {
        let p=i;
        for(let l=0;l<=3 && p!==-1;++l) {
          assert.notEqual(p,-2);
          b[p]=(b[p]+coeff[l]*a[i])%5;
          if(l<3)p=next[(start+k)%2][p];
        }
      }
      a=b;
    }
    add(v,a);
  }
  // Scaling a and b independently by nonzero powers projects to 16 characters.
  const parts=range(16).map(()=>vector(n));
  for (let i=0;i<n;++i) parts[weight[i]][i]=v[i];
  for (const part of parts) relations.insert(part);
}
const used=new Set();
for(let L=4;L<=8;L++) {
  for(const start of [0,1]) {
    if(L===4) norm([1,1],start);
  }
  let rank;
  do {
    rank=relations.pivots.length;
    for(let i=0;i<n && length[i]<L;i++) if(relations.rows[i] && !used.has(i)) {
      used.add(i);
      for(let d=0;d<4;++d) {
        const {v,last}=multiply(relations.rows[i],d);
        relations.insert(v,last);
      }
    }
  } while(rank!==relations.pivots.length);
}
const gaps=range(9).map(r=>words.filter((_,i)=>length[i]===r && !relations.rows[i]).length);
log("Nonpivots by number of runs",gaps);
assert.deepEqual(gaps,[1,6,18,54,114,63,6,0,5832]);
const list=range(n).filter(i=>length[i]<7 && !relations.rows[i]);
const m=list.length; assert.equal(m,262);
const pos=new Map(list.map((v,i)=>[v,i]));
const ops=range(4).map(d=>list.map(i=>{
  const a=relations.reduce(multiply([i,1],d).v);
  const b=vector(m);
  for (let j=0;j<n;j++)if(a[j]) {assert(pos.has(j));b[pos.get(j)]=a[j];}
  return sparse(b);
}));
function apply(v,M) {
  const b=vector(M.length);
  for (let i=0;i<M.length;i++) if(v[i])axpy(b,M[i],v[i]);
  for(let i=0;i<b.length;i++)b[i]%=5;
  return b;
}
function exponential(M) {
  return M.map((_,i)=>{
    const u=unit(M.length,i), x=apply(u,M), xx=apply(x,M);
    return sparse(add(add(add(u,x),xx,3),apply(xx,M)));
  });
}
const gens=ops.slice(0,2).map(exponential);
const more=echelon(m);
for (let key=1;key<4096;key++) {
  const a=unit(m,0), t=a.slice();
  let v=a;
  for(let j=1;j<=4;j++) {
    for(let s=key;s>1;s>>=1)v=apply(v,gens[s&1]);
    add(t,v);
  }
  more.insert(t);
}
log("Additional norm rank",more.pivots.length);
assert.equal(more.pivots.length,56);
for(let i=0;i<m;i++)for(let j=0;j<2;j++)for(let k=2;k<4;k++){
  const u=unit(m,i);
  more.insert(add(apply(apply(u,ops[j]),ops[k]),apply(apply(u,ops[k]),ops[j]),4));
}
// Quotient by a subspace invariant under all four operations.
for(const i of more.pivots) {
  const v=vector(m);axpy(v,more.rows[i],1);
  for(const M of ops)more.insert(apply(v,M));
}
const basis=range(m).filter(i=>!more.rows[i]);
const size=basis.length;
log("Final dimension",size);
const action=ops.map(M=>basis.map(i=>{
  const v=more.reduce(apply(unit(m,i),M));
  return sparse(basis.map(j=>v[j]));
}));
const one=unit(size,0);
function certify(action,indices,limit) {
  const size=indices.length, one=unit(size,0);
  // Compute radical powers. Every nonconstant basis word lies in the radical.
  let current=range(size).map(i=>unit(size,i));
  const dims=[size];
  for(let step=1;step<=limit;step++) {
    const h=echelon(size);
    for(const v of current) for(const M of action.slice(0,2)) h.insert(apply(v,M));
    current=h.pivots.map(i=>{const v=vector(size);axpy(v,h.rows[i],1);return v;});
    dims.push(current.length);
  }
  log("Powers of the augmentation ideal",dims);
  assert.equal(dims.at(-1),0);
  const right=action.slice(0,2).map(exponential);
  const left=action.slice(2,4).map(exponential);
  for(let d=0;d<2;d++){
    assert.deepEqual(apply(one,left[d]),apply(one,right[d]));
    for(let i=0;i<size;i++){
      const u=unit(size,i);
      let z=u;
      for(let j=1;j<=4;j++)z=apply(z,action[d]);
      assert(!z.some(Boolean));
      for(let k=2;k<4;k++)assert.deepEqual(
        apply(apply(u,action[d]),action[k]),apply(apply(u,action[k]),action[d]));
    }
  }
  for(const side of [0,2]) for(let i=0;i<size;i++){
    let a=one;
    const w=words[list[indices[i]]];
    for(const c of side ? [...w].reverse() : w)a=apply(a,action[side+(c==='x'?0:1)]);
    assert.deepEqual(a,unit(size,i));
  }
  return {dims,right};
}
const short=certify(ops,range(m),14);
assert.deepEqual(short.dims,[262,261,259,255,247,236,218,193,161,118,74,31,7,2,0]);
for(let i=1;i<=4;i++)for(let j=1;j<=4;j++) {
  let v=unit(m,0);const t=v.slice();
  for(let r=1;r<=4;r++) {
    for(let k=0;k<i;k++)v=apply(v,short.right[0]);
    for(let k=0;k<j;k++)v=apply(v,short.right[1]);
    add(t,v);
  }
  assert(!t.some(Boolean));
}
const {dims,right}=certify(action,basis,12);
assert.deepEqual(dims,[189,188,186,182,174,163,145,120,90,53,25,8,0]);
for (let key=1;key<4096;key++) {
  let v=one;const t=one.slice();
  for(let j=1;j<=4;j++) {
    for(let s=key;s>1;s>>=1)v=apply(v,right[s&1]);
    add(t,v);
  }
  assert(!t.some(Boolean));
}
// Simple Lie brackets in each degree, reduced modulo the next radical power.
const ranks=[];
let J=range(size).slice(1).map(i=>unit(size,i));
let brackets=[{u:apply(one,action[1]),dx:0},{u:apply(one,action[0]),dx:1}];
for(let d=1;d<=11;d++){
  const h=echelon(size);
  for(const v of J)for(const M of action.slice(0,2))h.insert(apply(v,M));
  J=h.pivots.map(i=>{const v=vector(size);axpy(v,h.rows[i],1);return v;});
  let n=h.pivots.length;
  const counts=range(d+1).map(()=>0);
  const next=[];
  for(const {u,dx} of brackets) if(h.insert(u.slice())) {
    counts[dx]++;
    for(const j of [0,1])next.push({u:add(apply(u,action[j]),apply(u,action[j+2]),4),dx:dx+1-j});
  }
  log("Degree",d,counts);
  ranks.push(h.pivots.length-n);
  brackets=next;
}
log("Lower-central ranks in graded algebra",ranks);
assert.deepEqual(ranks,[2,1,2,3,2,4,4,4,6,3,2]);
