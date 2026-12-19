// high/cubic.mjs
// Run with Node.js 20+. All arithmetic in F_5. No dependencies.
import assert from "node:assert/strict";
const maxRuns=10;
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
  if (runs(w)>maxRuns || /xxx|yyy/.test(w)) return;
  words.push(w);
  generate(w+'x'); generate(w+'y');
}
generate('');
words.sort((v,w)=>runs(v)-runs(w) || v.length-w.length || (v>w)-(v<w));
const n = words.length;
assert.equal(n,4093);
const index = new Map(words.map((w,i)=>[w,i]));
const length = words.map(runs);
const weight = words.map(w=>{
  const dx = (w.match(/x/g)||[]).length;
  return 4*(dx%4)+(w.length-dx)%4;
});
// If a product exceeds the run budget it must not be used, even as a zero term.
const next = ['x','y','x','y'].map((letter,d)=>words.map(w=>{
  const z = d<2 ? w+letter : letter+w;
  if (/xxx|yyy/.test(z)) return -1;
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
// Write W^5 = U V as a product of two equal-length strings of factors. Impose U - V^{-1}.
function balanced(r,start) {
  const v = vector(n);
  for (const e of [-1,1]) {
    let a=unit(n,0);
    for(let j=0;j<5*r.length/2;++j) {
      const k=e>0 ? j%r.length : r.length-1-(j%r.length);
      const t=e>0 ? r[k] : 5-r[k];
      const b=vector(n);
      const coeff=[1,t,3*t*t%5];
      for(let i=0;i<n;++i) if(a[i]) {
        let p=i;
        for(let l=0;l<=2 && p!==-1;++l) {
          assert.notEqual(p,-2);
          b[p]=(b[p]+coeff[l]*a[i])%5;
          if(l<2)p=next[(start+k)%2][p];
        }
      }
      a=b;
    }
    add(v,a,e<0?4:1);
  }
  // Group terms according to the two degrees modulo four.
  const parts=range(16).map(()=>vector(n));
  for (let i=0;i<n;++i) parts[weight[i]][i]=v[i];
  for(let i=0;i<16;i++)relations.insert(parts[i]);
}
const used=new Set();
for(let L=4;L<=maxRuns;L++) {
  if(L===5)for(let start=0;start<2;start++)balanced([1,1],start);
  if(L===10)for (let i=1;i<=4;i++)for(let j=1;j<=4;j++)for(let start=0;start<2;start++)balanced([1,1,i,j],start);
  let rank;
  do {
    rank=relations.pivots.length;
    for(let i=0;i<n && length[i]<L;i++) if(relations.rows[i] && !used.has(i)) {
      used.add(i);
      for(let d=0;d<4;++d) {
        const {v,last}=multiply(relations.rows[i],d);
        if(last>=0){
          relations.insert(v,last);
        }
      }
    }
  } while(rank!==relations.pivots.length);
}
const gaps=range(maxRuns+1).map(r=>words.filter((_,i)=>length[i]===r && !relations.rows[i]).length);
log("Nonpivots by number of runs",gaps);
assert.deepEqual(gaps,[1,4,8,16,26,24,20,8,3,0,366]);
const list=range(n).filter(i=>length[i]<9 && !relations.rows[i]);
const m=list.length; assert.equal(m,110);
const pos=new Map(list.map((v,i)=>[v,i]));
const ops=range(2).map(d=>list.map(i=>{
  const a=relations.reduce(multiply([i,1],d).v);
  const b=vector(m);
  for (let j=0;j<n;j++)if(a[j]) {assert(pos.has(j));b[pos.get(j)]=a[j];}
  a.fill(0);
  return sparse(b);
}));
function apply(v,M) {
  const b=vector(M.length);
  for (let i=0;i<M.length;i++) if(v[i])axpy(b,M[i],v[i]);
  for(let i=0;i<b.length;i++)b[i]%=5;
  return b;
}

// Each increase in degree is right multiplication by one letter.
let current=range(m).map(i=>unit(m,i));
const dims=[m];
for(let k=1;k<=11;k++) {
  const h=echelon(m);
  for(const v of current) for(const M of ops) h.insert(apply(v,M));
  current=h.pivots.map(i=>{const v=vector(m);axpy(v,h.rows[i],1);return v;});
  dims.push(current.length);
}
log("Spanning dimensions",dims);
assert.deepEqual(dims,[110,109,107,103,97,87,75,58,40,20,6,0]);
