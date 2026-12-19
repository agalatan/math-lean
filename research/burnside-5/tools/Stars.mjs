// burnside-5/tools/Stars.mjs
import assert from 'node:assert/strict';

import { rows as table } from './hww.mjs'
const rel = Array.from({length: 35}, () => Array(35));
for (const [[i, j], tail] of table) rel[i][j] = tail;
const zero = () => Array(35).fill(0);
const e = i => { const v = zero(); v[i] = 1; return v; };
const all = Array.from({length: 35}, (_, i) => i);

function append(a, i) {
  a[i] = (a[i] + 1) % 5;
  let j = i + 1;
  while (j <= 34 && (!a[j] || !rel[j][i])) ++j;
  if (j === 35) return;
  const tail = a.slice(j);
  a.fill(0, j);
  for (let k = j; k <= 34; ++k)
    for (let n = tail[k-j]; n > 0; --n) {
      append(a, k);
      if (rel[k][i]) for (const t of rel[k][i]) append(a, t);
    }
}
function mul(a, b) {
  const v = a.slice();
  for (let i = 1; i <= 34; ++i)
    for (let k = b[i]; k > 0; --k) append(v, i);
  return v;
}
const inv = a => { const v = mul(a, a); return mul(v, v); };
const comm = (a, b) => mul(inv(mul(b, a)), mul(a, b));
const conj = (a, b) => mul(inv(b), mul(a, b));
const shear = [null, mul(e(1), e(2)), e(2)];
for (let i = 3; i <= 34; ++i) {
  const [[j, k]] = table.find(([[j,k], t]) => j<i && k<i && t.length===1 && t[0]===i);
  shear[i] = comm(shear[j], shear[k]);
}
const beta = v => {
  let z=zero();
  for(let i=1;i<=34;i++) for(let j=0;j<v[i];j++) z=mul(z,shear[i]);
  return z;
};
// vw denotes v acting as a coefficient on the left of s^k.
function prod([v,k],[w,l]) {
  for(let j=0;j<(5-k)%5;j++) w=beta(w);
  return [mul(v,w),(k+l)%5];
}
const power=(v,n)=>Array.from({length:n}).reduce(x=>prod(x,v),[zero(),0]);
const inverse=([v,k])=>{
  let w=inv(v);
  for(let j=0;j<k;j++) w=beta(w);
  return [w,(5-k)%5];
};
const act=(v,w)=>prod(inverse(w),prod(v,w));
const diff=(a,b)=>prod(inverse(a),b);
const asB=([v,k])=>{assert.equal(k,0);return v;};
const a=[e(1),0], c=[e(2),0], s=[zero(),1];
const A=act(s,inverse(a)), D=act(s,power(a,2));
const t=power(c,3), P=prod(A,t), Q=prod(t,A);
const v=prod(P,inverse(D)), w=prod(inverse(D),prod(Q,P));
const u=prod(inverse(D),prod(P,Q)), f=diff(w,u);
const N=prod(P,power(act(s,a),2)), m=power(prod(act(s,a),inverse(D)),3);
assert.deepEqual(prod(N,m),prod(P,power(D,2)));
assert.deepEqual(prod(power(N,2),power(m,2)),prod(prod(P,Q),inverse(D)));
function orbit(v,w){
  return [0,1,2,3,4].map(i=>asB(act(v,power(w,i))));
}
// Insert a word using its first nonzero coordinate. Closing all row
// commutators gives a subgroup with unique ordered row expressions.
function closure(words,normalizers=[]){
  const pivots=new Map();
  function insert(v){
    for(let i=1;i<=34;i++) if(v[i]){
      if(!pivots.has(i)){
        pivots.set(i,v);
        return;
      }
      while(v[i]) v=mul(v,pivots.get(i));
    }
  }
  words.forEach(insert);
  for(;;){
    const rows=[...pivots.values()];
    for(const x of rows)for(const y of [...rows,...normalizers])insert(comm(x,y));
    if(pivots.size===rows.length)return rows;
  }
}
function ranks(gens){
  const ranks=[];
  let rows=closure(gens);
  while(rows.length){
    const next=closure(rows.flatMap(x=>gens.map(y=>comm(x,y))),gens);
    ranks.push(rows.length-next.length);
    rows=next;
  }
  return ranks;
}
for(const [name,gens,dims] of [
  ['stars',orbit(v,inverse(D)),[4,3,4,1]],
  ['interchange',orbit(f,w),[4]],
  ['doubling',orbit(m,inverse(N)),[4,4,6,1]]
]){
  const r=ranks(gens);
  console.log(name,r);
  assert.deepEqual(r,dims);
}
const orbitNorm=orbit(f,w).reverse().reduce(mul,zero());
assert.deepEqual(orbitNorm,zero());
const coords=orbit(v,inverse(D));
for(const j of [1,2,3,4]){
  assert.deepEqual(coords.map((_,i)=>coords[(j*i)%5]).reduce(mul,zero()),zero());
}
// The six exterior-square columns and their linear independence.
const V=Array.from({length:5},(_,i)=>Array.from({length:4},(_,j)=>i===4?4:Number(i===j)));
const pairs=V.slice(0,4).flatMap((a,i)=>V.slice(0,4).flatMap((b,j)=>i<j?[[i,j]]:[]));
const wedge=(i,j)=>pairs.map(([x,y])=>(V[i][x]*V[j][y]-V[i][y]*V[j][x]+20)%5);
const sum=rows=>rows.reduce((v,r)=>v.map((x,i)=>(x+r[i])%5));
const cyclic=V.map((_,i)=>wedge(i,(i+1)%5));
const rk=k=>sum(V.flatMap((a,i)=>V.flatMap((b,j)=>i<j?[wedge(k*i%5,k*j%5)]:[])));
const basisRows=cyclic.concat([rk(1)]);
for(let i=0;i<6;i++){
  const p=basisRows.findIndex((v,j)=>j>=i&&v[i]);
  assert(p>=i);
  [basisRows[i],basisRows[p]]=[basisRows[p],basisRows[i]];
  for(let j=i+1;j<6;j++)while(basisRows[j][i])basisRows[j]=sum([basisRows[j],basisRows[i]]);
}
assert.deepEqual(rk(2),sum([sum(cyclic),rk(1)]).map(x=>(3*x)%5));
const coefficients=[1,2,3,4].map(i=>[0,1,2,3,4].map(j=>{
  const seq=V.flatMap((_,k)=>V.slice(0,i).map((_,r)=>(k*(i+j)+r)%5));
  const w=sum(seq.flatMap((x,l)=>seq.slice(l+1).map(y=>wedge(x,y))));
  return 3*(5+w[0]-w[1])%5;
}));
assert.deepEqual(coefficients,[[0,4,1,0,0],[0,1,1,0,0],[0,0,0,4,4],[0,0,0,4,1]]);
console.log('Fifth-power coefficients',coefficients);
