// burnside-5/tools/TwoCopies.mjs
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
const G=prod(c,D),r=prod(inverse(v),t);
const H=orbit(v,inverse(D)),H1=orbit(r,inverse(G));
const K0=closure([...H,...H1]);
const C=closure(H.flatMap(x=>H1.map(y=>comm(x,y))),K0);
assert.deepEqual(ranks(K0),[6,6,7,5,4,2]);
assert.deepEqual(ranks(C),[15,7]);
assert.equal(K0.length,30);
assert.equal(C.length,22);
for(const V of [H,H1]){
  const CV=closure(C.concat(V));
  const derived=closure(V.flatMap(x=>V.map(y=>comm(x,y))),V);
  assert.equal(CV.length,26);
  assert.equal(closure(C.concat(derived)).length,23);
}
console.log('K0 ranks',ranks(K0),'C ranks',ranks(C));
console.log('Both images modulo C have order 5^4 and derived group of order 5.');
const normalClosures=[
  closure([f[0]],K0),
  closure(orbit(f,w),K0),
  closure([f[0]],orbit(c,a))
];
assert.deepEqual(normalClosures.map(U=>U.length),[12,13,14]);
for(const U of normalClosures)assert.deepEqual(ranks(U),[U.length]);
console.log('Normal closure dimensions',normalClosures.map(U=>U.length));
const w1=[inverse(A),power(D,3),Q,P].reduce(prod);
const normRows=[...orbit(f,w),...orbit(f,w1)];
assert.equal(closure(normRows).length,7);
for(let j=0;j<5;j++)for(const [a0,b0] of [[Q,P],[P,Q]]){
  const element=prod(power(a0,j),b0);
  assert.equal(closure(normRows.concat([asB(act(f,element))])).length,8);
}
console.log('Norm orbit rank 7, rank with any of the test conjugates 8.');

// The interchange commutator and its two diagonal directions.
const commE=(v,w)=>diff(v,act(v,w))
const p=prod(P,inverse(s)), q=prod(Q,inverse(s))
assert.deepEqual(commE(p,q),f)
const F=closure([asB(p),asB(q)])
const U=closure([asB(f)],F)
assert.equal(F.length,6)
assert.equal(U.length,4)
for(const x of U)for(const y of U)assert.deepEqual(comm(x,y),zero())
const X=commE(f,p), Y=commE(f,q), Z=commE(X,p)
assert.equal(closure([f,X,Y,Z].map(asB)).length,4)
assert.deepEqual(commE(X,q),[zero(),0])
assert.deepEqual(commE(Y,p),[zero(),0])
assert.deepEqual(commE(Y,q),inverse(Z))
assert.deepEqual(commE(Z,p),[zero(),0])
assert.deepEqual(commE(Z,q),[zero(),0])
for(const [v,w] of [[p,q],[q,p]])for(let j=0;j<5;j++){
 const z=prod(power(v,j),w)
 assert.equal(closure(orbit(f,z)).length,(j===1||j===4)?2:3)
}
console.log('Derived rank 4. The two diagonal directions have orbit rank 2, the others rank 3.')
