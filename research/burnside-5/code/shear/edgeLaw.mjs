// codex-8e3d, #133. Run the existing S60/S61 checks on import.
// All row operations below use the elementary abelian tail gamma_7(R).
import assert from 'node:assert/strict';
import {M,N,gen,comm,conj,mul,inv,power,w,r,normal,flag,key,tail} from './alternatingRows.mjs';

function edge(a,t) {
  const c=conj(a,t), d=conj(a,c), z=conj(a,power(d,2));
  const q=power(c,2), h=power(t,2);
  const X=mul(z,conj(a,q)),Y=mul(a,conj(z,q));
  return comm(mul(inv(Y),X),mul(inv(Y),h));
}
const row=v=>{
  assert.equal(key(v).slice(0,14),'0'.repeat(14));
  return [...v.slice(15,19)];
};
const mod=n=>((n%5)+5)%5;
const reps=Array.from({length:25},(_,i)=>mul(power(M,i%5),power(N,Math.floor(i/5))));
const forms=[w,r,edge];
for(const f of forms){
  const u=row(f(M,N)),v=row(f(N,M));
  let count=0;
  for(let i=0;i<25;i++)for(let j=0;j<25;j++){
    const a=i%5,b=Math.floor(i/5),c=j%5,d=Math.floor(j/5);
    const det=mod(a*d-b*c);
    const observed=row(f(reps[i],reps[j]));
    assert.deepEqual(observed,u.map((x,l)=>mod((a*x-b*v[l])*(det**3))));
    count++;
  }
  console.log(f.name,'rows',u.join(''),v.join(''),'substitutions',count);
}
assert.deepEqual(row(edge(M,N)),[2,1,0,0]);
assert.deepEqual(row(edge(N,M)),[0,0,0,4]);
for(const [a,b] of [[M,N],[N,M]]){
  assert.deepEqual(row(edge(a,b)),row(mul(power(w(a,b),2),power(r(a,b),2))));
}
const ordinaryPair=f=>[f(M,N),f(N,M)];
const slopes=[w,...[1,2,3,4].map(t=>(a,b)=>mul(w(a,b),power(r(a,b),t))),r];
const delta=normal([M,N]);
let lower=delta;
for(let i=1;i<9;i++)lower=normal(lower.flatMap(v=>[comm(v,M),comm(v,N)]));
assert.deepEqual(flag(lower),tail(23));
for(const [i,f] of slopes.entries()){
  const pair=ordinaryPair(f);
  const H=normal(pair),derived=normal(pair.flatMap(v=>[comm(v,M),comm(v,N)]));
  assert.equal(H.length,[17,18,18,14,18,18][i]);
  assert.equal(derived.length,H.length-2);
  const rank8=flag(derived).filter(k=>k<=22).length;
  assert.equal(rank8,[3,4,4,1,4,4][i]);
  if(i===0)assert.deepEqual(flag(H),[15,17,19,20,...tail(22)]);
  for(const g of slopes.slice(0,i)){
    assert.deepEqual(flag(normal([...pair,...ordinaryPair(g)])),tail(15));
  }
  console.log(i===5?'infinity':i,'pair rank',H.length,'bracket rank at depth 8',rank8);
}
assert.equal(normal(ordinaryPair(edge)).length,18);
const special=slopes[3];
// A few extra evaluations fill the missing directions for slope 3.
const more=[[M,power(N,2)],[power(M,2),N],[mul(M,N),M],[power(N,2),M]];
const enlarged=normal([...ordinaryPair(special),...more.map(([x,y])=>special(x,y))]);
assert.deepEqual(flag(enlarged),[16,17,...tail(19)]);

// For W we need an upper bound as well. The two conditions at degree 7
// and one extra functional cut out its 17-dimensional normal closure.
function inW(v) {
  row(v);
  return v[15]===v[16] && v[17]===mod(3*v[18]) &&
    mod(v[21]-2*v[20]+2*v[15]+2*v[17])===0;
}
for(const v of normal(ordinaryPair(w)))assert(inW(v));
const modThird=reps.flatMap(x=>[0,1,2,3,4].map(i=>mul(x,power(gen(3),i))));
let checked=0;
for(const a of modThird)for(const b of modThird){
  assert(inW(w(a,b)));
  checked++;
}
assert.equal(checked,15625);
console.log('W checks modulo gamma_9',checked);
