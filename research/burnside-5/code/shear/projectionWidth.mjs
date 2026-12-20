// codex-8e3d · #156. Marked finite quotient and S73 projection.
import assert from 'node:assert/strict';
import {M,N,gen,comm,conj,mul,inv,power,normal,flag,key,tail} from './alternatingRows.mjs';
const a=M, b=conj(a,N), c=conj(b,N), d=conj(c,N);
const A=comm(a,power(b,2)), g=mul(power(N,3),M), I=comm(A,g);
const H=normal([I]);
assert.deepEqual(flag(H),[6,...tail(9)]);
const residue=z=>{
  for(const x of H){
    const j=x.findIndex(t=>t!==0);
    if(z[j])z=mul(z,power(x,5-z[j]));
  }
  return key(z);
};
const targets=[];
for(const r of [1,2,3,4])for(const t of [0,-1]){
  const outs=Array.from({length:5},(_,j)=>
    mul(mul(conj(power(d,r),power(c,5-j)),power(b,(5+t*r)%5)),inv(conj(power(a,r),power(b,j)))));
  for(let j=0;j<5;j++)for(let k=j+1;k<5;k++){
    const expected=(j+k+4-t*r)%5===0;
    assert.equal(residue(outs[j])===residue(outs[k]),expected);
    if(expected)targets.push(mul(outs[k],inv(outs[j])));
  }
}
assert.equal(targets.length,16);
// In the abelian part of gamma_4 through degree 7 a factor is any
// nonzero multiple of an orbit vector. Include zero to pad a short proof.
const basis=Array.from({length:13},(_,i)=>gen(i+6));
for(const x of basis)for(const y of basis)assert(!comm(x,y).slice(1,19).some(Boolean));
function project(x){
  assert(!x.slice(1,6).some(Boolean));
  return x.slice(6,19).join('');
}
const seen=new Map([[project(I),I]]);
for(const x of seen.values())for(const h of [M,N]){
  const y=conj(x,h);
  if(!seen.has(project(y)))seen.set(project(y),y);
}
assert.equal(seen.size,3125);
const factors=new Set(['0'.repeat(13)]);
for(const s of seen.keys())for(let j=1;j<=4;j++)
  factors.add([...s].map(x=>(x*j)%5).join(''));
for(const target of targets){
  const v=Array.from(project(target),Number);
  for(const u of factors)assert(!factors.has(v.map((x,i)=>(x-u[i]+5)%5).join('')));
}
console.log('16 finite comparisons, each needs at least three powered conjugates');
