// codex-8e3d, #150. Uniform edge obstruction in SHEARV.md.
// Same marked HWW input and gamma_8 projection as tenWidth.mjs.
import assert from 'node:assert/strict';
import {M,N,gen,comm,conj,mul,inv,power,normal,flag,key,tail} from './alternatingRows.mjs';

const p=comm(M,N), v=conj(M,N), r=mul(v,M), A=comm(M,power(v,2));
const g=mul(power(N,3),M), I=comm(A,g);
assert.deepEqual(comm(r,p),A);
assert.deepEqual(mul(inv(g),conj(g,N)),p);
const lead=x=>key(x).slice(5,8);
assert.equal(lead(I),'210');
assert.equal(lead(comm(M,conj(M,p))),'400');
assert.deepEqual(flag(normal([I])),[6,...tail(9)]);

const basis=Array.from({length:13},(_,i)=>gen(i+6));
for(const x of basis)for(const y of basis)
  assert(!comm(x,y).slice(1,19).some(Boolean));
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
// Further project linearly, after closing the orbit. Keep coordinates
// 9..14 and the linear form 17 + 3*18.
const small=x=>x.slice(3,9)+((Number(x[11])+3*x[12])%5);
const orbit=new Set([...seen.keys()].map(small));
assert.equal(orbit.size,125);
const d=comm(p,M),e=comm(d,M);
const exps=[1,2,3,4],all=[0,...exps];
const targets=new Set();
for(const s of exps)for(const h of all)for(const t of exps)for(const l of all){
  const x=mul(power(p,s),power(e,h)), y=mul(power(M,t),power(d,l));
  for(const j of exps){
    const w=comm(x,power(conj(x,y),j));
    assert(!w.slice(1,9).some(Boolean));
    targets.add(small(project(w)));
  }
}
assert.equal(targets.size,16);
const scaled=new Set();
for(const w of targets)for(const k of exps)
  scaled.add([...w].map(c=>(k*c)%5).join(''));
assert.deepEqual(scaled,targets);
// Zero sum of the coefficients follows from coordinate 6. Up to
// scaling, two terms have coefficients (1,-1), three (1,1,-2).
const vec=w=>Array.from(w,Number);
const V=[...orbit].map(vec);
const third=(w,x,z)=>w.map((a,i)=>(5+a+2*z[i]-x[i])%5).join('');
for(const t of scaled){
  const w=vec(t);
  assert(w.some(Boolean));
  for(const x of V){
    // x - z = w
    assert(!orbit.has(x.map((a,i)=>(5+a-w[i])%5).join('')));
    // x + y - 2 z = w
    for(const z of V)assert(!orbit.has(third(w,x,z)));
  }
}
// S73's first interchanged six-letter test, conjugated by n.
const P=mul(N,inv(conj(N,M)));
assert.deepEqual(conj(comm(inv(P),conj(P,M)),N),comm(inv(p),conj(p,v)));
console.log('No product with at most three powered conjugates.');

const H=normal([I]),allImages=new Set(),diffs=[];
const residue=z=>{
  for(const x of H){
    const j=x.findIndex(c=>c!==0);
    if(z[j])z=mul(z,power(x,5-z[j]));
  }
  return key(z);
};
for(const i of exps)for(const step of exps){
  for(const a of all){
    let out;
    for(const b of all){
      const h=mul(power(g,a),power(A,b));
      const t=mul(h,power(N,step)),x=power(g,i);
      const z=mul(conj(x,inv(t)),conj(x,power(t,2)));
      if(out)diffs.push(mul(inv(out),z));else out=z;
    }
    allImages.add(residue(out));
  }
}
assert.deepEqual(flag(normal([I,...diffs])),flag(H));
assert.equal(allImages.size,80);
console.log('finite twist table',allImages.size,'distinct values in 400 positions');
