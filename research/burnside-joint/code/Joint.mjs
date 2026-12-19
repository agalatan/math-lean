// research/burnside-joint/code/Joint.mjs
// The shared collector and marked presentation live in burnside-collision/checks.
import {mul,power,inv,bracket} from '../../burnside-collision/checks/Pair.mjs';
import assert from 'node:assert/strict';
const conj=(a,t)=>mul(inv(t),a,t),x=[1],y=[2],p=bracket(y,x),q=bracket(p,x);
const v=conj(x,y),s=conj(v,y),C=conj(x,s),D=conj(v,s),e=mul(inv(D),v),h=conj(e,inv(s));
const qi=i=>conj(q,power(x,i)),c=qi(2),d=qi(3),w=mul(inv(d),c,d,inv(c));
const E=conj(d,s),V=mul(inv(E),inv(conj(c,s))),r=mul(inv(c),d),a=bracket(r,x);
assert.deepEqual(h,inv(conj(qi(4),y)));
assert.deepEqual(conj(a,s),bracket(mul(E,V,E),C));
assert.deepEqual(conj(bracket(E,V),e),bracket(E,V));
assert.deepEqual(bracket(a,h),[23,23,23,29,29,29,32,34,34,34,34]);
for(let i=0;i<5;i++){
  const hi=inv(conj(qi(i),y));
  assert.deepEqual(conj(a,hi),conj(a,h));
  assert.deepEqual(conj(w,hi),w);
}
// Membership by a positive construction, without assuming subgroup closure.
function basis(gens){
  const piv=[];
  function reduce(w,add=false){
    while(w.length){
      const i=w[0];
      if(!piv[i]){
        if(!add)return false;
        const n=w.filter(j=>j===i).length;
        piv[i]=power(w,[0,1,3,2,4][n]);return true;
      }
      w=mul(w,inv(piv[i]));
    }
    return true;
  }
  for(const g of gens)reduce(g,true);
  for(;;){
    const old=piv.filter(Boolean);
    for(const a of old)for(const b of old)if(a[0]>b[0])reduce(bracket(a,b),true);
    if(old.length===piv.filter(Boolean).length)break;
  }
  return {reduce,piv:piv.filter(Boolean)};
}
const A=basis([x,p]);
assert(A.reduce(conj(a,h)));
console.log('A pivots',A.piv.map(z=>z[0]),'transport defect',bracket(a,h));
// Both difference subgroups are elementary abelian in this image.
for(let side=0;side<2;side++){
  const z=side?r:mul(d,inv(c));
  const rows=Array.from({length:5},(_,i)=>conj(z,power(x,i)));
  for(const u of rows)for(const v of rows)assert.deepEqual(bracket(u,v),[]);
  const H=basis(rows);
  assert.deepEqual(H.piv.map(t=>t[0]),[6,11,23]);
  assert(!H.reduce(w));
  console.log('difference row',side,'pivots',H.piv.map(t=>t[0]),'excludes w');
}
// Final closure check. All pair commutators reduce using later pivots.
for(const a of A.piv)for(const b of A.piv)if(a[0]>b[0]){
  const z=bracket(a,b);
  assert(!z.length||z[0]>a[0]);assert(A.reduce(z));
}
for(let i=0;i<5;i++)for(let j=0;j<5;j++){
 const z=mul(power(c,i),power(d,j));
 assert.equal(A.reduce(conj(z,h)),i===0&&j===0);
}
console.log('Only the zero exponent pair enters A after transport.');
