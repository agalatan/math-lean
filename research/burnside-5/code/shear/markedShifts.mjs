// codex-8e3d, #141. Finite comparison for the marked problem only.
// The HWW collector also runs its existing S60 checks when imported.
import assert from 'node:assert/strict';
import {M,N,comm,conj,mul,inv,power,key} from './alternatingRows.mjs';
function edge(a,t) {
  const c=conj(a,t), d=conj(a,c), z=conj(a,power(d,2));
  const q=power(c,2), h=power(t,2);
  const X=mul(z,conj(a,q)),Y=mul(a,conj(z,q));
  return comm(mul(inv(Y),X),mul(inv(Y),h));
}
const a=M,t=conj(a,N),c=conj(a,t);
const I=comm(comm(a,power(conj(a,c),2)),mul(power(c,3),a));
const S=comm(comm(a,conj(a,c)),mul(power(a,2),c));
console.log('I(a,c)',key(I),'S(a,c)',key(S));
for(const w of [I,S])assert.notEqual(key(w),'0'.repeat(34));
for(let i=0;i<5;i++)
  assert.equal(key(edge(a,mul(power(a,i),t))),'0'.repeat(34));
console.log('All five marked outer edges vanish in R');
