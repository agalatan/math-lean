// research/burnside-joint/code/AllCross.mjs
// All finite-image calculations use the supplied power-commutator table of R.
import assert from 'node:assert/strict';
import {mul,power,inv,bracket} from '../../burnside-collision/checks/Pair.mjs';
const x=[1],y=[2],conj=(a,b)=>mul(inv(b),a,b);
const u=x,v=conj(x,y),s=conj(x,power(y,2)),c=conj(u,s),d=conj(v,s);
let J;
// Compute a triangular basis for the normal closure in J of the input.
// Every inserted pivot lies in the normal closure. Conversely, closure
// under pair brackets makes ordered pivot products a subgroup, and
// closure under conjugation by J's generators makes it normal.
function normal(label,sources,n){
 const pivots=[];
 function reduce(w,insert=false){
  while(w.length){
   const i=w[0];
   if(!pivots[i]){
    if(!insert)return w;
    const a=w.filter(j=>j===i).length;
    pivots[i]=power(w,[0,1,3,2,4][a]);
    assert.equal(pivots[i][0],i);
    assert.equal(pivots[i].filter(j=>j===i).length,1);
    return w;
   }
   w=mul(w,inv(pivots[i]));
  }
  return [];
 }
 for(const v of sources)reduce(v,true);
 for(;;){
  const before=pivots.filter(Boolean);
  for(const a of before)for(const b of [...before.filter(v=>v[0]<a[0]),...J])reduce(bracket(a,b),true);
  if(before.length===pivots.filter(Boolean).length)break;
 }
 const list=pivots.filter(Boolean);
 assert.equal(list.length,n);
 for(const a of list)for(const b of [...list,...J]){
  const h=bracket(a,b);
  if(list.includes(b))assert(!h.length||h[0]>Math.max(a[0],b[0]));
  assert.deepEqual(reduce(h),[]);
 }
 for(const g of sources)assert.deepEqual(reduce(g),[]);
 console.log(label,n,list.map(v=>v[0]).join(','));
 return {list,reduce};
}
const row=g=>[0,1,2,3,4].map(i=>conj(g,power(v,i)))
const P=row(u),Q=row(s),b=bracket(y,x),q=bracket(b,x),w=bracket(conj(q,power(x,3)),inv(conj(q,power(x,2))))
J=[...P,...Q]
const comms=(A,B)=>A.flatMap(a=>B.map(b=>bracket(a,b)))
const derive=A=>A.flatMap(a=>A.filter(b=>b[0]<a[0]).map(b=>bracket(a,b)))
normal('H',J,30)
normal('P normal closure',P,26)
normal('Q normal closure',Q,26)
const {list:K,reduce:k}=normal('[P,Q]',comms(P,Q),22)
assert.deepEqual(k(w),[])
const {list:Kd,reduce:kd}=normal('K prime',derive(K),8)
assert.equal(kd(w)[0],25)
normal('K triple',comms(Kd,K),0)
const {list:K2}=normal('[K,H]',comms(K,J),18)
const {reduce:k3}=normal('[[K,H],H]',comms(K2,J),12)
assert.deepEqual(k3(w),[])
for(const t of [u,v,s]){
  const h=bracket(w,t)
  assert(h.length)
  for(const z of [u,v,s])assert.deepEqual(bracket(h,z),[])
}
console.log('w lies in [[K,H],H], outside K prime, and in the second centre of the triple in R.')
// F[i*5+j] is [U_i,S_j].
const F=comms(P,Q),base=mul(...[0,1,2,3,4].map(j=>power(F[j],j)))
const discrepancy=mul(inv(base),w)
assert.deepEqual(kd(discrepancy),[])
J=F
const raw=normal("Raw cross generators",F,14)
assert.equal(raw.reduce(w)[0],33)
J=[...F,...F.map(a=>conj(a,u))]
const shifted=normal("Raw and u-conjugated cross generators",J,18)
assert.deepEqual(shifted.reduce(w),[])
const correction=bracket(F[11],mul(power(conj(F[14],u),2),conj(F[18],s)))
assert.deepEqual(correction,discrepancy)
console.log("A single commutator corrects the four cross powers in R.")
// Joint moves. The two individual changes both fail in the finite image.
const f=conj(q,power(x,3)),g=inv(conj(q,power(x,2)))
assert.deepEqual(bracket(f,g),w)
const moves=[]
for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(i!==j){
  const r=mul(F[i],inv(F[j])),t=conj(mul(F[20+j],inv(F[20+i])),u)
  assert.deepEqual(bracket(mul(f,r),mul(g,t)),w)
  assert.notDeepEqual(bracket(mul(f,r),g),w)
  assert.notDeepEqual(bracket(f,mul(g,t)),w)
  assert.deepEqual(k(r),[]);assert.deepEqual(k(t),[])
  moves.push(r,t)
}
for(const a of moves)for(const h of moves)assert.deepEqual(bracket(a,h),[])
console.log("Twenty simultaneous changes pass. All forty single changes fail.")
