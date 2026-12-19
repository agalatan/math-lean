// Burnside-Membership/Extraspecial.mjs
// All finite-image calculations use the supplied power-commutator table of R.
import assert from 'node:assert/strict';
const {mul,power,inv,bracket}=await import(process.argv[2]||'./Pair.mjs');
const x=[1],y=[2],conj=(a,b)=>mul(inv(b),a,b);
const u=x,v=conj(x,y),s=conj(x,power(y,2)),c=conj(u,s),d=conj(v,s);
const J=[u,v,c,d];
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
 return reduce;
}
const A=[u,v],C=[c,d];
normal('J',J,28);
normal('Normal closure of A',A,26);
normal('Normal closure of C',C,26);
const modCross=normal('Cross commutators',A.flatMap(a=>C.map(b=>bracket(a,b))),23);
assert.notDeepEqual(modCross(bracket(u,v)),[]);
assert.deepEqual(modCross(mul(bracket(u,v),bracket(c,d))),[]);
const modDer=normal('Normal closure of derived A',[bracket(u,v)],17);
assert.equal(modDer(bracket(c,d))[0],12);
console.log('Verified relative to R.');
