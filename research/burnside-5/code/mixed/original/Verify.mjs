// Burnside-Mixed/Verify.mjs
import {mul,power,inv,bracket} from './Pair.mjs';
import assert from 'node:assert/strict';
const x=[1],y=[2],p=bracket(y,x),q=bracket(p,x),conj=(a,b)=>mul(inv(b),a,b);
const c=conj(q,power(x,2)),d=conj(c,x);
function word(s,a,b){return mul(...[...s].map(i=>power(i<5?a:b,i%5)))}
const wp=word('27163849',p,conj(p,x)),wq=word('9164',c,d),g=conj(p,y);
for (const [w,z] of [[wp,p],[wq,q]]) {
 for(let j=0;j<5;j++)assert.deepEqual(bracket(w,conj(conj(z,power(x,j)),y)),[]);
 console.log({w});
}
console.log({bracket:bracket(wq,g),test:conj(wq,inv(g))});
const pivots=[];
function place(w,insert){
 while(w.length){
   const i=w[0];
   if(!pivots[i]){
     if(!insert)return false;
     const a=w.filter(j=>j===i).length;
     pivots[i]=power(w,[0,1,3,2,4][a]);
     return true;
   }
   w=mul(w,inv(pivots[i]));
 }
 return true;
}
place(x,true);place(p,true);
for(;;){
 const before=pivots.filter(Boolean);
 for(const a of before)for(const b of before)if(a[0]>b[0])place(bracket(a,b),true);
 if(before.length===pivots.filter(Boolean).length)break;
}
console.log({pivots:pivots.filter(Boolean).map(a=>a[0])});
assert(place(conj(wq,inv(g)),false));
console.log('Verified in R.');
