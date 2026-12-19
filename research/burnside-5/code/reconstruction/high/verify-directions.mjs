// high/verify-directions.mjs
// Independent of the search. Only contiguous subwords of terms in the
// dual functional can contribute to a check. Empty word = multiplicative unit.
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const certs=JSON.parse(readFileSync(new URL('./certificates.json',import.meta.url)));
const cases=[[7,[0,1,3,5],2],[12,[0,1,5],4],[12,[0,2,5],4]];
const M=x=>(x%5+5)%5;
for(const [index,[n,slopes,expected]] of cases.entries()){
 const C=certs[index];
 const words=new Set(['']);
 const contexts=new Map();
 for(const [w,c] of Object.entries(C)){
   assert(!/xxxxx|yyyyy/.test(w) && /^[xy]+$/.test(w) && w.length<=n && Number.isInteger(c) && c>0 && c<5);
   for(let i=0;i<=w.length;i++)for(let j=i;j<=w.length;j++){
     const v=w.slice(i,j);
     words.add(v);
     if(v.length<5)continue;
     const key=w.slice(0,i)+'.'+w.slice(j);
     if(!contexts.has(key))contexts.set(key,[]);
     contexts.get(key).push([v,c]);
   }
 }
 // Matrices for multiplication in the monomial quotient, with no row reduction.
 const W=Array.from(words).sort((u,v)=>u.length-v.length||u.localeCompare(v));
 const id=new Map(W.map((v,i)=>[v,i]));
 const vec=()=>new Uint8Array(W.length);
 const unit=vec();unit[0]=1;
 function letter(c){const a=unit.slice();a[id.get(c)]=1;return a}
 const X=letter('x'),Y=letter('y');
 const splits=W.map(w=>Array.from({length:w.length+1},(_,i)=>[id.get(w.slice(0,i)),id.get(w.slice(i))]));
 function mul(a,b){
   const d=vec();
   for(let i=0;i<W.length;i++){
     let sum=0;
     for(const [l,r] of splits[i])sum+=a[l]*b[r];
     d[i]=sum%5;
   }
   return d;
 }
 function inverse(a){
   assert.equal(a[0],1);
   const d=unit.slice();
   for(let i=1;i<W.length;i++){
     let sum=0;
     for(const [l,r] of splits[i])if(l)sum+=a[l]*d[r];
     d[i]=M(-sum);
   }
   return d;
 }
 const comm=(a,b)=>mul(mul(inverse(a),inverse(b)),mul(a,b));
 const evalAt=(a,C)=>C.reduce((v,[w,c])=>v+a[id.get(w)]*c,0)%5;
 let target=X;
 const second=index===0?mul(inverse(X),Y):Y;
 for(let j=0;j<6;j++)target=comm(target,second);
 const value=evalAt(target,Object.entries(C));assert.equal(value,expected);
 const items=[];
 let layer=[comm(X,Y)];
 for(let d=2;d<=n-4;d++){
   for(const h of layer)items.push([d-1,h]);
   if(d<n-4)layer=layer.flatMap(h=>[comm(h,X),comm(h,Y)]);
 }
 let tests=0;
 function test(a,start,budget){
   const square=mul(a,a),fifth=mul(mul(square,square),a);
   assert.equal(fifth[0],1); fifth[0]=0;
   for(const parts of contexts.values())assert.equal(evalAt(fifth,parts),0);
   tests++;
   for(let j=start;j<items.length;j++){
     const [cost,h]=items[j];
     if(cost>budget)break;
     test(mul(a,h),j,budget-cost);
   }
 }
 for(const t of [-1,...slopes]){
   let a=t<0?unit:t===5?Y:X;
   if(t>=0&&t<5)for(let j=0;j<t;j++)a=mul(a,Y);
   test(a,0,n-5);
 }
 console.log({n,slopes,terms:Object.keys(C).length,subwords:W.length,contexts:contexts.size,tests,value});
}
