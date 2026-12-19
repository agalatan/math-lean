// Burnside-Membership/OrbitTest.mjs
import {mul,power,inv,bracket} from './Pair.mjs'
import assert from 'node:assert/strict'
const x=[1],y=[2],by=(a,h)=>mul(inv(h),a,h)
const p=bracket(y,x),b=bracket(p,y),q=bracket(p,x)
const X=by(q,mul(power(x,3),inv(b))),Y=inv(by(q,mul(power(x,2),inv(b))))
const T=bracket(X,Y)
assert(T.length);assert.deepEqual(bracket(X,T),[]);assert.deepEqual(bracket(Y,T),[])
const u=x,v=by(x,y)
const at=(g,j)=>g.filter(i=>i===j).length
const piv=[]
function insert(w){
 while(w.length){
  const j=w[0]
  if(!piv[j]){piv[j]=power(w,[0,1,3,2,4][at(w,j)]);return}
  w=mul(w,power(piv[j],5-at(w,j)))
 }
}
insert(u);insert(v)
for(;;){
 const A=piv.filter(Boolean)
 for(const a of A)for(const d of A)if(a[0]>d[0])insert(bracket(a,d))
 if(piv.filter(Boolean).length===A.length)break
}
const basis=piv.filter(Boolean)
assert.equal(basis.length,14)
function test(g,k){
 const t=mul(g,power(T,k));let H=basis.slice(),current=g,h=[]
 for(let j=1;j<=34;j++){
   const del=(at(t,j)-at(current,j)+5)%5
   const ds=H.map(a=>(at(by(current,a),j)-at(current,j)+5)%5)
   const z=ds.findLastIndex(i=>i!==0)
   if(z===-1){if(del)return -j;continue}
   const r=power(H[z],[0,1,3,2,4][ds[z]])
   const adj=power(r,del)
   h=mul(h,adj);current=by(current,adj)
   H=H.map((a,i)=>ds[i]?mul(a,power(r,5-ds[i])):a).filter((a,i)=>i!==z)
 }
 assert.deepEqual(by(g,h),t)
 return h
}
let n=0
for(const [i,j] of [[0,1],...[0,1,2,3,4].map(a=>[1,a])]){
 const base=mul(power(X,i),power(Y,j))
 const row=[]
 for(let a=0;a<5;a++){
   const g=mul(base,power(T,a))
   const r=[1,2,3,4].map(k=>test(g,k))
   assert.deepEqual(r,Array(4).fill(i===1&&j===1?-29:-32))
   n+=r.filter(v=>typeof v!=='number').length
   row.push(r)
 }
 console.log(i,j,JSON.stringify(row).slice(0,320))
}
console.log('successes',n)
assert.equal(n,0)
console.log('All 120 nonzero central shifts excluded.')
