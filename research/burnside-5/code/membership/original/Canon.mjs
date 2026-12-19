// Burnside-Membership/Canon.mjs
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
function canonical(g){
 let H=basis.slice(),current=g,h=[]
 for(let j=1;j<=34;j++){
   const del=(5-at(current,j))%5
   const ds=H.map(a=>(at(by(current,a),j)-at(current,j)+5)%5)
   const z=ds.findLastIndex(i=>i!==0)
   if(z===-1)continue
   const r=power(H[z],[0,1,3,2,4][ds[z]])
   const adj=power(r,del)
   h=mul(h,adj);current=by(current,adj)
   const prev=H
   H=H.map((a,i)=>ds[i]?mul(a,power(r,5-ds[i])):a).filter((a,i)=>i!==z)
   assert.deepEqual(H.map(a=>a[0]),prev.filter((a,i)=>i!==z).map(a=>a[0]))
   assert.equal(at(current,j),0)
 }
 assert.deepEqual(by(g,h),current)
 return current
}
let bins=new Map(),cnt=0
for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){
 const g=mul(power(X,i),power(Y,j),power(T,k))
 const key=canonical(g).join(',')
 if(!bins.has(key))bins.set(key,[])
 bins.get(key).push([i,j,k].join(''))
}
console.log('distinct orbits',bins.size)
for(const v of bins.values())if(v.length>1)console.log(v)
assert.equal(bins.size,125)
const intersection=[]
for(let i=0;i<5;i++)for(let j=0;j<5;j++)for(let k=0;k<5;k++){
 let g=mul(power(X,i),power(Y,j),power(T,k))
 for(const h of basis)g=mul(g,power(h,(5-at(g,h[0]))%5))
 if(!g.length)intersection.push([i,j,k].join(''))
}
console.log('Intersection with A',intersection)
assert.deepEqual(intersection,['000','001','002','003','004'])
