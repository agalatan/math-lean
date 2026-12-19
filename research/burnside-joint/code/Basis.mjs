// research/burnside-joint/code/Basis.mjs
import {mul,power,inv,bracket as comm,q,y} from '../../burnside-collision/checks/Pair.mjs'
import assert from 'node:assert/strict'
const by=(a,h)=>mul(inv(h),a,h)
const u=[1],v=by(u,y),s=by(v,y),C=by(u,s),D=by(v,s)
const h=mul(inv(D),v),E=mul(C,D,inv(C),inv(D)),V=mul(D,by(inv(D),power(C,3))),F=mul(E,E,V),W=comm(E,V)
const Et=by(E,h),Ft=by(F,h),Vt=by(V,h)
assert.deepEqual(comm(E,F),W); assert.deepEqual(comm(Et,Ft),W)
const at=(g,j)=>g.filter(i=>i===j).length
const vec=g=>Array.from({length:34},(_,i)=>at(g,i+1)).join('')
const norm=g=>power(g,[0,1,3,2,4][at(g,g[0])])
function basis(G){
 const piv=[]
 function insert(w){
  while(w.length){
   const j=w[0]
   if(!piv[j]){piv[j]=norm(w);return}
   w=mul(w,power(piv[j],5-at(w,j)))
  }
 }
 for(const g of G)insert(g)
 for(;;){
   const A=piv.filter(Boolean)
   for(const a of A)for(const d of A)if(a[0]>d[0])insert(comm(a,d))
   if(piv.filter(Boolean).length===A.length)break
 }
 return piv.filter(Boolean)
}
const sift=(g,G)=>{for(const t of G)if(at(g,t[0]))g=mul(g,power(t,5-at(g,t[0])));return g}
function centralize(G,g,upto=34){
 let H=G
 for(let j=1;j<=upto;j++){
   const ds=H.map(a=>(at(by(g,a),j)-at(g,j)+5)%5)
   const z=ds.findLastIndex(i=>i!==0)
   if(z===-1)continue
   const r=power(H[z],[0,1,3,2,4][ds[z]])
   H=H.map((a,i)=>ds[i]?mul(a,power(r,5-ds[i])):a).filter((a,i)=>i!==z)
 }
 return H
}
const all=Array.from({length:34},(_,i)=>[i+1])
const show=w=>[...new Set(w)].map(i=>i+(at(w,i)>1?'^'+at(w,i):'')).join(' ')
export {mul,power,inv,comm,q,y,by,u,v,s,C,D,h,E,V,F,W,Et,Vt,Ft,at,vec,norm,basis,sift,centralize,all,show}
