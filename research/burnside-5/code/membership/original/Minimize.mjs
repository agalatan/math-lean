// Burnside-Membership/Minimize.mjs
import assert from "node:assert/strict"
import {coord,vs,sift,ideals,target,zero,lead,plus,pairing} from './Sift.mjs'
import {inv,reduce,conj,B,x,y,p,q,b,c,d,w,T,rhs,val} from './target.mjs'
import {roots,coords} from './Central.mjs'
let best=[999],count=0,bestSup=[999]
const weight=a=>a.reduce((s,n)=>s+Math.min(n,5-n),0)
function f(r,a){
 if(r<ideals.length){
   for(let i=0;i<5;i++){f(r+1,a);a=plus(a,ideals[r])}
 }else{
   const n=weight(a), sup=a.filter(Boolean).length
   if(n<best[0]){best=[n,a.join('')];count=0}
   if(sup<bestSup[0])bestSup=[sup,a.join('')]
   if(n===best[0])count++
 }
}
f(0,target)
console.log({best,count,bestSup})
assert.deepEqual([best[0],count,bestSup[0]],[24,3,17])
const Y=conj(x,y),Z=conj(x,'yy')
const ev=s=>reduce([...s].map(i=>({x,p,a:x,b:Y,X:'X',P:inv(p),A:'X',B:inv(Y)})[i]).join(''))
const candidates=[rhs,ev('bbaababABBAABBaaBaBAbbAA'),ev('aaBaBAbbAAbbaababABBAABB'),ev('pxPxxppxppXXpXPPxpXXp')]
for(const g of candidates){
 const u=reduce(T+inv(g)),a=[...coords(u)].map(Number)
 console.log('trial',u.length,a.join(''),weight(a))
}
for(const g of [x,Y,Z,p,b,conj(x,'yyy'),conj(x,'yyyy')]){
 const [a,v]=val(B(w,g))
 console.log(g,a,v,weight([...v].map(Number)))
}
console.log('ideals')
for(const a of ideals)console.log(a.join(''))
