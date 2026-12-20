import {a,h as b,basis,one,mul,pow,inv,extend,checkImages} from '../../../burnside-pentagon/collect.mjs'
import assert from 'node:assert/strict'
const images = extend(a,b)
checkImages(images)
for (let i=1;i<=34;i++)assert.deepEqual(images[i],basis(i))
const c = (y,x,i) => mul(pow(y,(i+5)%5),x,pow(y,(5-i)%5))
const show = x=>Array.from(x).map((e,i)=>e?'x'+i+(e==1?'':'^'+e):'').filter(Boolean).join(' ')||'1'
const S=[0,-3,-1,-4,-2],T=[-1,-2,-3,-4,0]
function compute(x,y,z) {
 const u = S.map(i=>c(y,z,i)),v=T.map(i=>c(y,inv(x),i))
 assert.deepEqual(mul(one,...u),one)
 assert.deepEqual(mul(one,...v),one)
 return mul(one,...u.flatMap((e,i)=>[e,v[i]]))
}
let x=b,y=c(a,b,1)
for(let i=0;i<5;i++){
 const z=c(a,b,i)
 const w=compute(x,y,z)
 if (i===2) assert.deepEqual(w,one)
 if (i===3) {
   assert.notDeepEqual(x,y)
   assert.notDeepEqual(x,z)
   assert.notDeepEqual(y,z)
   assert.equal(w.findIndex(k=>k!==0),22)
   assert.equal(w[22],1)
 }
 console.log('x=b, y=abA, z=a^'+i+' b a^(-'+i+'), alternating product',show(w))
}
console.log('x=z=b, y=a, alternating product',show(compute(b,a,b)))
