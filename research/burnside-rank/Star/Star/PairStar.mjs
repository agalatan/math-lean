import {resolve} from "node:path"
import {pathToFileURL} from "node:url"
import assert from "node:assert/strict"
const {v,closure,bracket,zero,product,mul,inv,power}=await import(pathToFileURL(resolve(process.argv[2],"research/burnside-star/code/Hww.mjs")))
const [z,p,q,r,s]=v
const a=mul(z,p),b=r,f=mul(power(a,2),z),g=product([power(a,-2),q,power(b,3)])
const marks={a,b,f,g,A:inv(a),B:inv(b),F:inv(f),G:inv(g)}
const val=w=>product([...w].map(c=>marks[c]))
const rho=w=>[...w].map(c=>({a:"A",A:"a",b:"B",B:"b"}[c]??c)).join("")
const inverse=w=>[...w].reverse().map(c=>c===c.toLowerCase()?c.toUpperCase():c.toLowerCase()).join("")
const logrank=ws=>closure(ws.map(val)).length
const plus="FGfg",mc="Fbf",mn="Gag"
const conj=(u,h)=>product([inv(h),u,h])
const midpoint=(u,v)=>mul(power(mul(u,inv(v)),2),u)
const m=mul(p,z)
assert.deepEqual(m,conj(a,z))
const C=closure([a,m])
const comm=bracket(a,m)
assert.notDeepEqual(comm,zero())
assert.deepEqual(bracket(comm,a),zero())
assert.deepEqual(bracket(comm,m),zero())
assert.equal(C.length,3)
function pair(u,v){
 const h=mul(u,v),r=mul(inv(u),inv(v))
 return [midpoint(h,r),mul(inv(h),r)]
}
const [f1,d1]=pair(a,m),i=mul(inv(conj(f1,inv(d1))),conj(f1,d1))
const h0=mul(a,m)
assert.deepEqual(f1,mul(h0,power(d1,3)))
assert.notDeepEqual(f1,mul(h0,power(d1,2)))
assert.deepEqual(f1,midpoint(mul(inv(a),inv(m)),h0))
const [f2,d2]=pair(i,d1)
assert.deepEqual(f2,mul(mul(i,d1),power(d2,3)))
assert.deepEqual(i,zero())
assert.deepEqual(f2,zero())
assert.deepEqual(d2,power(d1,-2))
const pivot=w=>w.findIndex(Boolean)
console.log("log |<a,m>|",C.length,"pivots a,m,[a,m]",[a,m,comm].map(pivot).join(","))
console.log("pivots f1,d1,i,f2,d2",[f1,d1,i,f2,d2].map(pivot).join(","))
const {a:x,b:y}=await import(pathToFileURL(resolve(process.argv[2],"research/burnside-star/code/Hww.mjs")))
const c=conj(y,x),d=conj(y,power(x,2)),e=conj(y,power(x,3))
const Q=inv(product([y,d,y,e]))
assert.deepEqual(Q,conj(z,inv(c)))
assert.deepEqual(conj(Q,inv(e)),conj(p,inv(c)))
console.log("conjugated first two marks agree")
const k=mul(inv(e),d)
for(let j=0;j<5;j++){
 const h=mul(power(k,j),power(d,-j))
 assert.deepEqual(conj(v[j],inv(c)),conj(Q,h))
}
console.log("all five transported marks agree")
for(const delta of [1,2]){
 const logs=[]
 for(let j=0;j<5;j++){
  const w=v[(j+delta)%5],x=mul(v[j],w),y=mul(w,v[j])
  const h=bracket(x,y)
  assert.deepEqual(bracket(h,y),zero())
  logs.push(closure([x,y]).length)
 }
 assert.deepEqual(logs,[3,3,3,3,3])
 console.log("stride",delta,"all five tests vanish, pair log orders",logs.join(","))
}
let engel=a
const pivots=[]
for(let j=0;j<4;j++){
 engel=bracket(engel,b)
 pivots.push(pivot(engel))
}
assert.deepEqual(engel,zero())
assert.deepEqual(pivots,[14,22,28,-1])
console.log("successive Engel pivots for a,b",pivots.join(","))
