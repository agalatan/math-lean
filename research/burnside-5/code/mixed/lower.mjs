// codex-8e3d, #70. Lower central series in the marked finite quotient.
// The input table and positive collector are shared with the other tests.
import assert from 'node:assert/strict'
import {mul,power,inv,bracket} from '../../../burnside-collision/checks/Pair.mjs'
let x=[1],y=[2],p=bracket(y,x),q=bracket(p,x),b=bracket(p,y)
const conj=(u,h)=>mul(inv(h),u,h)
const generators=[y,b,...[2,3,4].map(i=>conj(q,power(x,i)))]
function basis(rows) {
 const table=[]
 function insert(w){
  while(w.length){
   const i=w[0]
   if(!table[i]){
    table[i]=power(w,[0,1,3,2,4][w.filter(j=>j===i).length])
    return true
   }
   w=mul(w,inv(table[i]))
  }
  return false
 }
 for(const v of rows)insert(v)
 let t
 do {
  t=table.filter(Boolean)
  for(const a of t)for(const d of t)if(a[0]>d[0])insert(bracket(a,d))
 }while(table.filter(Boolean).length>t.length)
 return t
}
const U=basis(generators)
function contains(rows,g){
  let h=g
  for(const a of rows)for(let k=0;k<4 && h[0]===a[0];k++)h=mul(h,inv(a))
  return !h.length
}
let H=U
const logOrders=[]
for(let k=1;H.length;k++){
  assert(k<=6)
  logOrders.push(H.length)
  console.log(k,H.length,H.map(v=>v[0]).join())
  const next=basis(H.flatMap(h=>U.map(u=>bracket(h,u))))
  // Normality makes generator brackets sufficient.
  for(const v of next){
    assert(contains(H,v))
    for(const a of U)assert(contains(next,conj(v,a)))
  }
  H=next
}
assert.deepEqual(logOrders,[32,27,22,15,7,3])
assert.equal(U.length-logOrders[5],29)
