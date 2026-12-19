// Burnside-Grid/Fibers.mjs
// Use the shared Joint basis. The cubic ranks are checked by TripleSeven.mjs.
import assert from 'node:assert/strict'
import {u,v,s,Et,Vt,by,basis,sift,at,comm,mul,inv,y} from '../../../burnside-joint/code/Basis.mjs'
const eq=(a,b)=>assert.deepEqual(a,b)
const tr=[u,v,s], P=by(Et,Vt)
const full=basis(tr)
let series=full, sizes=[], layers=[]
while(series.length){
  sizes.push(series.length)
  layers.push(series)
  const next=basis(series.flatMap(a=>full.map(b=>comm(a,b))))
  for(const a of next)for(const b of tr)eq(sift(comm(a,b),next),[])
  series=next
}
eq(sizes,[31,28,25,17,9,4])
const fifth=[19,23,24,25,29,30,32,33,34], sixth=[23,29,32,34]
for(const a of layers[4])assert(a.every(j=>fifth.includes(j)))
for(const a of layers[5])assert(a.every(j=>sixth.includes(j)))
for(const i of fifth)for(const j of fifth)eq(comm([i],[j]),[])
const col=(g,I)=>I.map(j=>at(comm(P,comm(P,g)),j))
const first=tr.map(g=>col(g,[19,24,33]))
const second=[comm(u,v),comm(u,s),comm(v,s)].map(g=>col(g,[29,32,34]))
eq(first,[[3,1,0],[2,3,0],[1,0,3]])
eq(second,[[0,0,0],[2,0,0],[2,3,3]])
console.log('First and second layer columns',first,second)
// In the identification of the cubic layer with End(V)/scalars,
// send a wedge b, a wedge c, b wedge c to c*, -b*, a*.
const M=[[0,1,-1],[-1,-2,-2],[-2,-1,1]]
const det=([[a,b,c],[d,e,f],[g,h,i]])=>a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
eq([0,1,2,3,4].map(t=>(det(M.map((r,j)=>r.map((v,k)=>v-t*(j===k))))+500)%5),[3,1,1,2,3])
console.log('No singular representative in the cubic class.')

// No two different elements in the corrected plane are ambient-conjugate.
const T=mul(...[...'AABAACCaBcAAbcbcBCb'].map(c=>{
  const a=tr['abc'.indexOf(c.toLowerCase())]
  return c===c.toLowerCase()?a:inv(a)
}))
const N3=layers[2], N4=layers[3], H0=[u,v,s,[8],[14]]
for(const N of [N3,N4])for(const w of N)for(const z of [u,y])
  eq(sift(comm(w,z),N),[])
eq(basis(H0).length,33)
eq(basis([...H0,y]).length,34)
eq(sift(P,N3),[4])
eq(sift(comm(P,y),N3),[7,10,14])
eq(sift(T,N3),[])
for(const z of H0)for(const w of N3)eq(sift(comm(w,z),N4),[])
const delta=H0.map(z=>comm(P,z))
for(const w of delta)eq(sift(w,N3),[])
const D=basis([...N4,...delta])
eq(D.length,21)
eq(sift(T,D),[13,13,13,13,18,18,18,18,28,28,28])
console.log('Ambient conjugacy obstruction verified.')
