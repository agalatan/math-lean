// Burnside-Range/Marking.mjs
// Test in the marked finite presentation, with P and C as in the paper.
import assert from 'node:assert/strict'
import {u,v,s,mul,comm,inv,by,power,Et,Vt,basis,sift} from '../../../burnside-joint/code/Basis.mjs'
const eq=assert.deepEqual
const d=mul(u,v,inv(u),inv(v)),c=by(d,inv(u)),eta=comm(s,v)
const z=mul(inv(c),s,eta),b=by(u,z),P=by(d,z)
eq(P,by(Et,Vt))
const g=comm(comm(comm(b,P),P),P)
const C=comm(P,by(P,g))
eq(g,[])
eq(C,[])
const generators=[u,v,s],start=basis(generators)
let A=start
const log=[]
while(A.length){
  log.push(A.length)
  A=basis(A.flatMap(w=>start.map(y=>comm(w,y))))
  for(const w of A)for(const y of generators)eq(sift(comm(w,y),A),[])
}
eq(log,[31,28,25,17,9,4])
const letters=[u,v,s],T=mul(...[...'AABAACCaBcAAbcbcBCb'].map(l=>{
  const a=letters['abc'.indexOf(l.toLowerCase())]
  return l===l.toLowerCase()?a:inv(a)
}))
const J=t=>comm(Et,mul(Vt,comm(P,t)))
const p=[0,1,2,3,4],u4=p.slice(1)
const rows=[[],...u4.map(i=>power(C,i)),
 ...u4.flatMap(i=>u4.flatMap(j=>p.map(k=>mul(power(by(C,power(P,j)),i),power(C,k)))))]
eq(rows.length,85)
const target=J(T)
for(const h of rows)for(const j of p)eq(J(mul(h,T,power(inv(g),j))),target)
console.log('In R only. Lower central orders (log base five)',log)
console.log('Marked g and C trivial. All 425 finite-model values agree.')

const q=by(P,g),r=by(P,q),direct=[[]]
for(const [t,i] of [[g,0],[q,1],[r,1],[inv(r),-1]])for(const a of p){
  const k=mul(power(P,(10-i-a)%5),t,power(P,a))
  eq(k,[])
  eq(J(k),J([]))
  direct.push(k)
}
eq(direct.length,21)
console.log('In R only. All 21 residual inputs vanish.')

for(const i of [2,3])for(const a of p){
  const k=mul(power(P,(10-i-a)%5),power(r,i),power(P,a))
  eq(k,[])
  eq(J(k),J([]))
}
console.log('In R only. All 10 additional inputs vanish.')
