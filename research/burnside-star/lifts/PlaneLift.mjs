// research/burnside-star/lifts/PlaneLift.mjs
// Run node PlaneLift.mjs from this directory.
// Uses Burnside-Period, section Two index-five subgroups and the automorphisms
// of the plane group, for the weight-four basis and identification with gr_4.
import assert from 'node:assert/strict'
import { mod,times,mul,inv,power,a,b } from '../code/Hww.mjs'
const I=[0,1,2], E=I.map(i=>I.map(j=>Number(i===j)))
// Represent g s^r by (r, (s^j g s^-j)_{j in F_5}).
const mulExt=([r,x],[q,y])=>[mod(r+q),times(5,j=>mul(x[j],y[mod(j+r)]))]
const invExt=([r,x])=>[mod(-r),times(5,j=>inv(x[mod(j-r)]))]
const comm=(x,y)=>mulExt(invExt(mulExt(y,x)),mulExt(x,y))
const u=i=>[1,times(5,j=>mul(power(mul(a,power(b,-j)),-i),power(mul(a,power(b,-j-1)),i)))]
const p=[u(2),u(4),[0,times(5,()=>b)]]
const weight4=[14,17,18,20,21,24,25,29]
const T=I.map(i=>I.map(j=>I.map(k=>I.map(l=>{
  const [r,t]=comm(comm(comm(p[i],p[j]),p[k]),p[l])
  assert.equal(r,0)
  return weight4.map(n=>t[0][n])
}))))
const linear=(c,V)=>V[0].map((_,j)=>mod(V.reduce((s,v,i)=>s+c[i]*v[j],0)))
const t=(v,w,x,y)=>linear(v,I.map(i=>linear(w,I.map(j=>linear(x,I.map(k=>linear(y,T[i][j][k])))))))
function rank(rows){
  const piv=new Map()
  for(let row of rows){
    for(let i=0;i<row.length;i++) if(row[i]){
      if(!piv.has(i)){
        piv.set(i,row.map(x=>mod(x*row[i]**3)))
        break
      }
      row=row.map((x,j)=>mod(x-row[i]*piv.get(i)[j]))
    }
  }
  return piv.size
}
const lines=times(125,h=>I.map(j=>Math.floor(h/5**j)%5)).filter(v=>v.find(Boolean)===1)
assert.equal(lines.length,31)
const exceptions=[]
for(const u of lines){
  const rows=E.flatMap(w=>E.flatMap(x=>E.map(y=>t(u,w,x,y))))
  assert.equal(rank(rows),8)
  const pivot=u.findIndex(Boolean)
  const W=I.filter(j=>pivot!==j).map(j=>linear([1,-u[j]],[E[j],E[pivot]]))
  const r=rank(W.flatMap(x=>W.map(y=>t(...W,x,y))))
  if(r!==3){assert.equal(r,2);exceptions.push(u.join(''))}
}
assert.deepEqual(exceptions.sort(),['141','142'])
const psi=v=>linear(v,[[1,0,1],[0,1,-1],[-1,1,-1]])
const P=[[1,0,0],[0,1,3]]
let W=P
for(let n=1;n<=4;n++){
  W=W.map(psi)
  assert.equal(rank([...P,...W]),n===4?2:3)
}
console.log('All 31 points give rank 8. The 31 planes give rank 3 except 141 and 142 of rank 2. P has projective orbit length 4.')
