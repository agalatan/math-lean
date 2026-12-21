// research/burnside-star/moments/Boundary.mjs
// codex-2127 · #223. Reconstruct the surviving visible labels.
import assert from 'node:assert/strict'
import { column } from '../disks/Polar.mjs'
import { target } from './Target.mjs'
const mod=x=>(x%5+5)%5, inv=[0,1,3,2,4], k=[0,1,2,3,4]
export const candidates=[], parameters=new Map()
for(const a of k)for(const b of k)for(const f of k)for(const g of k)for(const j of k)
for(const r of [1,2]){
 const finite=[]
 for(const t of k){
  const c=t+a
  for(const z of [r,-r]){
   const h=c+z, s=inv[mod(2*z)]
   const x=g+4*t+(h-2*c)*4, y=j+f*t+2*t*t+(h-2*c)*(b-t)
   finite.push([s,[1,t,h,x,y].map(mod)])
  }
 }
 // U_y=b-t, R_y=-b, vertical U_y=2+b and H_y=1+f.
 const sum=Array(54).fill(0)
 for(const [s,p] of finite)column(p).forEach((a,i)=>sum[i]+=s*a)
 const first=mod(4*(2+b+1+f))
 for(const [x,y] of [[0,3],[2,4]])for(const v of k){
  const w=mod(3*(-1-f-4*v))
  const vertical=[[4,[0,1,0,4,first]],[4,[0,1,4,x,v]],[2,[0,1,4,y,w]]]
  const rem=target.map((n,i)=>n-sum[i])
  for(const [s,p] of vertical)column(p).forEach((a,i)=>rem[i]-=s*a)
  // 4 times the normalized invisible label contributes (u,v) to the last two entries.
  const u=mod(rem[52]), z=mod(rem[53])
  const roots=[[4,[0,0,1,u,z]],[1,[0,0,0,mod(u),mod(z-b)]]]
  for(const [s,p] of roots)column(p).forEach((a,i)=>rem[i]-=s*a)
  if(rem.every(x=>mod(x)===0)){
   const list=[...roots,...finite,...vertical]
   candidates.push(list)
   parameters.set(list,{a,b,f,j,r})
  }
 }
}
assert.equal(candidates.length,2500)
assert.equal(candidates.filter(a=>!a[1][1].some(Boolean)).length,250)
console.log('Full boundary',candidates.length, 'single invisible',candidates.filter(a=>!a[1][1].some(Boolean)).length)
