// research/burnside-star/disks/Walk.mjs
// codex-2127 · exact orbit and rank calculations. See Walk.md.
import assert from 'node:assert/strict'
import { roots, word } from '../lifts/LabelSeed.mjs'
const mod=x=>(x%5+5)%5, inv=[0,1,3,2,4]
export function density(w){
 const [x,y,z,u,v]=word(w)
 const s=x||y
 if(!s)return [z]
 const t=x?mod(y*inv[x]):5
 let a=0,b=0
 const weights=[0,0,0,0,0]
 for(const q of w){
  const i='aAbB'.indexOf(q)
  const l=i%2?-1:1
  if(i<2){
   if(t!==5)weights[mod(b-t*(a+(l<0?-1:0)))]+=l*inv[s]
   a+=l
  }else{
   if(t===5)weights[mod(-a)]+=l*inv[s]
   b+=l
  }
 }
 const moment=(n,m=0)=>mod(weights.reduce((a,f,i)=>a+f*(i-m)**n,0))
 const mu=moment(1), m2=moment(2,mu), m3=moment(3,mu)
 const d=mod((x*v-y*u+3*z*z)*inv[s]**2)
 assert.equal(mod(d-t*t),mod(-3*m2))
 return [s,t,d,m3]
}
const labels=roots.map(density)
const dirs=[0,1,2,3,4,5].map(t=>t===5?[0,1]:[1,t])
const space=151
const encode=(t,d,m)=>t===undefined?150:t*25+5*d+m
const vec=labels=>{
 const v=Array(space).fill(0)
 for(const [s,t,d,m] of labels){
  const u=encode(t,d,m)
  v[u]=mod(v[u]+s)
 }
 return v
}
const P=Array.from({length:150},(_,i)=>[Math.floor(i/25),Math.floor(i/5)%5,i%5])
function action(a,b,c,e,l=()=>0,n=()=>0){
 const det=mod(a*e-b*c)
 const out=P.map(([t,d,m])=>{
  const [x,y]=dirs[t]
  const u=mod(a*x+b*y), v=mod(c*x+e*y)
  const s=u||v,f=mod(det*inv[s])
  return [s,encode(u?mod(v*inv[u]):5,mod((d+l(x,y))*f**2),mod((m+n(x,y))*f**3))]
 })
 out.push([det,150])
 return out
}
const maps=[action(0,1,1,0),action(1,1,0,1),action(2,0,0,1)]
for(let i=0;i<3;i++)maps.push(action(1,0,0,1,(x,y)=>x**(2-i)*y**i))
for(let i=0;i<4;i++)maps.push(action(1,0,0,1,()=>0,(x,y)=>x**(3-i)*y**i))
const rows=[],pivots=[]
function add(value){
 let v=value.slice()
 for(let j=0;j<space;j++){
   if(!v[j])continue
   if(!pivots[j]){
    const f=inv[v[j]]
    pivots[j]=v.map(x=>x*f%5)
    rows.push(pivots[j])
    return true
   }
   const f=5-v[j]
   for(let l=j;l<space;l++)v[l]=(v[l]+f*pivots[j][l])%5
 }
 return false
}
function extend(seed){
 add(seed)
 for(let row of rows)for(let rule of maps){
  const v=Array(space).fill(0)
  rule.forEach(([s,j],i)=>{v[j]=row[i]*s%5})
  add(v)
 }
}
extend(vec(labels))
const test=[...P,[6,0,0]].map(([t,d,m])=>{
 const [x,y]=dirs[t]??[0,0]
 return [...dirs.map((_,j)=>+(t===j)),x**3*d,x*x*y*d,x*y*y*d,y**3*d,x*x*m,x*y*m,y*y*m,d*m-2*(+(t===6)),x*d*d,y*d*d].map(mod)
})
assert.equal(rows.length,113)
const zero=xs=>xs.every(x=>mod(x)===0)
const dot=(u,v)=>mod(u.reduce((a,t,i)=>a+t*v[i],0))
const upper=Array.from({length:16},(_,i)=>test.map(r=>r[i]))
const extra=[...dirs.flatMap((_,j)=>[0,1,2,3,4].map(z=>
 [...P.map(([t,d,m])=>+(j===t&&z===m)),0])),[...Array(150).fill(0),1]]
for(const r of rows)assert(zero([...upper,...extra].map(x=>dot(r,x))))
rows.length=0
pivots.length=0
for(const x of upper)add(x)
assert.equal(rows.length,16)
for(const x of extra)add(x)
assert.equal(rows.length,38)
console.log('Walk labels: 151 coordinates, 16 upper equations, 38 with the seed constraints; orbit rank 113.')
