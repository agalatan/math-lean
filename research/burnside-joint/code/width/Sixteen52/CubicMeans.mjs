// CubicMeans.mjs
// Check cubic moment equations through degree eight. Magnus routines adapted from
// agalatan/math-lean at b7f4678. See README.md and LICENSE.
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
const degree=8
const multiply=(a,b)=>times(a,b,rootCap)
const N=2<<degree, rootCap=2<<(degree-4)
const width=i=>1<<(31-Math.clz32(i))
const mod=k=>(k%5+5)%5
function times(a,b,cap=N) {
  const out=new Uint8Array(cap)
  for(let i=1;i<a.length && i<cap;i++) if(a[i])
    for(let j=1;j<b.length && i*width(j)<cap;j++) if(b[j]) {
      const k=(i-1)*width(j)+j
      out[k]=(out[k]+a[i]*b[j])%5
    }
  return out
}
function series(w,cap) {
  const a=new Uint8Array(cap)
  a[1]=1
  for(const c of w){
    const bit=Number(c.toLowerCase()==='y')
    if(c==='x'||c==='y'){
      for(let i=cap/2-1;i>=1;i--)a[2*i+bit]=(a[2*i+bit]+a[i])%5
    }else{
      for(let i=1;i<cap/2;i++)a[2*i+bit]=mod(a[2*i+bit]-a[i])
    }
  }
  return a
}
const inv=w=>[...w].reverse().map(c=>c.toUpperCase()===c?c.toLowerCase():c.toUpperCase()).join('')
const comm=(a,b)=>inv(a)+inv(b)+a+b
const lyndon=w=>[...w].every((_,i)=>!i||w<w.slice(i))
function bracket(w) {
  if(w.length===1)return w
  let i=1
  while(!lyndon(w.slice(i)))i++
  return comm(bracket(w.slice(0,i)),bracket(w.slice(i)))
}
const dirs=['x','yyyxyyy','yxy','yyyyxyyyy','yyxyy','y']
const gens=[]
for(let i=4;i<rootCap;i++) {
  const w=i.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
  if(lyndon(w))gens.push([w.length-1,series(bracket(w),rootCap)])
}
for(const c of ['x','y'])gens.push([4,series(c.repeat(5),rootCap)])
// Put the two fifth powers in weight order, alongside the weight-five brackets.
gens.sort((a,b)=>a[0]-b[0])
function fifth(a) {
  a=a.slice()
  a[1]=0
  const square=times(a,a)
  return times(times(square,square),a)
}
// Keep every coefficient from degree five onwards.
function project(a){return a.slice(32)}
function log5(a){
  const v=fifth(a),s=times(v,v)
  return project(v.map((k,i)=>(k+2*s[i])%5))
}
const subtract=(a,b)=>a.map((v,i)=>mod(v-b[i]))
const add=(a,b,k=1)=>a.map((v,i)=>mod(v+k*b[i]))
const F=(l,a,j)=>{
 let g=series(dirs[l],rootCap)
 for(let i=0;i<a;i++)g=multiply(g,gens[0][1])
 if(j)g=multiply(g,gens[j][1])
 return log5(g)
}
const m=new Map()
function reduce(v){
 v=v.slice()
 for(let j=0;j<v.length;j++)if(v[j]&&m.has(j)){
   const r=m.get(j),k=5-v[j]
   v=add(v,r,k)
 }
 return v
}
function push(v){
 v=reduce(v)
 const j=v.findIndex(c=>c)
 if(j>=0)m.set(j,v.map(c=>c*[0,1,3,2,4][v[j]]%5))
}
const D=(l,a,j)=>subtract(F(l,a,j),F(l,a,0))
for(let l=0;l<6;l++)for(let j=3;j<=5;j++)push(D(l,0,j))
assert.equal(m.size,15)
console.log("Quartic rank",m.size)
assert.equal(m.size,15)
const A=[],B=[]
for(let l=0;l<6;l++)for(let j=1;j<=2;j++){
 A.push(reduce(D(l,0,j)))
 B.push(reduce(subtract(D(l,1,j),D(l,0,j))))
}
for(let j=0;j<2;j++){
 let a=new Uint8Array(N-32),b=a,c=a
 for(let l=0;l<6;l++){
   a=add(a,A[2*l+j])
   b=add(b,B[2*l+j],l===5?0:1)
   c=add(c,B[2*l+j],l===5?1:l)
 }
 assert(a.every(t=>!t)&&b.every(t=>!t)&&c.every(t=>!t))
}
const rank=m.size
for(const v of [...A,...B])push(v)
console.log("Cubic rank modulo quartics",m.size-rank)
assert.equal(m.size-rank,18)
console.log("PASS. The six kernel generators are the two constants and the four linear forms.")
const three=m.size
for(let l=0;l<6;l++){
  let h=F(l,3,0)
  h=add(h,F(l,2,0),-3)
  h=add(h,F(l,1,0),3)
  h=add(h,F(l,0,0),-1)
  push(h)
}
console.log("Third-moment rank beyond cubic and quartic columns",m.size-three)
assert.equal(m.size-three,3)
if(process.argv[2]){
  const {readFileSync}=await import("node:fs")
  const labels=JSON.parse(readFileSync(process.argv[2],"utf8"))
  assert.equal(labels.length,11)
  for(let l=0;l<6;l++){
    const r=Number(l!==5),s=l===5?1:l
    const sum=(i,j)=>mod(labels.filter(z=>z[0]===l).reduce((t,z)=>t+z[1]**j*z[2+i],0))
    assert.deepEqual([sum(0,0),sum(1,0)],[2,1])
    assert.deepEqual([sum(0,1),sum(1,1)],[mod(4*r+2*s),mod(r+3*s)])
    assert.equal(mod(2*sum(1,1)-sum(0,1)),mod(3*r+4*s))
  }
  console.log("PASS. Witness determinant is 3r+4s.")
}
import {readFileSync} from 'node:fs'
const winner=JSON.parse(readFileSync(new URL('Product-11-23.json',import.meta.url)))
const slot=new Set()
const totals=dirs.map(()=>[0,0,0,0])
for(const [s,u,v,k] of winner.pairs){
 const l=dirs.indexOf(s),a=mod(u.xy||0)
 assert(l>=0&&mod(k)&&a===mod(v.xy||0))
 slot.add(l+','+a)
 const d=['xxy','xyy'].map(w=>mod(k*((u[w]||0)-(v[w]||0))))
 const t=totals[l]
 for(let j=0;j<2;j++){
    t[j]=mod(t[j]+d[j])
    t[j+2]=mod(t[j+2]+d[j]*a)
 }
}
assert.equal(slot.size,11)
for(let l=0;l<6;l++){
 const r=l===5?0:1,s=l===5?1:l
 assert.deepEqual(totals[l],[2,1,mod(4*r+2*s),mod(r+3*s)])
}
for(const w of ['x','y'])assert.equal(BigInt(winner.last[w]||0)%5n,0n)
console.log("Witness cubic sums (2,1). Determinant 3r+4s. Integral correction has zero vector.")
