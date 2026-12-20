// Higher17.mjs
// Test arbitrary quartic and higher terms for fixed cubic data. Magnus routines adapted from
// agalatan/math-lean at b7f4678. See README.md and LICENSE.
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
const degree=12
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
const d='xYxyXYXy'
const target=series(comm(comm(comm('x',d),d),d),N)
target[1]=0
assert(target.slice(0,1024).every(x=>!x)&&target.some(x=>x))
  const subtract = (v,w)=>v.map((x,j)=>mod(x-w[j]))
  const add = (v,w,k=1)=>v.map((x,j)=>mod(x+k*w[j]))
  assert.deepEqual(gens.slice(0,7).map(g=>g[0]),[1,2,2,3,3,3,4])
const T=project(target)
const rep=x=>x>2?x-5:x
const root=(i,Q)=>{
 let w=series(dirs[i],rootCap)
 for(let j=0;j<Q.length;j++)for(let n=0;n<mod(Q[j]);n++)w=multiply(w,gens[j][1])
 return w
}
const genWords=[]
for(let i=4;i<rootCap;i++){
 const w=i.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
 if(lyndon(w))genWords.push({w,weight:w.length-1})
}
for(const c of ['x','y'])genWords.push({w:c.repeat(5),weight:4})
genWords.sort((a,b)=>a.weight-b.weight)
const ly=genWords.map(o=>o.w)

function span(previous) {
  const piv=new Map(previous)
  function push(v) {
    v=v.slice()
    for(let j=0;j<v.length;j++)if(v[j]){
      const row=piv.get(j)
      if(!row){
        const t=[0,1,3,2,4][v[j]]
        for(let i=j;i<v.length;i++)v[i]=v[i]*t%5
        piv.set(j,v)
        return true
      }
      const c=5-v[j]
      for(let i=j;i<v.length;i++)v[i]=(v[i]+c*row[i])%5
    }
    return false
  }
  return {push,piv}
}
function checkPrimitives(n,expected){
  const m=1<<n, split=new Map()
  for(let col=0;col<m;col++)for(let mask=1;mask<m-1;mask++){
    let left=1, right=1
    for(let i=n-1;i>=0;i--){
      const bit=(col>>i)&1
      if(mask>>i&1) left=left*2+bit
      else right=right*2+bit
    }
    const key=left*(2*m)+right
    if(!split.has(key))split.set(key,new Uint8Array(m))
    const row=split.get(key)
    row[col]=(row[col]+1)%5
  }
  const rel=span(), lie=span()
  for(const row of split.values())rel.push(row)
  assert.equal(m-rel.piv.size,expected)
  for(const [cost,z] of gens)if(cost===n-1){
    assert.equal(z[1],1)
    assert(z.slice(2,m).every(t=>!t))
    const v=z.slice(m,2*m)
    for(const row of split.values())
      assert.equal(row.reduce((t,c,i)=>t+c*v[i],0)%5,0)
    assert(lie.push(v))
  }
  assert.equal(lie.piv.size,expected)
}
for(let n=2;n<=8;n++)checkPrimitives(n,[0,0,1,2,3,8,9,18,30][n])
import {readFileSync} from "node:fs"
const G=gens.map(g=>g[1])
const Z=span()
assert.deepEqual(G.slice(3,14).map((_,i)=>gens[i+3][0]),[3,3,3,4,4,4,4,4,4,4,4])
const U=[[0,0],[1,0],[2,0],[0,1],[0,2],[1,1]]
for(const [a,b] of U){
 let r=G[0]
 for(let j=0;j<a;j++)r=multiply(r,G[1])
 for(let j=0;j<b;j++)r=multiply(r,G[2])
 Z.push(log5(r))
}
for(const v of G.slice(3,6))Z.push(log5(multiply(G[0],v)))
console.log("zero",Z.piv.size)
for(const file of ['Product-11-18.json','Second/Product-11-18.json']){
 const {roots}=JSON.parse(readFileSync(new URL(file,import.meta.url)))
 const s=span(Z.piv)
 let rhs=T.slice()
 for(const [w,row,k] of roots){
   const b=root(dirs.indexOf(w),ly.slice(0,3).map(u=>row[u]??0))
   const f=log5(b)
   rhs=add(rhs,f,-k)
   for(const g of G.slice(3))s.push(subtract(log5(multiply(b,g)),f))
   for(const [j,g] of G.slice(3,6).entries()){
     const q=multiply(b,g)
     for(const h of G.slice(j+3,14))s.push(subtract(log5(multiply(q,h)),f))
   }
 }
 const rank=s.piv.size
 assert.equal(rank,file.startsWith('Second')?497:496)
 assert(s.push(rhs))
 console.log(file,'degree 12 excluded',rank,'to',s.piv.size)
}
