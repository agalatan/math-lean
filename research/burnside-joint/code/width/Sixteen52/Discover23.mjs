// Discover23.mjs
// Reconstruct eleven pairs from their lower coordinates. Magnus routines adapted from
// agalatan/math-lean at b7f4678. See README.md and LICENSE.
// Work over F_5. Index 1 is the empty word, x and y append bits 0 and 1.
import assert from 'node:assert/strict'
const degree=11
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
const logsQ=(i,Q)=>log5(root(i,Q))
const build=(i,p)=>{
 const r=root(i,p)
 const group=[], baseLog=log5(r)
 for(let j=3;j<gens.length;j++){
  const [cost,b]=gens[j]
  const plus=log5(multiply(r,b))
  let v
  if(j<6){
   let rn=r
   for(let h=0;h<4;h++)rn=multiply(rn,b)
   v=subtract(plus,log5(rn)).map(x=>mod(3*x))
  }else v=subtract(plus,baseLog)
  const z = new Uint8Array(v.length+2); z.set(v)
  if(ly[j]==='xxxxx')z[v.length]=1
  if(ly[j]==='yyyyy')z[v.length+1]=1
  group.push(z)
 }
 return group
}

// Produce a concrete solution with symmetric pairs about p.
const genWords=[]
for(let i=4;i<rootCap;i++){
 const w=i.toString(2).slice(1).replaceAll('0','x').replaceAll('1','y')
 if(lyndon(w))genWords.push({w,weight:w.length-1})
}
for(const c of ['x','y'])genWords.push({w:c.repeat(5),weight:4})
genWords.sort((a,b)=>a.weight-b.weight)
const ly=genWords.map(o=>o.w)

import {readFileSync,writeFileSync} from "node:fs"
const records=JSON.parse(readFileSync(process.argv[2]??"win11.json"))
function solve(records){
 const piv=new Map(),orig=[],info=[],P=[]
 const immediate=Uint8Array.from([...T,0,0])
 for(let i=0;i<records.length;i++){
    const [l,a,dx,dy,x,y,w0,w1,w2,k]=records[i]
    const b=[x,y,0,0,0], z=[dx,dy,w0,w1,w2]
    const first=[a,...b.map((t,j)=>mod(t+k*z[j]))],second=[a,...b.map((t,j)=>mod(t+(1-k)*z[j]))]
    P.push([l,first,second,k])
    const diff=subtract(logsQ(l,first),logsQ(l,second))
    for(let j=0;j<T.length;j++)immediate[j]=mod(immediate[j]-k*diff[j])
    const block=build(l,first.slice(0,3)),alt=build(l,second.slice(0,3))
    for(let j=0;j<3;j++){
       const p=first.slice(),q=second.slice()
       p[3+j]++;q[3+j]++
       const col=subtract(subtract(logsQ(l,p),logsQ(l,q)),diff)
       block[j]=new Uint8Array([...col,0,0])
    }
    for(const [j,v] of block.entries()){orig.push(v.map(t=>mod(k*t)));info.push([i,j+3,1])}
    for(let j=3;j<11;j++){orig.push(alt[j].map(t=>mod(-k*t)));info.push([i,j+3,2])}
 }
 function reduce(v,c){
  v=v.slice()
  for(let j=0;j<v.length;j++)if(v[j]){
    const pt=piv.get(j)
    if(!pt){
      const t=[0,1,3,2,4][v[j]]
      for(let i=j;i<v.length;i++)v[i]=v[i]*t%5
      for(let i=0;i<c.length;i++)c[i]=c[i]*t%5
      piv.set(j,[v,c]);return true
    }
    const a=5-v[j]
    for(let i=j;i<v.length;i++)v[i]=(v[i]+a*pt[0][i])%5
    for(let i=0;i<c.length;i++)c[i]=(c[i]+a*pt[1][i])%5
  }
  return false
 }
 const order=orig.map((_,j)=>j).sort((a,b)=>info[b][1]-info[a][1])
 for(const z of order){
  const c=new Uint8Array(orig.length);c[z]=1
  reduce(orig[z],c)
 }
 const coeff=new Uint8Array(orig.length)
 if(reduce(immediate,coeff))return
 for(const [j,c] of coeff.entries())if(c){
   const [u,v,s]=info[j],r=P[u]
   if(v<6){r[1][v]=mod(r[1][v]-c);r[2][v]=mod(r[2][v]-c)}
   else r[s][v]=mod(-c)
 }
 let test=new Uint8Array(T.length)
 for(const [i,A,B,k] of P){
    test=add(test,subtract(logsQ(i,A),logsQ(i,B)),k)
 }
 assert.deepEqual(test,T)
 const pairs=P.map(([i,A,B,k])=>[dirs[i],...[A,B].map(u=>Object.fromEntries(Array.from(u.entries()).filter(([k,v])=>v).map(([k,v])=>[ly[k],rep(v)]))),k])
 // The two literal generator fifth powers ensure the degree-one totals of the last root vanish mod five.
 for(const w of ['xxxxx','yyyyy'])assert.equal(mod(pairs.reduce((s,[r,a,b,k])=>s+k*((a[w]??0)-(b[w]??0)),0)),0)
 return pairs
}
const pairs=solve(records)
assert(pairs)
writeFileSync(process.argv[3]??"Prefix11.json",JSON.stringify({degree,pairs},null,2)+"\n")
console.log("Reproduced degree-eleven prefix, 11 weighted pairs")
