// research/burnside-star/lifts/StarTransfers.mjs
// codex-2127. Research only, external to Lean.
// Finite central extension check over D of order 5^15. codex-2127
import assert from "node:assert/strict"
import { rows as hww } from '../../burnside-5/tools/hww.mjs'
assert.equal(hww.length,151)
const rows=hww
const mod = x => (x % 5 + 5) % 5
const times = (n,f) => Array.from({length:n},(_,i)=>f(i))
const zero = n => new Uint8Array(n)
const plus = (x,y,f=1) => x.map((a,i)=>mod(a+f*y[i]))
const rep = (w,n=5) => Array(n).fill(w).flat()
const weight=[0,1,1,2,3,3,4,4,4,5,5,6,6,6,6,7]
const N=105
const corrections = (i,j) => (j-1)*(j-2)/2+i-1 // swap j i (j>i)
const tail = times(16,()=>times(16,()=>[]))
for(const [[j,i],w] of rows) if(j<=14) {
  const count=zero(16)
  for(const k of w){
    if(k<=14)count[k]++
    if(k===15)count[15]+=3
    if(k===16)count[15]++
    if(k===17)count[15]+=3
    if(k===18)count[15]+=4

  }
  tail[j][i]=Array.from(count).flatMap((a,k)=>rep([k],a%5))
}
const basis=times(N,i=>{const x=zero(N);x[i]=1;return x})
function collect(w,initial){
 const exp=zero(16), v=zero(N)
 function add(i,j,r=1){const k=corrections(i,j);v[k]=(v[k]+r)%5}
 function push(i){
   let p=16
   for(let j=15;j>i;j--)if(exp[j]){
     add(i,j,exp[j])
     if(tail[j][i].length)p=j
   }
   exp[i]=(exp[i]+1)%5
   if(p===16)return
   const rest=exp.slice();exp.fill(0,p)
   for(let j=p;j<=15;j++)for(let r=0;r<rest[j];r++){
     push(j)
     for(const k of tail[j][i])push(k)
   }
 }
 if(initial)add(...initial)
 for(const i of w)push(i)
 return [exp,v]
}
const rel=[]
const check=([g,v],[g1,u])=>{assert.deepEqual(g,g1);rel.push(plus(v,u,-1))}
const kill=w=>check(collect(w),collect([]))
const pivots=[]
function reduce(x){
 for(let i=0;i<N;i++)if(x[i]&&pivots[i])x=plus(x,pivots[i],-x[i])
 return x
}
const update=()=>{
 for(const r of rel){
  const v=reduce(r),i=v.findIndex(Boolean)
  if(i>=0)pivots[i]=v.map(x=>x*[0,1,3,2,4][v[i]]%5)
 }
 rel.length=0
 return N-pivots.filter(Boolean).length
}
const def=[null,null,null,[2,1],[3,1],[3,2],[4,1],[5,1],[5,2],[7,1],[8,1],[9,1],[9,2],[10,1],[10,2],[13,1]]
for(let k=3;k<=15;k++){
 const [j,i]=def[k]
 assert.deepEqual(tail[j][i],[k]);rel.push(basis[corrections(i,j)])
}
for(let j=2;j<=15;j++)for(let i=1;i<j;i++){
 const h=tail[j][i],d=corrections(i,j)
 if(weight[i]+weight[j]>8)rel.push(basis[d])
 check(collect([j]),collect([i,j,...h,i,i,i,i],[i,j]))
 check(collect([i]),collect([j,j,j,j,i,j,...h],[i,j]))
 for(let k=j+1;k<=15;k++){
   check(collect([j,k,...tail[k][j],i],[j,k]),collect([k,i,j,...h],[i,j]))
 }
}
assert.equal(update(),12)
const v=[1],delta=[2]
const marks=times(5,i=>[...rep(delta,i),1,...rep(delta,mod(-i))])
const star=j=>times(5,i=>marks[i*j%5]).flat()
kill(star(1));kill(star(4))
for(let n=0;n<625;n++){
 let k=n,w=[]
 for(const i of [1,3,4,5]){w=w.concat(rep([i],k%5));k=Math.floor(k/5)}
 kill(rep(w))
}
assert.equal(update(),8)

function project(w){
 const [g,r]=collect(w)
 assert.deepEqual(g,zero(16))
 const z=reduce(r)
 return Array.from(z).filter((_,i)=>!pivots[i])
}
const scan=w=>[...w].flatMap((t,i)=>t==='v'?marks[i%5]:[])
const inverse=w=>[...w].reverse().flatMap(k=>rep([k],4))
const test=[27,1906,25,26,33,36,42,29]
import fs from 'node:fs'
function catalogueRows(path){
 const [header,...data]=fs.readFileSync(path,'utf8').trim().split(/\r?\n/)
 const keys=header.split(',')
 for(const k of ['catalogue_id','left_vw','right_vw','lean_finiteness_criterion'])assert(keys.includes(k))
 return data.map(line=>{
  const cells=line.split(',')
  assert.equal(cells.length,keys.length)
  const get=k=>cells[keys.indexOf(k)]
  return [+get('catalogue_id'),get('left_vw'),get('right_vw'),+!!get('lean_finiteness_criterion')]
 })
}
const catalogue=catalogueRows(new URL('../../burnside-infinity/shlepkin/Shlepkin-89.csv',import.meta.url))
if(process.argv[2])assert.deepEqual(catalogue,catalogueRows(process.argv[2]))
assert.equal(new Set(catalogue.map(x=>x[0])).size,89)
assert.equal(catalogue.filter(t=>t[3]).length,30)
for(let i=1;i<=15;i++)for(let j=i+1;j<=15;j++){
 assert(tail[j][i].every(t=>t>j&&weight[t]>=weight[i]+weight[j]))
 if(weight[j]+weight[i]>=8)assert(!reduce(basis[corrections(i,j)]).some(Boolean))
}
const evals=new Map()
for(const [id,l,r] of catalogue){
 assert.equal(l.length,r.length)
 assert.match(l+r,/^[vw]+$/)
 evals.set(id,project([...scan(l),...inverse(scan(r))]))
}
const rows8=test.map(id=>evals.get(id))
const codes=['34203430','43020312','13204203','00042402','13344203','00402240','00202240','34113340']
assert.deepEqual(rows8.map(x=>x.join('')),codes)
const piv=[]
for(const [k,r] of rows8.entries()){
 let a=r.concat(times(8,i=>Number(i===k)))
 for(let i=0;i<8;i++)if(a[i]){
   if(piv[i])a=plus(a,piv[i],-a[i])
   else {piv[i]=a.map(x=>mod(x*[0,1,3,2,4][a[i]]));break}
 }
 assert.equal(piv.filter(Boolean).length,k+1)
 console.log('basis row',test[k],r.join(''))
}
function dual(r){
 let a=r.concat(times(8,()=>0))
 for(let i=0;i<8;i++)a=plus(a,piv[i],-a[i])
 assert(!a.slice(0,8).some(Boolean))
 return a.slice(8).map(x=>mod(-x))
}
for(const [id,r] of evals)assert.equal(dual(r)[7],Number(id===29))
for(let j of [2,3]){const result=dual(project(star(j))).join('');assert.equal(result,j===2?'01020340':'00100200');console.log('star',j,result)}
const f=[11,11,11,12,13,13,13,13,14]
for(let i of [1,2]){
 const [g]=collect([...inverse(f),...rep([i],4),...f,i])
 assert.deepEqual(g,Uint8Array.from(times(16,j=>j===15?(i===1?1:3):0)))
}
console.log('All 89 rows vanish in D. Only 29 contributes the eighth coordinate.')
