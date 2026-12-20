// research/burnside-star/lifts/StarTransfers.mjs
// codex-2127. Research only, external to Lean.
// Finite central extension check over D and the five groups in Balanced.md.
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
const def=[null,null,null,[2,1],[3,1],[3,2],[4,1],[5,1],[5,2],[7,1],[8,1],[9,1],[9,2],[10,1],[10,2],[13,1]]
const v=[1],delta=[2]
const marks=times(5,i=>[...rep(delta,i),1,...rep(delta,mod(-i))])
const star=j=>times(5,i=>marks[i*j%5]).flat()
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
// One symbolic swap correction per pair. All correction vectors are mod five.
function central(tail,weight,base,extra,before,after){
 const n=base+extra.length, N=n*(n-1)/2, limit=Math.max(...weight)+1
 const basis=times(N,i=>{const x=zero(N);x[i]=1;return x})
 function collect(w,initial){
  const exp=zero(n+1), v=zero(N)
  function add(i,j,r=1){const k=corrections(i,j);v[k]=(v[k]+r)%5}
  function push(i){
    let p=n+1
    for(let j=n;j>i;j--)if(exp[j]){
      add(i,j,exp[j])
      if(tail[j][i].length)p=j
    }
    exp[i]=(exp[i]+1)%5
    if(p===n+1)return
    const rest=exp.slice();exp.fill(0,p)
    for(let j=p;j<=n;j++)for(let r=0;r<rest[j];r++){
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
 for(let k=3;k<=base;k++){
  const [j,i]=def[k]
  assert.deepEqual(tail[j][i],[k]);rel.push(basis[corrections(i,j)])
 }
 for(let j=2;j<=n;j++)for(let i=1;i<j;i++){
  const h=tail[j][i],d=corrections(i,j)
  if(weight[i]+weight[j]>limit)rel.push(basis[d])
  check(collect([j]),collect([i,j,...h,i,i,i,i],[i,j]))
  check(collect([i]),collect([j,j,j,j,i,j,...h],[i,j]))
  for(let k=j+1;k<=n;k++){
    check(collect([j,k,...tail[k][j],i],[j,k]),collect([k,i,j,...h],[i,j]))
  }
 }

 for(let i=0;i<extra.length;i++)check(collect(extra[i]),collect([base+i+1]))
 assert.equal(update(),before)
 kill(star(1));kill(star(4))
 for(let n=0;n<625;n++){
  let k=n,w=[]
  for(const i of [1,3,4,5]){w=w.concat(rep([i],k%5));k=Math.floor(k/5)}
  kill(rep(w))
 }

 assert.equal(update(),after)
 for(let i=1;i<=n;i++)for(let j=i+1;j<=n;j++){
  assert(tail[j][i].every(t=>t>j&&weight[t]>=weight[i]+weight[j]))
  if(weight[j]+weight[i]>=8)assert(!reduce(basis[corrections(i,j)]).some(Boolean))
 }
 function project(w){
  const [g,r]=collect(w)
  assert.deepEqual(g,zero(n+1))
  const z=reduce(r)
  return Array.from(z).filter((_,i)=>!pivots[i])
 }

 return {project,collect,kill,update}
}
// Original order-5^15 calculation.
const {project,collect}=central(tail,weight,15,[],12,8)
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

// Module with basis r, sr, tr, s²r, str, t²r, s³r, s²tr, s³tr.
const r9=[1,0,0,0,0,0,0,0,0]
const extend9=(f,a)=>plus(a,f(a).map(mod))
const S9=q=>extend9(([r,a,b,c,d,h,u,w])=>[0,r,0,a,b,0,c-h,d,w-h],q)
const T9=q=>extend9(([r,a,b,c,d,h,u])=>[0,0,r,0,a,b,-d,c-h,u-d+h],q)
function it9(f,a,i){for(let k=0;k<i;k++)a=f(a);return a}
const zero9=()=>Array(9).fill(0)
const one9=[zero9(),0,0]
const v9=[zero9(),1,0], d9=[zero9(),0,1]
const R9=times(5,j=>times(j,k=>it9(T9,r9,k)).reduce((x,y)=>plus(x,y),zero9()))
function mul9([a,i,j],[b,l,h]){
 let t=it9(T9,b,j)
 for(let k=0;k<l;k++) t=plus(t,it9(S9,R9[j],k))
 return [plus(a,it9(S9,t,i)),mod(i+l),mod(j+h)]
}
const pow9=(x,n)=>Array(n).fill(x).reduce(mul9,one9)
const inv9=x=>pow9(x,24)
const comm9=(x,y)=>mul9(inv9(mul9(y,x)),mul9(x,y))
const m9=[null,v9,d9]
for(let k=3;k<=15;k++){
 const [l,h]=def[k]
 m9[k]=comm9(m9[l],m9[h])
}
m9.push(...[2,3].map(j=>pow9(mul9(v9,pow9(d9,j)),5)))
m9.push([[0,0,0,0,0,0,0,0,1],0,0])
const word9=w=>w.reduce((a,k)=>mul9(a,m9[k]),one9)
function extra9([a,i,j]){
 assert.deepEqual([i,j],[0,0])
 assert(!a.slice(0,6).some(Boolean))
 const [u,w,e]=a.slice(6)
 const x=mod(3*u+w),y=mod(2*u+w),h=mod(e+x)
 return [x,y,h]
}
assert.deepEqual(m9[16][0].slice(6),[1,3,4])
assert.deepEqual(m9[17][0].slice(6),[4,3,0])
for(let i=1;i<=18;i++)assert.deepEqual(pow9(m9[i],5),one9)
function extraTail(j,i){
 const w=j<=15?tail[j][i]:[]
 const a=word9([j,i]), b=word9([i,j,...w])
 const [x,y,h]=extra9(mul9(inv9(b),a))
 const r=[...w,...rep([16],x),...rep([17],y),...rep([18],h)]
 assert.deepEqual(a,word9([i,j,...r]))
 return r
}
function countDisc(l,r,j){
 const a=times(5,()=>0)
 for(const [w,e] of [[l,1],[r,-1]]){
  let h=0
  for(const c of w){
    if(c==='v'){a[h]+=e;h=mod(h-j)}
    h=mod(h+1)
  }
 }
 const n=a.reduce((x,y)=>x+y)
 assert.equal(mod(n),0)
 assert(a.every(x=>mod(x-a[0])===0))
 return [mod(n/5-a[0]),a.every(x=>x===a[0])]
}
const transfers=catalogue.map(([id,l,r,f])=>{
 const w=[...scan(l),...inverse(scan(r))]
 const xyz=extra9(word9(w))
 for(let i=0;i<2;i++){
  const [d,b]=countDisc(l,r,2+i)
  assert.equal(d,xyz[i])
  assert.equal(b,d===0)
 }
 if(!xyz[0]&&!xyz[1])assert(!xyz[2])
 return {id,w,f,xyz}
})
const tr=id=>transfers.find(b=>b.id===id)
const F={id:"F", w:[...tr(29).w,...inverse(tr(27).w)],f:0, xyz:[0,0,0]}
assert.deepEqual(tr(27).xyz,[0,3,4])
assert.deepEqual(tr(29).xyz,[0,3,4])
assert.deepEqual(tr(1906).xyz,[1,0,0])
assert.deepEqual(extra9(word9(F.w)),F.xyz)
assert.deepEqual(transfers.filter(t=>t.f&&t.xyz[0]).map(t=>t.id),[1757,1781,1845,1906,1981])

// A full model has all 15 generators of D. A small model uses only
// the first 13, eliminating g14 by f=1, and has no e coordinate.
function verify({slots,full,counts,chosen}){
 const base=full?15:13,n=base+slots.length
 const wt=weight.slice(0,base+1).concat(slots.map(i=>i===18?6:5))
 const pick=slots.map(i=>i-16)
 const tabs=times(n+1,()=>times(n+1,()=>[]))
 const idx=i=>i<=base?i:slots[i-base-1]
 function image(l){
  if(l<=base)return [l]
  if(!full&&l===14)return [11,11,12,12,12,12,13]
  return slots.includes(l)?[base+1+slots.indexOf(l)]:[]
 }
 if(!full)assert.equal(slots.length,1)
 for(let j=2;j<=n;j++)for(let i=1;i<j;i++)
  tabs[j][i]=extraTail(idx(j),idx(i)).flatMap(image)
 const alt=[star(2),star(3),[2,16,2,2,2,2,16,16,16,16]]
 const extra=pick.map(i=>alt[i].flatMap(image))
 const [before,after,balanced,marked]=counts
 const {project,kill,update,collect}=central(tabs,wt,base,extra,before,after)
 for(const {w,xyz} of [...transfers,F]){
  const expected=zero(n+1)
  pick.forEach((i,l)=>{expected[base+1+l]=xyz[i]})
  assert.deepEqual(collect(w)[0],expected)
 }
 const filtered=transfers.filter(({xyz})=>pick.every(i=>!xyz[i]))
 assert.equal(filtered.length,balanced)
 assert.equal(filtered.filter(t=>t.f).length,marked)
 const basisRows=chosen.map(id=>id==='F'?F:filtered.find(t=>t.id===id))
 if(!full){
  // The missing HWW g14=[g10,g2] defining swap must be written out.
  basisRows.unshift({id:'f',w:[11,11,11,12,13,13,13,13,10,10,10,10,2,2,2,2,10,2]})
 }
 assert.equal(basisRows.length,after)
 const codes=basisRows.map(({id,w})=>id+'='+project(w).join(''))
 for(const [i,{w}] of basisRows.entries()){
   kill(w)
   assert.equal(update(),after-i-1)
 }
 console.log(full?'D':'L_R',slots.join('/'),'balanced',balanced,'marked',marked,
             'dimensions',before,after,'basis',codes.join(' '))
}
const both=[26,36,42,2,46,278,297]
const slope2=[27,25,26,33,36,42],slope3=[1906,26,36,42,2,278]
verify({full:true,slots:[16],counts:[11,7,73,25],chosen:[...slope2,29]})
verify({full:true,slots:[17],counts:[11,7,64,17],chosen:[...slope3,'F']})
verify({full:true,slots:[16,17,18],counts:[12,8,57,13],chosen:[...both,'F']})
verify({full:false,slots:[16],counts:[10,7,73,25],chosen:slope2})
verify({full:false,slots:[17],counts:[10,7,64,17],chosen:slope3})
