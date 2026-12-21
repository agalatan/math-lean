// codex-8e3d. Regenerate Grid41.txt and check the central extension test.
// Node.js 20+. This script never modifies the table.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { h, tail } from '../../burnside-joint/code/Central.mjs'

// Two functionals on the 33 central coordinates in the existing cover.
// All diagonal rules stay trivial. Subsequent extensions are computed here.
let table = Array.from({length:37}, (_,i) => Array.from({length:37}, (_,j) => {
  if (!i || i>j || j>34) return []
  const v=tail[35*i+j]
  const a=(v[16]+3*v[25]+v[26])%5, b=(v[16]+4*v[25]+v[28])%5
  if (i===j) assert(!(a||b))
  return h[i][j].concat(Array(a).fill(35), Array(b).fill(36))
}))
const p=(w,k)=>Array(k).fill(w).flat(), x=[2], y=[1], five=[0,1,2,3,4]
const inv=w=>w.slice().reverse().flatMap(i=>p([i],4))

// Coordinates are ordered by the larger digit, then the smaller.
// The diagonal (i,i) counts the rule deleting five consecutive i's.
function extension(t,expected) {
 const n=t.length-1,cols=n*(n+1)/2, ix=(i,j)=>j*(j-1)/2+i-1
 const vec=()=>new Uint8Array(cols)
 // 'old' selects independent old tails, 'piv' holds the central equations.
 const old=[],piv=[]
 function add(v,rows=piv) {
   for(let i=0;i<v.length;i++) if(v[i]) {
      const row=rows[i]
      if (!row) {
         const k=[0,1,3,2,4][v[i]]
         for(let j=i;j<v.length;j++)v[j]=v[j]*k%5
         rows[i]=v
         return true
      }
      const k=5-v[i]
      for(let j=i;j<v.length;j++)v[j]=(v[j]+k*row[j])%5
   }
   return false
 }
 const rank=()=>piv.filter(Boolean).length
 for(let j=2;j<=n;j++)for(let i=1;i<j;i++) {
   let v=new Uint8Array(n+1)
   for(let k of t[i][j])v[k]=(v[k]+1)%5
   if(add(v,old)) {
       const e=vec();e[ix(i,j)]=1;add(e)
   }
 }
 assert.equal(rank(),n-2)
 // Count every swap, even when its old tail is empty. Insert the old
 // corrections recursively, beginning with the first nonempty one.
 function collect(w,initial=[]) {
   const s=new Uint8Array(n+1),e=vec()
   function count(i,j,r=1){const k=ix(i,j);e[k]=(e[k]+5+r)%5}
   function insert(i) {
     let start=n+1
     for(let j=n;j>i;j--)if(s[j]){
        count(i,j,s[j])
        if(t[i][j].length)start=j
     }
     if(++s[i]===5){s[i]=0;count(i,i)}
     if(start>n)return
     const copy=s.slice(start)
     s.fill(0,start)
     for(let j=start;j<=n;j++)for(let r=0;r<copy[j-start];r++){
        insert(j)
        for(let k of t[i][j])insert(k)
     }
   }
   for(const [i,j] of initial)count(i,j)
   for(let i of w)insert(i)
   return [s,e]
 }
 function eq([a,x],[b,y]) {
    assert(a.every((v,i)=>v===b[i]))
    for(let i=0;i<cols;i++)x[i]=(x[i]+5-y[i])%5
    add(x)
 }
 for(let j=2;j<=n;j++)for(let i=1;i<j;i++){
    const r=[i,j,...t[i][j]]
    eq(collect([j],[[i,i]]),collect([...r,i,i,i,i],[[i,j]]))
    eq(collect([i],[[j,j]]),collect([j,j,j,j,...r],[[i,j]]))
    for(let k=j+1;k<=n;k++)
      eq(collect([j,k,...t[j][k],i],[[j,k]]),collect([k,...r],[[i,j]]))
 }
 const before=rank()

 function canon(w){return [...collect(w)[0]].flatMap((a,i)=>Array(a).fill(i))}
 const c=(s,t)=>canon(inv(s).concat(inv(t),s,t))
 const a=x,b=canon([1,1,1,1,2,1])
 const d=c(b,a),e=c(d,a),f=c(d,b),g=c(e,a)
 function use(w){
    let [base,e]=collect(p(canon(w),5))
    assert(!base.some(Boolean))
    add(e)
 }
 for(let i of five)for(let j of five)use(p(a,i).concat(p(b,j)))
 for(let z of [[],d,e,f,g])for(let i of five)for(let j of [1,2])use(p(a,i).concat(p(y.concat(z),j)))
 const free=Array.from({length:cols},(_,i)=>i).filter(i=>!piv[i])
 const ranks=[n,before,rank(),cols]
 assert.deepEqual(ranks,expected)
 console.log('digits, before laws, after laws, columns',ranks)
 // At the last stage no central coordinate can survive.
 if(!free.length)return t
 function project(e) {
    for(let i=0;i<cols;i++) if(e[i]&&piv[i]){
       const c=5-e[i];for(let j=i;j<cols;j++)e[j]=(e[j]+c*piv[i][j])%5
    }
    return free.map(i=>e[i])
 }
 const more=Array.from({length:n+1+free.length},(_,i)=>Array.from({length:n+1+free.length},(_,j)=>{
    if(!i||i>j||j>n)return []
    let e=vec();e[ix(i,j)]=1
    return t[i][j].concat(project(e).flatMap((v,l)=>Array(v).fill(n+1+l)))
 }))
 for(let i=1;i<more.length;i++)assert.equal(more[i][i].length,0)
 return more
}

for (const row of [[36,634,665,666],[37,670,702,703],[38,708,740,741],[39,746,778,780]])
  table=extension(table,row)

let lines=['41']
for(let i=1;i<=41;i++)for(let j=i+1;j<=41;j++){
  const w=table[i][j]
  if(w.length)lines.push([i,j,w.length,...w].join(' '))
}
assert.equal(lines.join('\n')+'\n',readFileSync(new URL('Grid41.txt',import.meta.url),'utf8'))
console.log('Grid41.txt reproduced')
extension(table,[41,828,861,861])
